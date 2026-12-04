module

public import DembowskiOstrom.SmallRadical.ExactSites

@[expose] public section

/-!
# The height inequality on `𝐔_1` (`prop:exact`)

Write-up: `smallradical.tex`, Section "Configurations of period one" (`sec:periodone`):
`prop:exact`, second half of its proof (`eq:badsites`, `eq:exactsum`, the averaging over
`g = (0, v)` and the integrality argument).

`ht_m(z) + ht_m(-z') ≥ 1/2` is stated in the equivalent doubled form
`m (p-1) ≤ 2 (w_m(z) + w_m(-z'))` (the convention for inequalities with `1/2`).

Proof structure:
* `PeriodOneHyp.exact_errors`, `PeriodOneHyp.exists_siteBounds` (in `ExactSites`);
* `PeriodOneHyp.ncard_bad_le` (`eq:badsites`);
* `PeriodOneHyp.half_le_mean_add` (`eq:exactsum`, uses (A3) for `z̃` and `lem:heights`(d));
* `sum_sum_frac_psiConfig_chart` (averaging, in `Psi`) and the conclusion
  `PeriodOneHyp.le_two_mul_digitSum_add` (uses `56 m ≤ p^{m+2}` and that the heights are
  multiples of `1/(m(p-1))`).
-/

namespace DembowskiOstrom

open CyclicPoly

namespace StripDatum

variable {n : ℕ} {S : StripDatum n} {p : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n}
  {𝒯 : Finset (DOTriple S.m n)} {τℓ : ℕ → DOTriple S.m n} {W n' J₁ : ℕ} {i' j' : ZMod n'}

/-- **The number of sites outside `I_J`** (write-up: proof of `prop:exact`, "the number of
elements of `ℤ/nℤ` that do not belong to `I_J` is `ε₀ n`"), as an upper bound. -/
theorem ncard_not_goodSites_le [NeZero n] (W n' J₁ : ℕ) :
    ({i : ZMod n | i ∉ S.goodSites W (n' + J₁ + 2)}.ncard : ℝ) ≤ S.exactEps0 W n' J₁ * n := by
  have hcard := Set.ncard_add_ncard_compl (S.goodSites W (n' + J₁ + 2))
  rw [Nat.card_zmod, S.ncard_goodSites W (by omega)] at hcard
  have hc : {i : ZMod n | i ∉ S.goodSites W (n' + J₁ + 2)} = (S.goodSites W (n' + J₁ + 2))ᶜ := rfl
  rw [hc]
  set X := 2 * W + S.e * (n' + J₁ + 1) with hX
  have hX' : S.h - 2 * W - S.e * (n' + J₁ + 2 - 1) = S.h - X := by
    rw [hX, show n' + J₁ + 2 - 1 = n' + J₁ + 1 by omega]; omega
  rw [hX'] at hcard
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.h_pos
  have hnR : (n : ℝ) = S.h * S.m := by exact_mod_cast S.n_eq
  unfold exactEps0
  rcases le_total X S.h with hle | hle
  · have hc' : ((S.goodSites W (n' + J₁ + 2))ᶜ.ncard : ℝ) = S.m * X := by
      have h1 : S.m * (S.h - X) + (S.goodSites W (n' + J₁ + 2))ᶜ.ncard = S.h * S.m := by
        rw [hcard]; exact S.n_eq
      have h2 : ((S.m * (S.h - X) : ℕ) : ℝ) + ((S.goodSites W (n' + J₁ + 2))ᶜ.ncard : ℝ) =
          (S.h : ℝ) * S.m := by exact_mod_cast h1
      push_cast [Nat.cast_sub hle] at h2
      linarith
    rw [hc', ← hX, min_eq_right (by rw [div_le_one hh]; exact_mod_cast hle), hnR]
    field_simp
    rfl
  · have h0 : S.h - X = 0 := Nat.sub_eq_zero_of_le hle
    rw [h0, mul_zero, zero_add] at hcard
    have h1 : 1 ≤ ((X : ℕ) : ℝ) / S.h := by rw [le_div_iff₀ hh, one_mul]; exact_mod_cast hle
    rw [hcard, ← hX, min_eq_left h1, one_mul]

/-- **Few bad sites** (write-up: `eq:badsites` in the proof of `prop:exact`).  The number of
elements of `ℤ/nℤ` outside `𝒬 = {i ∈ I_J : i quiet}`, `J = n' + J₁ + 2`, is at most
`ε₀ n + 3(m+2) n/n' ≤ n/(8 m p)`.  Uses `prop:striptransfer`(b) (`ncard_goodSites`),
`lem:markers`(c) and `eq:exacterrors`. -/
theorem PeriodOneHyp.ncard_bad_le [NeZero n] (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') :
    ({i : ZMod n | ¬ (i ∈ S.goodSites W (n' + J₁ + 2) ∧ IsQuiet S.m n' i' j' i)}.ncard : ℝ) ≤
        S.exactEps0 W n' J₁ * n + 3 * ((S.m : ℝ) + 2) * n / n' ∧
      S.exactEps0 W n' J₁ * n + 3 * ((S.m : ℝ) + 2) * n / n' ≤ n / (8 * S.m * p) := by
  obtain ⟨-, -, he0, hq⟩ := hP.exact_errors
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hP.n'_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  refine ⟨?_, ?_⟩
  · have hsub : {i : ZMod n | ¬ (i ∈ S.goodSites W (n' + J₁ + 2) ∧ IsQuiet S.m n' i' j' i)} ⊆
        {i : ZMod n | i ∉ S.goodSites W (n' + J₁ + 2)} ∪ {i : ZMod n | ¬ IsQuiet S.m n' i' j' i} := by
      intro i hi
      simp only [Set.mem_ofPred_eq, not_and_or] at hi
      exact hi
    have h1 := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have h2 := ncard_not_goodSites_le (S := S) W n' J₁
    have h3 := ncard_not_isQuiet_mul_le (n := n) (m := S.m) hP.n'_pos hP.n'_dvd
      (by have := hP.n'_large; have : 1 ≤ 48 * S.m * p := Nat.mul_pos (Nat.mul_pos (by norm_num)
        S.m_pos) (by have := hP.five_le; omega); nlinarith) i' j'
    have h3' : ({i : ZMod n | ¬ IsQuiet S.m n' i' j' i}.ncard : ℝ) ≤ 3 * ((S.m : ℝ) + 2) * n / n' := by
      rw [le_div_iff₀ hn'0]
      exact_mod_cast h3
    have h1' : ({i : ZMod n | ¬ (i ∈ S.goodSites W (n' + J₁ + 2) ∧ IsQuiet S.m n' i' j' i)}.ncard
        : ℝ) ≤ ({i : ZMod n | i ∉ S.goodSites W (n' + J₁ + 2)}.ncard : ℝ) +
          ({i : ZMod n | ¬ IsQuiet S.m n' i' j' i}.ncard : ℝ) := by exact_mod_cast h1
    linarith
  · have hm : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
    have hp : (0 : ℝ) < p := by exact_mod_cast (by have := hP.five_le; omega : 0 < p)
    have e1 : S.exactEps0 W n' J₁ * n ≤ n / (16 * S.m * p) := by
      calc S.exactEps0 W n' J₁ * n ≤ 1 / (16 * S.m * p) * n :=
            mul_le_mul_of_nonneg_right he0 hn0.le
        _ = n / (16 * S.m * p) := by ring
    have e2 : 3 * ((S.m : ℝ) + 2) * n / n' ≤ n / (16 * S.m * p) := by
      have : 3 * ((S.m : ℝ) + 2) / n' ≤ 1 / (16 * S.m * p) := by
        have := hq
        rw [div_le_div_iff₀ hn'0 (by positivity)] at this ⊢
        linarith
      calc 3 * ((S.m : ℝ) + 2) * n / n' = 3 * ((S.m : ℝ) + 2) / n' * n := by ring
        _ ≤ 1 / (16 * S.m * p) * n := mul_le_mul_of_nonneg_right this hn0.le
        _ = n / (16 * S.m * p) := by ring
    have e3 : (n : ℝ) / (16 * S.m * p) + n / (16 * S.m * p) = n / (8 * S.m * p) := by
      field_simp; ring
    linarith

/-- **The averaged inequality for one translate** (write-up: `eq:exactsum` in the proof of
`prop:exact`).  For `(ψ(z), ψ(z')) ∈ 𝐔` with `z, z'` not both `0` and `g = (0, v)`:
`1/2 ≤ n⁻¹ ∑_i ({ψ(z)_{κ(i)+g}} + {-ψ(z')_{κ(i)+g}}) + ε₁ + ε₂ + 6 p^{-m-3} + 2 ε₀ + 6(m+2)/n'`.
Uses `exists_siteBounds`, `ncard_bad_le`, (A3) for `z̃ ≠ 0` and `eq:height`
(`sum_frac_toConfig`). -/
theorem PeriodOneHyp.half_le_mean_add [NeZero n]
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') {z z' : ZMod (p ^ S.m - 1)}
    (hzz' : z ≠ 0 ∨ z' ≠ 0) (hU : (S.psiConfig p z, S.psiConfig p z') ∈ S.groupU p A B 𝒯)
    (v : ZMod S.m) :
    1 / 2 ≤ (∑ i : ZMod n, (frac (S.psiConfig p z (S.chart i + ((0 : ℤ), v))) +
          frac (-S.psiConfig p z' (S.chart i + ((0 : ℤ), v))))) / n +
        exactEps1 p A 𝒯 n' J₁ + exactEps2 p B 𝒯 n' J₁ + 6 * ((p : ℝ) ^ (S.m + 3))⁻¹ +
        2 * S.exactEps0 W n' J₁ + 6 * ((S.m : ℝ) + 2) / n' := by
  classical
  have hp5 := hP.five_le
  have hp2 : 2 ≤ p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨zt, hzt⟩ := hP.exists_siteBounds hzz' hU v
  obtain ⟨hbad1, hbad2⟩ := hP.ncard_bad_le
  set Bad := {i : ZMod n | ¬ (i ∈ S.goodSites W (n' + J₁ + 2) ∧ IsQuiet S.m n' i' j' i)}
    with hBad
  set E := exactEps1 p A 𝒯 n' J₁ + exactEps2 p B 𝒯 n' J₁ + 6 * ((p : ℝ) ^ (S.m + 3))⁻¹ with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ exactEps1 p A 𝒯 n' J₁ := by unfold exactEps1; positivity
    have : 0 ≤ exactEps2 p B 𝒯 n' J₁ := by unfold exactEps2; positivity
    have : 0 ≤ ((p : ℝ) ^ (S.m + 3))⁻¹ := by positivity
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  have hm0 : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
  have hpR : (0 : ℝ) < p := by linarith
  -- `𝒬` is not empty, hence `zt ≠ 0`
  have hBadlt : (Bad.ncard : ℝ) < n := by
    refine hbad1.trans_lt (hbad2.trans_lt ?_)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < 8 * S.m * p := by
      have : (1 : ℝ) ≤ S.m := by exact_mod_cast S.m_pos
      nlinarith
    nlinarith
  have hQ : ∃ i, i ∉ Bad := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : Bad = Set.univ := Set.eq_univ_of_forall hcon
    rw [this, Set.ncard_univ, Nat.card_zmod] at hBadlt
    exact lt_irrefl _ hBadlt
  obtain ⟨i₀, hi₀⟩ := hQ
  simp only [hBad, Set.mem_ofPred_eq, not_not] at hi₀
  have hzt0 : zt ≠ 0 := by
    intro h0
    have := (hzt i₀ hi₀.1 hi₀.2).1
    rw [h0, toConfig_zero] at this
    exact this rfl
  -- (A3) for `zt` and `eq:height`
  have hA3 := hP.admissible.a3 zt hzt0
  have hsum1 := sum_frac_toConfig hp2 zt
  have hsum2 := sum_frac_toConfig hp2 (-(d * zt))
  rw [toConfig_neg hp2] at hsum2
  have hp1' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hhalf : (n : ℝ) / 2 ≤ ∑ i : ZMod n,
      (frac (toConfig p n zt i) + frac (-toConfig p n (d * zt) i)) := by
    rw [Finset.sum_add_distrib, hsum1]
    simp only [Pi.neg_apply] at hsum2
    rw [hsum2, ← add_div, le_div_iff₀ hp1']
    have h1 : ((n * (p - 1) : ℕ) : ℝ) ≤ ((2 * (digitSum p n zt + digitSum p n (-(d * zt))) : ℕ) :
        ℝ) := by exact_mod_cast hA3
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h1
    linarith
  -- termwise bound
  set F : ZMod n → ℝ := fun i => frac (S.psiConfig p z (S.chart i + ((0 : ℤ), v))) +
    frac (-S.psiConfig p z' (S.chart i + ((0 : ℤ), v))) with hF
  have hterm : ∀ i : ZMod n, frac (toConfig p n zt i) + frac (-toConfig p n (d * zt) i) ≤
      F i + E + (if i ∈ Bad then 2 else 0) := by
    intro i
    by_cases hi : i ∈ Bad
    · rw [ite_eq_left hi]
      have h1 := frac_lt_one (toConfig p n zt i)
      have h2 := frac_lt_one (-toConfig p n (d * zt) i)
      have h3 : 0 ≤ F i := add_nonneg (frac_nonneg _) (frac_nonneg _)
      linarith
    · rw [ite_eq_right hi]
      simp only [hBad, Set.mem_ofPred_eq, not_not] at hi
      obtain ⟨-, k2, k3⟩ := hzt i hi.1 hi.2
      simp only [hF, hE]
      linarith
  have hcardB : (Finset.univ.filter fun i : ZMod n => i ∈ Bad).card = Bad.ncard := by
    rw [← Set.ncard_coe_finset]
    congr
    ext i
    simp
  have hsumB : ∑ i : ZMod n, (if i ∈ Bad then (2 : ℝ) else 0) = 2 * Bad.ncard := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm, hcardB]
  have htotal : (n : ℝ) / 2 ≤ ∑ i : ZMod n, F i + n * E + 2 * Bad.ncard := by
    refine hhalf.trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumB, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hfin : (n : ℝ) / 2 ≤ ∑ i : ZMod n, F i + n * E +
      2 * (S.exactEps0 W n' J₁ * n + 3 * ((S.m : ℝ) + 2) * n / n') := by linarith
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hP.n'_pos
  have key : (∑ i : ZMod n, F i) / n + exactEps1 p A 𝒯 n' J₁ + exactEps2 p B 𝒯 n' J₁ +
      6 * ((p : ℝ) ^ (S.m + 3))⁻¹ + 2 * S.exactEps0 W n' J₁ + 6 * ((S.m : ℝ) + 2) / n' =
      (∑ i : ZMod n, F i + n * E +
        2 * (S.exactEps0 W n' J₁ * n + 3 * ((S.m : ℝ) + 2) * n / n')) / n := by
    rw [hE]
    field_simp
    ring
  rw [key, le_div_iff₀ hn0]
  linarith

/-- `56 m ≤ p^{m+2}` for `p ≥ 5` and `m ≥ 1` (write-up: end of the proof of `prop:exact`). -/
theorem fiftysix_mul_le_pow {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m) : 56 * m ≤ p ^ (m + 2) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    norm_num at this ⊢
    omega
  | succ k hk ih =>
    have h1 : p ^ (k + 1 + 2) = p ^ (k + 2) * p := by ring
    have h2 : 56 ≤ p ^ (k + 2) * 4 := by
      have : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      have : 56 ≤ p ^ (k + 2) := le_trans (by omega) ih
      omega
    have h3 : p ^ (k + 2) * 5 ≤ p ^ (k + 2) * p := Nat.mul_le_mul_left _ hp
    rw [h1]
    omega

/-- **The height inequality on `𝐔_1`** (write-up: `prop:exact`).  Under the hypotheses
of `sec:periodone`, if `z, z' ∈ ℤ/N_mℤ` are not both `0` and `(ψ(z), ψ(z')) ∈ 𝐔`, then
`ht_m(z) + ht_m(-z') ≥ 1/2`, i.e. `m (p-1) ≤ 2 (w_m(z) + w_m(-z'))`. -/
theorem PeriodOneHyp.le_two_mul_digitSum_add
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') {z z' : ZMod (p ^ S.m - 1)}
    (hzz' : z ≠ 0 ∨ z' ≠ 0) (hU : (S.psiConfig p z, S.psiConfig p z') ∈ S.groupU p A B 𝒯) :
    S.m * (p - 1) ≤ 2 * (digitSum p S.m z + digitSum p S.m (-z')) := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hp5 := hP.five_le
  have hp2 : 2 ≤ p := by omega
  have hγ := hP.coprime_gamma
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hn0 : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  have hm0 : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
  obtain ⟨herr1, herr2, herr3, herr4⟩ := hP.exact_errors
  set err := exactEps1 p A 𝒯 n' J₁ + exactEps2 p B 𝒯 n' J₁ + 6 * ((p : ℝ) ^ (S.m + 3))⁻¹ +
    2 * S.exactEps0 W n' J₁ + 6 * ((S.m : ℝ) + 2) / n' with herr
  -- averaging over `v`
  have hv := fun v => hP.half_le_mean_add hzz' hU v
  have hsum : (S.m : ℝ) * (1 / 2) ≤ ∑ v : ZMod S.m, ((∑ i : ZMod n,
      (frac (S.psiConfig p z (S.chart i + ((0 : ℤ), v))) +
        frac (-S.psiConfig p z' (S.chart i + ((0 : ℤ), v))))) / n + err) := by
    calc (S.m : ℝ) * (1 / 2) = ∑ _v : ZMod S.m, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ => by have := hv v; rw [herr]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.sum_div, Finset.sum_comm] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun x y => frac (S.psiConfig p z (S.chart x + ((0 : ℤ), y)))),
    Finset.sum_comm (f := fun x y => frac (-S.psiConfig p z' (S.chart x + ((0 : ℤ), y))))] at hsum
  have h1 := S.sum_sum_frac_psiConfig_chart hp2 hγ z
  have h2 := S.sum_sum_frac_psiConfig_chart hp2 hγ (-z')
  have e2 : ∀ g, -S.psiConfig p z' g = S.psiConfig p (-z') g := fun g => by
    rw [S.psiConfig_neg hp2]; rfl
  simp only [e2] at hsum
  rw [h1, h2] at hsum
  -- `1/2 ≤ ht(z) + ht(-z') + err`
  have hht : 1 / 2 ≤ height p S.m z + height p S.m (-z') + err := by
    have : (S.m : ℝ) * (1 / 2) ≤ (S.m : ℝ) * (height p S.m z + height p S.m (-z') + err) := by
      have e : ((S.m : ℝ) * n * height p S.m z + S.m * n * height p S.m (-z')) / n + S.m * err =
          (S.m : ℝ) * (height p S.m z + height p S.m (-z') + err) := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left this hm0
  -- `err < 3/(8 m p)`
  have hδ : ((p : ℝ) ^ (S.m + 3))⁻¹ * 7 ≤ 1 / (8 * S.m * p) := by
    have h56 := fiftysix_mul_le_pow hp5 S.m_pos
    have h56' : ((56 * S.m : ℕ) : ℝ) ≤ ((p ^ (S.m + 2) : ℕ) : ℝ) := by exact_mod_cast h56
    push_cast at h56'
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      pow_add (p : ℝ) S.m 3]
    have : (p : ℝ) ^ (S.m + 3) = (p : ℝ) ^ (S.m + 2) * p := by ring
    rw [← pow_add, this]
    have hp0 : (0 : ℝ) < p := by linarith
    nlinarith
  have herrlt : err < 3 / (8 * S.m * p) := by
    have h0 : 0 < ((p : ℝ) ^ (S.m + 3))⁻¹ := by positivity
    have e3 : 2 * S.exactEps0 W n' J₁ ≤ 1 / (8 * S.m * p) := by
      have : 2 * (1 / (16 * (S.m : ℝ) * p)) = 1 / (8 * S.m * p) := by field_simp; ring
      linarith
    have e4 : (3 : ℝ) / (8 * S.m * p) = 1 / (8 * S.m * p) + 1 / (8 * S.m * p) +
        1 / (8 * S.m * p) := by ring
    rw [herr, e4]
    linarith
  -- integrality
  have hht' : 1 / 2 - 3 / (8 * S.m * p) < height p S.m z + height p S.m (-z') := by linarith
  unfold height at hht'
  have hmp : (0 : ℝ) < ((S.m * (p - 1) : ℕ) : ℝ) := by
    have : 0 < S.m * (p - 1) := Nat.mul_pos S.m_pos (by omega)
    exact_mod_cast this
  rw [← add_div, lt_div_iff₀ hmp] at hht'
  have hcast : ((S.m * (p - 1) : ℕ) : ℝ) = S.m * ((p : ℝ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  rw [hcast] at hht'
  have hlt : (S.m : ℝ) * ((p : ℝ) - 1) - 1 <
      2 * ((digitSum p S.m z : ℝ) + digitSum p S.m (-z')) := by
    have hp0 : (0 : ℝ) < p := by linarith
    have e5 : (1 / 2 - 3 / (8 * S.m * p)) * (S.m * ((p : ℝ) - 1)) =
        S.m * ((p : ℝ) - 1) / 2 - 3 * ((p : ℝ) - 1) / (8 * p) := by
      field_simp
    have e6 : 3 * ((p : ℝ) - 1) / (8 * p) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hlt' : ((S.m * (p - 1) : ℕ) : ℝ) < ((2 * (digitSum p S.m z + digitSum p S.m (-z')) + 1 :
      ℕ) : ℝ) := by
    rw [hcast]
    push_cast
    linarith
  have := (Nat.cast_lt (α := ℝ)).mp hlt'
  omega

end StripDatum

end DembowskiOstrom
