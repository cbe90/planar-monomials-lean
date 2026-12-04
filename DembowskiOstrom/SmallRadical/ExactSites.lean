module

public import DembowskiOstrom.Criterion.Tripling
public import DembowskiOstrom.SmallRadical.Psi
public import DembowskiOstrom.SmallRadical.Marker

@[expose] public section

/-!
# The standing hypotheses of `sec:periodone`, and the site bounds in the proof of `prop:exact`

Write-up: `smallradical.tex`, Section "Configurations of period one" (`sec:periodone`): the
hypotheses (H1)–(H3) and (P1)–(P4), and the first half of the proof of `prop:exact`
(`eq:exacterrors`, `eq:gridpoints`, `eq:exacttransfer`, the claim `eq:sitebounds`,
`eq:markersizes`).

Formalisation notes.

* (H1)–(H3) (with an upper bound `W` for the radius) are `StripHyp` of criterion.tex; together
  with (P1)–(P4) they form `S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j'`.
* (P3) gives the DO representation `p^{i'} + p^{j'}` of the image of `d` in `ℤ/N_{n'}ℤ`; the
  elements `i', j' ∈ ℤ/n'ℤ` are parameters.
* (P4): the write-up's `J₁` is the *least* integer with `p^{J₁} ≥ ‖A‖₁ + ‖B‖₁ + 3|𝒯|`; here
  `J₁` is any integer with this property (the conditions of (P4) are monotone in `J₁`, and the
  least one satisfies the hypothesis).
* `J = n' + J₁ + 2`; `ε₀, ε₁, ε₂` of the proof of `prop:exact` are `S.exactEps0 W n' J₁`,
  `exactEps1 p A 𝒯 n' J₁`, `exactEps2 p B 𝒯 n' J₁`.
* The claim `eq:sitebounds` is split into a statement about six points of `ℝ/ℤ`
  (`site_bounds`, the three cases `ς = 0, 1, -1`) and its application
  (`PeriodOneHyp.exists_siteBounds`).
-/

namespace DembowskiOstrom

open CyclicPoly

/-- `ε₁ = (‖A‖₁ + |𝒯|) p^{-J}` with `J = n' + J₁ + 2` (write-up: proof of `prop:exact`). -/
noncomputable def exactEps1 (p : ℕ) {n m : ℕ} (A : CyclicPoly n) (𝒯 : Finset (DOTriple m n))
    (n' J₁ : ℕ) : ℝ :=
  ((l1Norm A + 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ (n' + J₁ + 2)

/-- `ε₂ = (‖B‖₁ + 2|𝒯|) p^{-J}` with `J = n' + J₁ + 2` (write-up: proof of `prop:exact`). -/
noncomputable def exactEps2 (p : ℕ) {n m : ℕ} (B : CyclicPoly n) (𝒯 : Finset (DOTriple m n))
    (n' J₁ : ℕ) : ℝ :=
  ((l1Norm B + 2 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ (n' + J₁ + 2)

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- `ε₀ = min{1, (2W + e(J-1))/h}` with `J = n' + J₁ + 2` (write-up: proof of `prop:exact`). -/
noncomputable def exactEps0 (W n' J₁ : ℕ) : ℝ :=
  min 1 (((2 * W + S.e * (n' + J₁ + 1) : ℕ) : ℝ) / (S.h : ℝ))

/-- **The standing hypotheses of `sec:periodone`**: (H1)–(H3) of criterion.tex (`StripHyp`,
with `W ≥` the radius), and
(P1) `p ≥ 5` and `d` is admissible;
(P2) `m > 1`, `m` odd, `gcd(γ, m) = 1`;
(P3) `n'` is a positive divisor of `n` and the image of `d` in `ℤ/N_{n'}ℤ` is `p^{i'} + p^{j'}`;
(P4) `p^{J₁} ≥ ‖A‖₁ + ‖B‖₁ + 3|𝒯|`, `n' ≥ 48 m p (m+2)` and
`16 m p (2W + e(n' + J₁ + 1)) ≤ h`. -/
structure PeriodOneHyp (p : ℕ) (d : ZMod (p ^ n - 1)) (A B : CyclicPoly n)
    (𝒯 : Finset (DOTriple S.m n)) (τℓ : ℕ → DOTriple S.m n) (W n' J₁ : ℕ) (i' j' : ZMod n') :
    Prop extends StripDatum.StripHyp S p d A B 𝒯 τℓ W where
  /-- (P1) -/
  five_le : 5 ≤ p
  /-- (P1) -/
  admissible : IsAdmissible p n d
  /-- (P2) -/
  one_lt_m : 1 < S.m
  /-- (P2) -/
  odd_m : Odd S.m
  /-- (P2) -/
  coprime_gamma : IsCoprime S.γ (S.m : ℤ)
  /-- (P3) -/
  n'_pos : 0 < n'
  /-- (P3) -/
  n'_dvd : n' ∣ n
  /-- (P3) -/
  image_eq : reduceExponent p n n' d =
    (p : ZMod (p ^ n' - 1)) ^ i'.val + (p : ZMod (p ^ n' - 1)) ^ j'.val
  /-- (P4), the integer `J₁` -/
  J₁_spec : l1Norm A + l1Norm B + 3 * 𝒯.card ≤ p ^ J₁
  /-- (P4), first inequality -/
  n'_large : 48 * S.m * p * (S.m + 2) ≤ n'
  /-- (P4), second inequality -/
  h_large : 16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) ≤ S.h

variable {S} {p : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
  {τℓ : ℕ → DOTriple S.m n} {W n' J₁ : ℕ} {i' j' : ZMod n'}

/-- **The error terms** (write-up: `eq:exacterrors` in the proof of `prop:exact`):
`ε₁ + ε₂ ≤ p^{-n'-2} < p^{-m-3}`, `ε₀ ≤ 1/(16 m p)` and `6(m+2)/n' ≤ 1/(8 m p)`. -/
theorem PeriodOneHyp.exact_errors (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') :
    exactEps1 p A 𝒯 n' J₁ + exactEps2 p B 𝒯 n' J₁ ≤ ((p : ℝ) ^ (n' + 2))⁻¹ ∧
      ((p : ℝ) ^ (n' + 2))⁻¹ < ((p : ℝ) ^ (S.m + 3))⁻¹ ∧
      S.exactEps0 W n' J₁ ≤ 1 / (16 * S.m * p) ∧
      6 * ((S.m : ℝ) + 2) / n' ≤ 1 / (8 * S.m * p) := by
  have hp5 := hP.five_le
  have hm := hP.one_lt_m
  have hn' := hP.n'_large
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hm0 : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold exactEps1 exactEps2
    rw [← add_div]
    have h1 : ((l1Norm A + 𝒯.card : ℕ) : ℝ) + ((l1Norm B + 2 * 𝒯.card : ℕ) : ℝ) ≤
        (p : ℝ) ^ J₁ := by
      have := hP.J₁_spec
      have h2 : ((l1Norm A + l1Norm B + 3 * 𝒯.card : ℕ) : ℝ) ≤ ((p ^ J₁ : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h2 ⊢
      linarith
    calc (((l1Norm A + 𝒯.card : ℕ) : ℝ) + ((l1Norm B + 2 * 𝒯.card : ℕ) : ℝ)) /
          (p : ℝ) ^ (n' + J₁ + 2) ≤ (p : ℝ) ^ J₁ / (p : ℝ) ^ (n' + J₁ + 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((p : ℝ) ^ (n' + 2))⁻¹ := by
          rw [show n' + J₁ + 2 = J₁ + (n' + 2) by ring, pow_add]
          field_simp
  · apply inv_strictAnti₀ (by positivity)
    apply pow_lt_pow_right₀ hp1
    have : S.m + 2 ≤ 48 * S.m * p * (S.m + 2) := by
      have : 1 ≤ 48 * S.m * p := Nat.mul_pos (Nat.mul_pos (by norm_num) S.m_pos) (by omega)
      nlinarith
    omega
  · unfold exactEps0
    refine (min_le_right _ _).trans ?_
    have hh : (0 : ℝ) < S.h := by exact_mod_cast S.h_pos
    rw [div_le_div_iff₀ hh (by positivity), one_mul]
    have := hP.h_large
    have h2 : ((16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) : ℕ) : ℝ) ≤ (S.h : ℝ) := by
      exact_mod_cast this
    push_cast at h2 ⊢
    linarith
  · have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hP.n'_pos
    rw [div_le_div_iff₀ hn'0 (by positivity), one_mul]
    have h2 : ((48 * S.m * p * (S.m + 2) : ℕ) : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    push_cast at h2
    nlinarith

/-- `‖ξ‖ ≤ {ξ}` on `ℝ/ℤ` (write-up: proof of `prop:exact`). -/
theorem norm_le_frac (ξ : UnitAddCircle) : ‖ξ‖ ≤ frac ξ := by
  conv_lhs => rw [← coe_frac ξ]
  rw [UnitAddCircle.norm_eq]
  have h := round_le (frac ξ) 0
  simp only [Int.cast_zero, sub_zero] at h
  rw [abs_of_nonneg (frac_nonneg ξ)] at h
  exact h

/-- `min({ξ}, 1 - {ξ}) ≤ ‖ξ‖` on `ℝ/ℤ` (write-up: proof of `prop:exact`). -/
theorem min_frac_le_norm (ξ : UnitAddCircle) : min (frac ξ) (1 - frac ξ) ≤ ‖ξ‖ := by
  conv_rhs => rw [← coe_frac ξ]
  rw [UnitAddCircle.norm_eq]
  have h0 := frac_nonneg ξ
  have h1 := frac_lt_one ξ
  set t := frac ξ
  set k := round t
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- `‖ξ‖ = {ξ}` when `{ξ} ≤ 1/2` (one direction; write-up: proof of `prop:exact`). -/
theorem frac_le_norm_of_frac_le_half {ξ : UnitAddCircle} (h : frac ξ ≤ 1 / 2) :
    frac ξ ≤ ‖ξ‖ := by
  refine le_trans ?_ (min_frac_le_norm ξ)
  exact le_min le_rfl (by linarith)

/-- **The three cases at one site** (write-up: the case analysis `ς = 0, 1, -1` in the proof of
the claim `eq:sitebounds`, `prop:exact`).  Here `ξ = x_{κ(i)+g}`, `υ = y_{κ(i)+g}`,
`a = x(ẑ)_i`, `b = x(d ẑ)_i`, `c = x(z†)_i`, `c' = x(d z†)_i`, `δ = p^{-m-3}`, `μ = p^{-m}`, so
that `x(zt)_i = a + ς c` and `x(d zt)_i = b + ς c'` for `zt = ẑ + ς z†`.  The hypotheses are
`eq:exacttransfer`, `eq:markersizes`, `eq:exacterrors` and `eq:gridpoints` (`‖ξ‖ > μ` comes from
`‖ξ‖ ≥ 1/N_m`). -/
theorem site_bounds {ξ υ a b c c' : UnitAddCircle} {ε₁ ε₂ δ μ : ℝ} {ς : ℤ}
    (ha : ‖a - ξ‖ ≤ ε₁) (hb : ‖b - υ‖ ≤ ε₂) (hc : ε₁ < frac c) (hc2 : frac c ≤ 2 * δ)
    (hc' : ε₂ < frac c') (hc'2 : frac c' ≤ 4 * δ) (hμ : ε₁ + ε₂ + 6 * δ < μ)
    (hμ2 : μ ≤ 1 / 2)
    (hcase : (ς = 0 ∧ μ < frac ξ ∧ μ < ‖ξ‖ ∧ μ < frac (-υ)) ∨
      (ς = 1 ∧ ξ = 0 ∧ μ < frac (-υ)) ∨
      (ς = -1 ∧ υ = 0 ∧ μ < frac ξ ∧ μ < ‖ξ‖)) :
    a + ς • c ≠ 0 ∧ frac (a + ς • c) ≤ frac ξ + ε₁ + 2 * δ ∧
      frac (-(b + ς • c')) ≤ frac (-υ) + ε₂ + 4 * δ := by
  have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans ha
  have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans hb
  have hδ : 0 ≤ δ := by linarith [frac_nonneg c]
  have hcn : ‖c‖ ≤ 2 * δ := (norm_le_frac c).trans hc2
  have hc'n : ‖c'‖ ≤ 4 * δ := (norm_le_frac c').trans hc'2
  rcases hcase with ⟨rfl, hξ, hξn, hυ⟩ | ⟨rfl, rfl, hυ⟩ | ⟨rfl, rfl, hξ, hξn⟩
  · simp only [zero_smul, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := norm_sub_norm_le ξ a
      rw [h0, norm_zero, ← norm_neg (ξ - 0), neg_sub, sub_zero] at this
      rw [h0, zero_sub, norm_neg] at ha
      linarith
    · have := frac_le_frac_add_of_norm_sub_le ha (by linarith)
      linarith
    · have hb' : ‖-b - -υ‖ ≤ ε₂ := by rw [show -b - -υ = -(b - υ) by abel, norm_neg]; exact hb
      have := frac_le_frac_add_of_norm_sub_le hb' (by linarith)
      linarith
  · simp only [one_smul, frac_zero, zero_add]
    rw [sub_zero] at ha
    have hcfrac : frac c ≤ ‖c‖ := frac_le_norm_of_frac_le_half (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have : a = -c := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg] at ha
      linarith
    · have h1 : ‖(a + c) - c‖ ≤ ε₁ := by rwa [add_sub_cancel_right]
      have := frac_le_frac_add_of_norm_sub_le h1 hc.le
      linarith
    · have h1 : ‖-(b + c') - -υ‖ ≤ ε₂ + 4 * δ := by
        rw [show -(b + c') - -υ = -((b - υ) + c') by abel, norm_neg]
        exact (norm_add_le _ _).trans (add_le_add hb hc'n)
      have := frac_le_frac_add_of_norm_sub_le h1 (by linarith)
      linarith
  · simp only [neg_smul, one_smul]
    rw [sub_zero] at hb
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hac : a = c := by rw [← sub_eq_zero, sub_eq_add_neg]; exact h0
      have h1 : ‖ξ‖ ≤ ‖c‖ + ‖a - ξ‖ := by
        have : ξ = c - (a - ξ) := by rw [hac]; abel
        calc ‖ξ‖ = ‖c - (a - ξ)‖ := by rw [← this]
          _ ≤ ‖c‖ + ‖a - ξ‖ := norm_sub_le c (a - ξ)
      linarith
    · have h1 : ‖(a + -c) - ξ‖ ≤ ε₁ + 2 * δ := by
        rw [show (a + -c) - ξ = (a - ξ) - c by abel]
        exact (norm_sub_le _ _).trans (add_le_add ha hcn)
      have := frac_le_frac_add_of_norm_sub_le h1 (by linarith)
      linarith
    · simp only [neg_zero, frac_zero, zero_add]
      have h1 : ‖-(b + -c') - c'‖ ≤ ε₂ := by
        rw [show -(b + -c') - c' = -b by abel, norm_neg]
        exact hb
      have := frac_le_frac_add_of_norm_sub_le h1 hc'.le
      linarith

/-- `x_n(k • z) = k • x_n(z)` for `k ∈ ℤ` (write-up: proof of `prop:exact`, `x(z̃) = x(zh) + ς x(z†)`). -/
theorem toConfig_zsmul {p n : ℕ} (hp : 2 ≤ p) [NeZero n] (k : ℤ) (z : ZMod (p ^ n - 1)) :
    toConfig p n (k • z) = k • toConfig p n z :=
  map_zsmul (AddMonoidHom.mk' (toConfig p n) (toConfig_add hp)) k z

/-- The grid point bound `eq:gridpoints`: `{ψ(w)_g} > p^{-m}` and `‖ψ(w)_g‖ > p^{-m}` for
`w ≠ 0` (write-up: proof of `prop:exact`, from `lem:periodoneiso`(c)). -/
theorem psiConfig_gridpoints (hp : 2 ≤ p) {w : ZMod (p ^ S.m - 1)} (hw : w ≠ 0)
    (g : Strip S.m) :
    ((p : ℝ) ^ S.m)⁻¹ < frac (S.psiConfig p w g) ∧ ((p : ℝ) ^ S.m)⁻¹ < ‖S.psiConfig p w g‖ := by
  have h1 : 1 < p ^ S.m := Nat.one_lt_pow S.m_pos.ne' (by omega)
  have hN : ((p : ℝ) ^ S.m)⁻¹ < 1 / ((p ^ S.m - 1 : ℕ) : ℝ) := by
    rw [one_div]
    apply inv_strictAnti₀ (by exact_mod_cast (by omega : 0 < p ^ S.m - 1))
    push_cast [Nat.cast_sub h1.le]
    linarith
  have hf := S.inv_le_frac_psiConfig hp hw g
  have hneg : -w ≠ 0 := neg_ne_zero.mpr hw
  have hf' := S.inv_le_frac_psiConfig hp hneg g
  rw [S.psiConfig_neg hp] at hf'
  refine ⟨hN.trans_le hf, ?_⟩
  have hne : S.psiConfig p w g ≠ 0 := by
    intro h0
    rw [h0, frac_zero] at hf
    have : (0 : ℝ) < 1 / ((p ^ S.m - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((p ^ S.m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ S.m - 1)
      positivity
    linarith
  rw [Pi.neg_apply, frac_neg_of_ne_zero hne] at hf'
  refine (lt_min (hN.trans_le hf) (hN.trans_le hf')).trans_le (min_frac_le_norm _)

/-- **The site bounds** (write-up: the claim `eq:sitebounds` in the proof of
`prop:exact`). Let `(ψ(z), ψ(z')) ∈ 𝐔` with `z, z'` not both `0`, and `g = (0, v)`.  Then there is
`zt ∈ ℤ/N_nℤ` (namely `zt = ẑ + ς z†` with `ẑ` from `prop:striptransfer`(a)) such that for every
quiet `i ∈ I_J`, `J = n' + J₁ + 2`: `x(zt)_i ≠ 0`,
`{x(zt)_i} ≤ {ψ(z)_{κ(i)+g}} + ε₁ + 2 p^{-m-3}` and
`{-x(d zt)_i} ≤ {-ψ(z')_{κ(i)+g}} + ε₂ + 4 p^{-m-3}`.  Uses `prop:striptransfer`(a),
`lem:markers`, `lem:periodoneiso`(c), `exact_errors` and `site_bounds`. -/
theorem PeriodOneHyp.exists_siteBounds (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j')
    {z z' : ZMod (p ^ S.m - 1)} (hzz' : z ≠ 0 ∨ z' ≠ 0)
    (hU : (S.psiConfig p z, S.psiConfig p z') ∈ S.groupU p A B 𝒯) (v : ZMod S.m) :
    ∃ zt : ZMod (p ^ n - 1), ∀ i ∈ S.goodSites W (n' + J₁ + 2), IsQuiet S.m n' i' j' i →
      toConfig p n zt i ≠ 0 ∧
      frac (toConfig p n zt i) ≤ frac (S.psiConfig p z (S.chart i + ((0 : ℤ), v))) +
        exactEps1 p A 𝒯 n' J₁ + 2 * ((p : ℝ) ^ (S.m + 3))⁻¹ ∧
      frac (-toConfig p n (d * zt) i) ≤ frac (-S.psiConfig p z' (S.chart i + ((0 : ℤ), v))) +
        exactEps2 p B 𝒯 n' J₁ + 4 * ((p : ℝ) ^ (S.m + 3))⁻¹ := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hp5 := hP.five_le
  have hp2 : 2 ≤ p := by omega
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  obtain ⟨herr, hlt, -, -⟩ := hP.exact_errors
  obtain ⟨zh, hzh⟩ := S.exists_toConfig_close_of_mem_groupU hP.prime hP.rel hP.triples
    hP.radius_le (by omega : 1 ≤ n' + J₁ + 2) hU ((0 : ℤ), v)
  set ς : ℤ := if z = 0 then 1 else if z' = 0 then -1 else 0 with hς
  refine ⟨zh + ς • marker p n n', fun i hi hq => ?_⟩
  set g : Strip S.m := ((0 : ℤ), v)
  set ε₁ := exactEps1 p A 𝒯 n' J₁
  set ε₂ := exactEps2 p B 𝒯 n' J₁
  set δ : ℝ := ((p : ℝ) ^ (S.m + 3))⁻¹ with hδ
  set μ : ℝ := ((p : ℝ) ^ S.m)⁻¹ with hμdef
  have hε₂ : 0 ≤ ε₂ := by unfold ε₂ exactEps2; positivity
  have hε₁ : 0 ≤ ε₁ := by unfold ε₁ exactEps1; positivity
  -- the marker sizes `eq:markersizes`
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have hfc := frac_toConfig_marker hp5 hP.n'_pos hP.n'_dvd i
  have hfc' := frac_toConfig_mul_marker hp5 hP.n'_pos hP.n'_dvd hP.image_eq i
  have hpn' : ((p : ℝ) ^ (n' + 2))⁻¹ ≤ ((p : ℝ) ^ n')⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hv1 := inv_pow_lt_varpi hp2 hP.n'_pos ((i.val : ZMod n'))
  have hv2 := inv_pow_lt_varpi hp2 hP.n'_pos ((i.val : ZMod n') + i')
  have hv3 := inv_pow_lt_varpi hp2 hP.n'_pos ((i.val : ZMod n') + j')
  have hw1 := varpi_le hp2 hq0
  have hw2 := varpi_le hp2 hq1
  have hw3 := varpi_le hp2 hq2
  have hc : ε₁ < frac (toConfig p n (marker p n n') i) := by rw [hfc]; linarith
  have hc2 : frac (toConfig p n (marker p n n') i) ≤ 2 * δ := by rw [hfc]; exact hw1
  have hc' : ε₂ < frac (toConfig p n (d * marker p n n') i) := by
    rw [hfc']
    have : (0 : ℝ) < ((p : ℝ) ^ n')⁻¹ := by positivity
    linarith
  have hc'2 : frac (toConfig p n (d * marker p n n') i) ≤ 4 * δ := by rw [hfc']; linarith
  have hμ : ε₁ + ε₂ + 6 * δ < μ := by
    have h7 : 7 * δ ≤ μ := by
      rw [hδ, hμdef, pow_add, mul_inv]
      have h125 : (7 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have : (5 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hpR 3
        norm_num at this
        linarith
      have hpos : (0 : ℝ) < ((p : ℝ) ^ S.m)⁻¹ := by positivity
      calc 7 * (((p : ℝ) ^ S.m)⁻¹ * ((p : ℝ) ^ 3)⁻¹) = ((p : ℝ) ^ S.m)⁻¹ * (7 / (p : ℝ) ^ 3) := by
            ring
        _ ≤ ((p : ℝ) ^ S.m)⁻¹ * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            exact h125
        _ = ((p : ℝ) ^ S.m)⁻¹ := mul_one _
    linarith
  have hμ2 : μ ≤ 1 / 2 := by
    rw [hμdef, one_div]
    apply inv_anti₀ (by norm_num)
    calc (2 : ℝ) ≤ p := by linarith
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ S.m := pow_le_pow_right₀ (by linarith) S.m_pos
  have hcase : (ς = 0 ∧ μ < frac (S.psiConfig p z (S.chart i + g)) ∧
        μ < ‖S.psiConfig p z (S.chart i + g)‖ ∧ μ < frac (-S.psiConfig p z' (S.chart i + g))) ∨
      (ς = 1 ∧ S.psiConfig p z (S.chart i + g) = 0 ∧
        μ < frac (-S.psiConfig p z' (S.chart i + g))) ∨
      (ς = -1 ∧ S.psiConfig p z' (S.chart i + g) = 0 ∧
        μ < frac (S.psiConfig p z (S.chart i + g)) ∧ μ < ‖S.psiConfig p z (S.chart i + g)‖) := by
    have hneg : ∀ w : ZMod (p ^ S.m - 1), w ≠ 0 →
        μ < frac (-S.psiConfig p w (S.chart i + g)) := by
      intro w hw
      have := (S.psiConfig_gridpoints hp2 (neg_ne_zero.mpr hw) (S.chart i + g)).1
      rwa [S.psiConfig_neg hp2] at this
    by_cases hz : z = 0
    · have hz' : z' ≠ 0 := hzz'.resolve_left (not_not.mpr hz)
      right; left
      refine ⟨by simp [hς, hz], ?_, hneg z' hz'⟩
      simp [hz, psiConfig, toConfig_zero]
    · by_cases hz' : z' = 0
      · right; right
        obtain ⟨h1, h2⟩ := S.psiConfig_gridpoints hp2 hz (S.chart i + g)
        refine ⟨by simp [hς, hz, hz'], ?_, h1, h2⟩
        simp [hz', psiConfig, toConfig_zero]
      · left
        obtain ⟨h1, h2⟩ := S.psiConfig_gridpoints hp2 hz (S.chart i + g)
        exact ⟨by simp [hς, hz, hz'], h1, h2, hneg z' hz'⟩
  obtain ⟨k1, k2, k3⟩ := site_bounds (hzh i hi).1 (hzh i hi).2 hc hc2 hc' hc'2 hμ hμ2 hcase
  have e1 : toConfig p n (zh + ς • marker p n n') i =
      toConfig p n zh i + ς • toConfig p n (marker p n n') i := by
    rw [toConfig_add hp2, toConfig_zsmul hp2]
    rfl
  have e2 : toConfig p n (d * (zh + ς • marker p n n')) i =
      toConfig p n (d * zh) i + ς • toConfig p n (d * marker p n n') i := by
    rw [mul_add, mul_smul_comm, toConfig_add hp2, toConfig_zsmul hp2]
    rfl
  rw [e1, e2]
  exact ⟨k1, k2, k3⟩

end StripDatum

end DembowskiOstrom
