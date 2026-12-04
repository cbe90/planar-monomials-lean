module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import DembowskiOstrom.Basic.Arith

@[expose] public section

/-!
# A dilation lemma (simultaneous approximation with a coprime splitting)

Write-up: `overview.tex`, Section "Large and small radical", `lem:dilation`
(pigeonhole, a variant of Dirichlet's simultaneous approximation theorem).

Formalisation of the write-up's proof.  The datum of `j` is, for `a ∈ S`, the integer
`⌊Λ {j ⟨a⟩ / n}⌋ = ⌊Λ ((j ⟨a⟩) mod n) / n⌋`, and for each prime `ℓ ∣ n` the integer
`⌊(j mod ℓ^{b_ℓ}) / ℓ⌋`; there are at most `Λ^s ∏ ℓ^{b_ℓ - 1} = Λ^s n / rad(n)` data
(`prod_pow_factorization_sub_one_mul_radical`).  Two integers `j₁ < j₂ ≤ Λ^s n / rad(n)`
with the same datum give `u = j₂ - j₁`; then `m = gcd(u, n)`, `h = n/m`, `e = u/m`.
Everything except the final bound for `e/h` is integer arithmetic.
-/

namespace DembowskiOstrom

/-- **Characterisation of `[x]_h`** (write-up: notation `[a]_h`, `introduction.tex`).
If `c ≡ x (mod h)` and `2|c| < h`, then `[x]_h = c`. -/
theorem centredResidue_eq_of_dvd_sub {h : ℕ} {x c : ℤ} (hdvd : (h : ℤ) ∣ x - c)
    (hc : 2 * |c| < h) : centredResidue h x = c := by
  have hmod : x % (h : ℤ) = c % (h : ℤ) := (Int.modEq_iff_dvd.mpr hdvd).eq.symm
  have hh : (0 : ℤ) < h := by
    have := abs_nonneg c
    linarith
  unfold centredResidue
  rw [hmod]
  rcases le_or_gt 0 c with hc0 | hc0
  · rw [abs_of_nonneg hc0] at hc
    rw [Int.emod_eq_of_lt hc0 (by linarith), ite_eq_right (by linarith)]
  · rw [abs_of_neg hc0] at hc
    have hc' : c % (h : ℤ) = c + h := by
      have e : (c + h) % (h : ℤ) = c % (h : ℤ) := Int.add_emod_right c h
      rw [← e]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [hc', ite_eq_left (by linarith)]
    ring

/-- **`n = rad(n) ∏ ℓ^{b_ℓ - 1}`** (write-up: proof of `lem:dilation`): the number of
possible prime-power data is `n / rad(n)`. -/
theorem prod_pow_factorization_sub_one_mul_radical {n : ℕ} (hn : n ≠ 0) :
    (∏ ℓ ∈ n.primeFactors, ℓ ^ (n.factorization ℓ - 1)) * radical n = n := by
  unfold radical
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hb : 1 ≤ n.factorization ℓ :=
    (Nat.prime_of_mem_primeFactors hℓ).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hℓ)
  rw [← pow_succ, Nat.sub_add_cancel hb]

/-- **Dilation lemma** (write-up: `lem:dilation`).  Let `n ≥ 2`, let
`S ⊆ ℤ/nℤ` have `s` elements and let `Λ ≥ 2` with `Λ^s < rad(n)`.  Then there are
positive integers `h, m, e` with `n = h m`, `gcd(h,m) = 1`, `m < n`, `gcd(e,h) = 1`,
`e/h ≤ Λ^s / rad(n)` and `|[e a]_h| < h/Λ` for all `a ∈ S`. -/
theorem exists_dilation (n : ℕ) (hn : 2 ≤ n) (S : Finset (ZMod n)) (Λ : ℕ) (hΛ : 2 ≤ Λ)
    (hrad : Λ ^ S.card < radical n) :
    ∃ h m e : ℕ, 0 < h ∧ 0 < m ∧ 0 < e ∧ n = h * m ∧ Nat.Coprime h m ∧ m < n ∧
      Nat.Coprime e h ∧
      (e : ℝ) / h ≤ (Λ : ℝ) ^ S.card / radical n ∧
      ∀ a ∈ S, |centredResidue h (e * a.val)| * Λ < h := by
  classical
  have hn0 : 0 < n := by omega
  set s := S.card with hs
  set Q : ℕ := ∏ ℓ ∈ n.primeFactors, ℓ ^ (n.factorization ℓ - 1) with hQ
  have hQrad : Q * radical n = n := prod_pow_factorization_sub_one_mul_radical hn0.ne'
  have hQpos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0, zero_mul] at hQrad
      omega
    · exact h0
  -- the data of `j`
  let f : ℕ → (S → ℕ) × (n.primeFactors → ℕ) := fun j ↦
    (fun a ↦ Λ * ((j * a.1.val) % n) / n,
      fun ℓ ↦ (j % ℓ.1 ^ n.factorization ℓ.1) / ℓ.1)
  let T : Finset ((S → ℕ) × (n.primeFactors → ℕ)) :=
    (Fintype.piFinset fun _ ↦ Finset.range Λ) ×ˢ
      (Fintype.piFinset fun ℓ : n.primeFactors ↦ Finset.range (ℓ.1 ^ (n.factorization ℓ.1 - 1)))
  have hTcard : T.card = Λ ^ s * Q := by
    simp only [T, Finset.card_product, Fintype.card_piFinset, Finset.card_range,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hQ, Finset.prod_coe_sort n.primeFactors (fun ℓ ↦ ℓ ^ (n.factorization ℓ - 1))]
  have hmaps : ∀ j ∈ Finset.range (Λ ^ s * Q + 1), f j ∈ T := by
    intro j _
    simp only [T, f, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun a ↦ ?_, fun ℓ ↦ ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hn0]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn0) (by omega)
    · have hℓ := ℓ.2
      have hprime := Nat.prime_of_mem_primeFactors hℓ
      have hb : 1 ≤ n.factorization ℓ.1 :=
        hprime.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors hℓ)
      rw [Nat.div_lt_iff_lt_mul hprime.pos]
      calc j % ℓ.1 ^ n.factorization ℓ.1 < ℓ.1 ^ n.factorization ℓ.1 :=
            Nat.mod_lt _ (pow_pos hprime.pos _)
        _ = ℓ.1 ^ (n.factorization ℓ.1 - 1) * ℓ.1 := by
            rw [← pow_succ, Nat.sub_add_cancel hb]
  have hcard : T.card < (Finset.range (Λ ^ s * Q + 1)).card := by
    rw [hTcard, Finset.card_range]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨i₁, i₂, hlt, hi₂, hf⟩ : ∃ i₁ i₂, i₁ < i₂ ∧ i₂ ≤ Λ ^ s * Q ∧ f i₁ = f i₂ := by
    rw [Finset.mem_range] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j₁, j₂, h, by omega, hfeq⟩
    · exact ⟨j₂, j₁, h, by omega, hfeq.symm⟩
  have hf1 : ∀ a : S, Λ * ((i₁ * a.1.val) % n) / n = Λ * ((i₂ * a.1.val) % n) / n :=
    fun a ↦ congrFun (congrArg Prod.fst hf) a
  have hf2 : ∀ ℓ : n.primeFactors, (i₁ % ℓ.1 ^ n.factorization ℓ.1) / ℓ.1 =
      (i₂ % ℓ.1 ^ n.factorization ℓ.1) / ℓ.1 :=
    fun ℓ ↦ congrFun (congrArg Prod.snd hf) ℓ
  clear hf hfeq hmaps hcard hTcard T f
  -- the difference `u`
  set u := i₂ - i₁ with hu
  have hu0 : 0 < u := by omega
  have huQ : u ≤ Λ ^ s * Q := by omega
  have hun : u < n := by
    have : Λ ^ s * Q < radical n * Q := Nat.mul_lt_mul_of_pos_right hrad hQpos
    rw [mul_comm (radical n), hQrad] at this
    omega
  -- for each prime `ℓ ∣ n`: `ℓ ∣ u` implies `ℓ^{b_ℓ} ∣ u`
  have hB : ∀ ℓ ∈ n.primeFactors, ℓ ∣ u → ℓ ^ n.factorization ℓ ∣ u := by
    intro ℓ hℓ hdvd
    have hprime := Nat.prime_of_mem_primeFactors hℓ
    have hb : 1 ≤ n.factorization ℓ :=
      hprime.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors hℓ)
    have hℓB : ℓ ∣ ℓ ^ n.factorization ℓ := dvd_pow_self ℓ (by omega)
    have hdiv := hf2 ⟨ℓ, hℓ⟩
    have hmodℓ : i₁ % ℓ = i₂ % ℓ := (Nat.modEq_iff_dvd' hlt.le).mpr hdvd
    have e1 := Nat.mod_add_div (i₁ % ℓ ^ n.factorization ℓ) ℓ
    have e2 := Nat.mod_add_div (i₂ % ℓ ^ n.factorization ℓ) ℓ
    rw [Nat.mod_mod_of_dvd _ hℓB] at e1 e2
    simp only at hdiv
    rw [hdiv] at e1
    have hr : i₁ % ℓ ^ n.factorization ℓ = i₂ % ℓ ^ n.factorization ℓ := by omega
    exact (Nat.modEq_iff_dvd' hlt.le).mp hr
  -- `m`, `h`, `e`
  set m := Nat.gcd u n with hm
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_right _ hn0
  have hmn : m ∣ n := Nat.gcd_dvd_right u n
  have hmu : m ∣ u := Nat.gcd_dvd_left u n
  have hnhm : n = n / m * m := (Nat.div_mul_cancel hmn).symm
  have hume : u = u / m * m := (Nat.div_mul_cancel hmu).symm
  have hh0 : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn0 hmn) hm0
  have he0 : 0 < u / m := Nat.div_pos (Nat.le_of_dvd hu0 hmu) hm0
  have hrad0 : 0 < radical n := by omega
  refine ⟨n / m, m, u / m, hh0, hm0, he0, hnhm, ?_, ?_, ?_, ?_, ?_⟩
  · -- `gcd(h, m) = 1`
    apply Nat.coprime_of_dvd
    intro q hq hqh hqm
    have hqn : q ∣ n := hqm.trans hmn
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0.ne'⟩
    have hpow := hB q hqmem (hqm.trans hmu)
    have hpowm : q ^ n.factorization q ∣ m := Nat.dvd_gcd hpow (Nat.ordProj_dvd n q)
    have hcontra : q ^ (n.factorization q + 1) ∣ n := by
      rw [pow_succ]
      calc q ^ n.factorization q * q ∣ m * q := Nat.mul_dvd_mul_right hpowm q
        _ ∣ n := by
          conv_rhs => rw [hnhm, mul_comm]
          exact Nat.mul_dvd_mul_left m hqh
    exact Nat.pow_succ_factorization_not_dvd hn0.ne' hq hcontra
  · -- `m < n`
    exact lt_of_le_of_lt (Nat.le_of_dvd hu0 hmu) hun
  · -- `gcd(e, h) = 1`
    exact Nat.coprime_div_gcd_div_gcd hm0
  · -- `e / h ≤ Λ^s / rad(n)`
    have hbound : u / m * radical n ≤ Λ ^ s * (n / m) := by
      have h1 : u * radical n ≤ Λ ^ s * Q * radical n := Nat.mul_le_mul_right _ huQ
      have h2 : Λ ^ s * Q * radical n = Λ ^ s * (n / m) * m := by
        rw [mul_assoc, hQrad, mul_assoc, ← hnhm]
      have h3 : u / m * radical n * m ≤ Λ ^ s * (n / m) * m := by
        calc u / m * radical n * m = u / m * m * radical n := by ring
          _ = u * radical n := by rw [← hume]
          _ ≤ _ := h1
          _ = _ := h2
      exact Nat.le_of_mul_le_mul_right h3 hm0
    rw [div_le_div_iff₀ (by exact_mod_cast hh0) (by exact_mod_cast hrad0)]
    exact_mod_cast hbound
  · -- the approximation
    intro a ha
    have hq := hf1 ⟨a, ha⟩
    simp only at hq
    have e1 := Nat.mod_add_div (i₁ * a.val) n
    have e2 := Nat.mod_add_div (i₂ * a.val) n
    generalize i₁ * a.val % n = x₁ at e1 hq
    generalize i₂ * a.val % n = x₂ at e2 hq
    generalize i₁ * a.val / n = q₁ at e1
    generalize i₂ * a.val / n = q₂ at e2
    have f1 := Nat.div_add_mod (Λ * x₁) n
    have f2 := Nat.div_add_mod (Λ * x₂) n
    have g1 := Nat.mod_lt (Λ * x₁) hn0
    have g2 := Nat.mod_lt (Λ * x₂) hn0
    rw [hq] at f1
    generalize Λ * x₂ / n = K at f1 f2
    generalize Λ * x₁ % n = R₁ at f1 g1
    generalize Λ * x₂ % n = R₂ at f2 g2
    have hu' : (u : ℤ) + i₁ = i₂ := by
      have : u + i₁ = i₂ := by omega
      exact_mod_cast this
    have e1' : (x₁ : ℤ) + n * q₁ = i₁ * a.val := by exact_mod_cast e1
    have e2' : (x₂ : ℤ) + n * q₂ = i₂ * a.val := by exact_mod_cast e2
    have f1' : (n : ℤ) * K + R₁ = Λ * x₁ := by exact_mod_cast f1
    have f2' : (n : ℤ) * K + R₂ = Λ * x₂ := by exact_mod_cast f2
    have g1' : (R₁ : ℤ) < n := by exact_mod_cast g1
    have g2' : (R₂ : ℤ) < n := by exact_mod_cast g2
    have hR₁ : (0 : ℤ) ≤ R₁ := Int.natCast_nonneg _
    have hR₂ : (0 : ℤ) ≤ R₂ := Int.natCast_nonneg _
    generalize hc : (x₂ : ℤ) - x₁ = c
    -- `|c| Λ < n`
    have hcΛ : |c| * Λ < n := by
      have hcR : c * Λ = (R₂ : ℤ) - R₁ := by
        rw [← hc]
        linear_combination f1' - f2'
      have k1 : c * Λ < n := by rw [hcR]; linarith
      have k2 : -(n : ℤ) < c * Λ := by rw [hcR]; linarith
      have := abs_lt.mpr ⟨k2, k1⟩
      rwa [abs_mul, abs_of_nonneg (Int.natCast_nonneg Λ)] at this
    -- `c ≡ u ⟨a⟩ (mod n)`
    have hdvd_n : (n : ℤ) ∣ (u : ℤ) * a.val - c := by
      refine ⟨(q₂ : ℤ) - q₁, ?_⟩
      have hu'' : (u : ℤ) = i₂ - i₁ := by linarith
      rw [hu'', ← hc]
      linear_combination e1' - e2'
    -- divide by `m`
    have hmc : (m : ℤ) ∣ c := by
      have h1 : (m : ℤ) ∣ (u : ℤ) * a.val - c :=
        (Int.natCast_dvd_natCast.mpr hmn).trans hdvd_n
      have h2 : (m : ℤ) ∣ (u : ℤ) * a.val :=
        Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hmu) _
      simpa using dvd_sub h2 h1
    obtain ⟨c', hc'⟩ := hmc
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hdvd_h : ((n / m : ℕ) : ℤ) ∣ ((u / m : ℕ) : ℤ) * a.val - c' := by
      have hprod : ((m : ℤ) * (n / m : ℕ)) ∣ (m : ℤ) * (((u / m : ℕ) : ℤ) * a.val - c') := by
        have e3 : (m : ℤ) * (((u / m : ℕ) : ℤ) * a.val - c') = (u : ℤ) * a.val - c := by
          rw [hc']
          have : (u : ℤ) = ((u / m : ℕ) : ℤ) * m := by exact_mod_cast hume
          rw [this]
          ring
        have e4 : (m : ℤ) * (n / m : ℕ) = n := by
          have : (n : ℤ) = ((n / m : ℕ) : ℤ) * m := by exact_mod_cast hnhm
          rw [this]
          ring
        rw [e3, e4]
        exact hdvd_n
      exact Int.dvd_of_mul_dvd_mul_left hm0'.ne' hprod
    have hbd : |c'| * Λ < ((n / m : ℕ) : ℤ) := by
      have hlt' : (m : ℤ) * (|c'| * Λ) < (m : ℤ) * (n / m : ℕ) := by
        calc (m : ℤ) * (|c'| * Λ) = |c| * Λ := by
              rw [hc', abs_mul, abs_of_pos hm0']
              ring
          _ < n := hcΛ
          _ = (m : ℤ) * (n / m : ℕ) := by
              have : (n : ℤ) = ((n / m : ℕ) : ℤ) * m := by exact_mod_cast hnhm
              rw [this]
              ring
      exact lt_of_mul_lt_mul_left hlt' hm0'.le
    have h2c : 2 * |c'| < ((n / m : ℕ) : ℤ) := by
      have hΛ' : (2 : ℤ) ≤ Λ := by exact_mod_cast hΛ
      nlinarith [abs_nonneg c']
    rw [centredResidue_eq_of_dvd_sub hdvd_h h2c]
    exact hbd

end DembowskiOstrom
