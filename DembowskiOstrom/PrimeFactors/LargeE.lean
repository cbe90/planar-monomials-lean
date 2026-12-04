module

public import DembowskiOstrom.PrimeFactors.NoRelation
public import DembowskiOstrom.Sparse.Consequence

@[expose] public section

/-!
# A lower bound for `E_p` by a power of `p`

Write-up: `primefactors.tex`, Section "A lower bound for `E`" (`sec:largeE`),
`prop:largeE` and its proof, split into:

* the choice of `L_*` (`eq:Lstar`);
* "Block decompositions": `ν A(p)` has a block decomposition of type `(k, k(c+2))` for
  `A ∈ ℛ_n(k, p^c)` and `1 ≤ ν ≤ 4p`;
* the main step: `lem:consequence` (for given constants `C₇`, `L₀`), applied to an element
  `A₁` at which `E_p(dA(p))` is minimal on `ℛ_n^*(k, p^c)`, shows that the minimum exceeds
  `p^{c-2}` once it is at least `L_*`;
* the proposition (the lower bound `L ≥ L_*` comes from `prop:norelation`) and its last
  assertion `n > p^{c-2}`.

The auxiliary facts on `ℛ_n(k,r)` (minimum, `𝒜(B) ⊆ ℛ_n(k,r)`) are in
`PrimeFactors/ClassR.lean`.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- **Choice of `L_*`** (write-up: `eq:Lstar` in proof of `prop:largeE`).  For all
`k, c ∈ ℕ` and all reals `C₇`, `L₀` there is `L_* ≥ max(L₀, 1)` with
`C₇ (k(c+2)/√L + (k+2) L^{-1/6} ln(2L)) < 1` for all `L ≥ L_*`. -/
theorem exists_Lstar (k c : ℕ) (C₇ L₀ : ℝ) :
    ∃ Lstar : ℝ, L₀ ≤ Lstar ∧ 1 ≤ Lstar ∧ ∀ L : ℝ, Lstar ≤ L →
      C₇ * ((k : ℝ) * ((c : ℝ) + 2) / Real.sqrt L +
        ((k : ℝ) + 2) * L ^ (-(1 : ℝ) / 6) * Real.log (2 * L)) < 1 := by
  set a : ℝ := (k : ℝ) * ((c : ℝ) + 2) with ha
  set b : ℝ := (k : ℝ) + 2 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set M : ℝ := |C₇| * (a + 96 * b) + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |C₇| * (a + 96 * b) := by positivity
    linarith
  clear_value a b M
  refine ⟨max (max L₀ 1) (M ^ 48), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLM : M ^ 48 ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  set u := L ^ ((1 : ℝ) / 48) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hL0 _
  have huM : M ≤ u := by
    have : (M ^ 48) ^ ((1 : ℝ) / 48) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hM1)]; norm_num
    rw [← this]; exact Real.rpow_le_rpow (by positivity) hLM (by norm_num)
  have hu1 : 1 ≤ u := le_trans hM1 huM
  have hlog : Real.log (2 * L) ≤ 96 * u := log_two_mul_le_rpow hL1
  have hlog0 : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  have hsqrt : Real.sqrt L = u ^ 24 := by
    rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hpow6 : L ^ (-(1 : ℝ) / 6) = (u ^ 8)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]; norm_num
  rw [hsqrt, hpow6]
  have hX0 : 0 ≤ a / u ^ 24 + b * (u ^ 8)⁻¹ * Real.log (2 * L) := by positivity
  have hX : a / u ^ 24 + b * (u ^ 8)⁻¹ * Real.log (2 * L) ≤ (a + 96 * b) / u := by
    have h1 : a / u ^ 24 ≤ a / u :=
      div_le_div_of_nonneg_left ha0 hu0 (le_self_pow₀ hu1 (by norm_num))
    have h2 : b * (u ^ 8)⁻¹ * Real.log (2 * L) ≤ 96 * b / u := by
      have : (u ^ 8)⁻¹ * Real.log (2 * L) ≤ 96 / u := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc Real.log (2 * L) ≤ 96 * u := hlog
          _ ≤ 96 * u * u ^ 6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu1)
          _ = u ^ 8 * (96 / u) := by field_simp
      calc b * (u ^ 8)⁻¹ * Real.log (2 * L) = b * ((u ^ 8)⁻¹ * Real.log (2 * L)) := by ring
        _ ≤ b * (96 / u) := mul_le_mul_of_nonneg_left this hb0
        _ = 96 * b / u := by ring
    calc a / u ^ 24 + b * (u ^ 8)⁻¹ * Real.log (2 * L) ≤ a / u + 96 * b / u := add_le_add h1 h2
      _ = (a + 96 * b) / u := by ring
  calc C₇ * (a / u ^ 24 + b * (u ^ 8)⁻¹ * Real.log (2 * L))
      ≤ |C₇| * (a / u ^ 24 + b * (u ^ 8)⁻¹ * Real.log (2 * L)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    _ ≤ |C₇| * ((a + 96 * b) / u) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    _ < 1 := by
        rw [mul_div_assoc', div_lt_one hu0]; linarith

/-- **Block decompositions of `ν A(p)`** (write-up: step "Block decompositions" in proof
of `prop:largeE`).  If `p ≥ 5`, `A ∈ ℛ_n(k, p^c)` and `1 ≤ ν ≤ 4p`, then the terms of `νA`
are blocks with `c + 2` digits each (as `4p · p^c < p^{c+2}`), which gives a block
decomposition of `ν A(p)` of type `(k, k(c+2))`. -/
theorem hasBlockDecomposition_of_mem_classR [NeZero n] (hp : 5 ≤ p) {k c : ℕ}
    {A : CyclicPoly n} (hA : A ∈ classR n k (p ^ c)) (ν : ℕ) (hν : 1 ≤ ν) (hν4 : ν ≤ 4 * p) :
    HasBlockDecomposition p n k (k * (c + 2)) ((ν : ZMod (p ^ n - 1)) * evalAtP p n A) := by
  classical
  have hcard : (supp A).card ≤ k := by rw [← numTerms_eq_card_supp]; exact hA.1
  refine hasBlockDecomposition_of_finset (supp A) (fun a => (ν : ℤ) * A.coeff a) (fun a => a)
    (fun _ => c + 2) (fun a ha => ?_) (fun _ _ => by omega) (fun a _ => ?_) hcard ?_ ?_
  · exact mul_ne_zero (by exact_mod_cast (show ν ≠ 0 by omega))
      (Finsupp.mem_support_iff.mp ha)
  · -- `|ν A_a| ≤ 4p · p^c < p^{c+2}`
    have h1 : |(ν : ℤ) * A.coeff a| ≤ (4 * p : ℕ) * (p : ℤ) ^ c := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast hν4) (hA.2 a) (abs_nonneg _) (by positivity)
    have h2 : ((4 * p : ℕ) : ℤ) * (p : ℤ) ^ c < (p : ℤ) ^ (c + 2) := by
      rw [pow_add, mul_comm ((p : ℤ) ^ c)]
      have hpc : (0 : ℤ) < (p : ℤ) ^ c := by positivity
      have : ((4 * p : ℕ) : ℤ) < (p : ℤ) ^ 2 := by
        push_cast
        have : (5 : ℤ) ≤ p := by exact_mod_cast hp
        nlinarith
      exact mul_lt_mul_of_pos_right this hpc
    exact lt_of_le_of_lt h1 h2
  · rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  · have hv : evalAtP p n A = ∑ a ∈ supp A, (A.coeff a : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ a.val := rfl
    rw [hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring

/-- **The minimum is large** (write-up: proof of `prop:largeE`, from "Let `L` be the least
of the numbers `E_p(dA(p))`" to "Hence `L > p^{c-2}`").  Let `C₇, L₀` be constants for
`lem:consequence` and `L_* ≥ L₀` satisfy `eq:Lstar` for `k ≥ 7`, `c ≥ 3`.  Let `p ≥ 11` be
prime and `d` satisfy (A3).  If `E_p(dA(p)) ≥ L_*` for all `A ∈ ℛ_n^*(k, p^c)`, then
`E_p(dA(p)) > p^{c-2}` for all `A ∈ ℛ_n^*(k, p^c)`.  (`lem:consequence` is applied with
`T = τ = p`, `s = k`, `D = k(c+2)` to a minimising `A₁`; if the minimum `L` were `≤ p^{c-2}`,
then `𝒜^*(⌈L⌉) ⊆ ℛ_n^*(k, p^c)` gives `eq:largeE`, and `eq:consequence` contradicts
`eq:Lstar`.) -/
theorem lt_energy_of_isConsequenceConstant {C₇ L₀ Lstar : ℝ}
    (hC : IsConsequenceConstant C₇ L₀) (hL₀ : L₀ ≤ Lstar) {k c : ℕ} (hk : 7 ≤ k) (hc : 3 ≤ c)
    (hLstar : ∀ L : ℝ, Lstar ≤ L →
      C₇ * ((k : ℝ) * ((c : ℝ) + 2) / Real.sqrt L +
        ((k : ℝ) + 2) * L ^ (-(1 : ℝ) / 6) * Real.log (2 * L)) < 1)
    [NeZero n] (hp : p.Prime) (hp11 : 11 ≤ p) {d : ZMod (p ^ n - 1)} (hd : SatisfiesA3 p n d)
    (hlow : ∀ A ∈ classRStar p n k (p ^ c), Lstar ≤ energy p n p (d * evalAtP p n A)) :
    ∀ A ∈ classRStar p n k (p ^ c), (p : ℝ) ^ (c - 2) < energy p n p (d * evalAtP p n A) := by
  have hpc1 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (by omega)
  obtain ⟨A₁, hA₁, hmin⟩ := exists_energy_le_of_mem_classRStar (n := n) (by omega : 3 ≤ p)
    (by omega : 1 ≤ k) hpc1 p d
  set L := energy p n p (d * evalAtP p n A₁) with hL
  suffices h : (p : ℝ) ^ (c - 2) < L from fun A hA => h.trans_le (hmin A hA)
  by_contra hle
  rw [not_lt] at hle
  have hLL : Lstar ≤ L := hlow A₁ hA₁
  -- the block decompositions
  have hceil : ⌈4 * (p : ℝ)⌉₊ = 4 * p := by
    rw [show (4 : ℝ) * p = ((4 * p : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  have hblocks : ∀ ν : ℕ, 1 ≤ ν → ν ≤ ⌈4 * (p : ℝ)⌉₊ →
      HasBlockDecomposition p n k (k * (c + 2)) ((ν : ZMod (p ^ n - 1)) * evalAtP p n A₁) :=
    fun ν hν hν4 => hasBlockDecomposition_of_mem_classR (by omega) hA₁.1 ν hν (hceil ▸ hν4)
  -- the hypothesis `eq:largeE`
  have hlarge : ∀ A' ∈ classA n (⌈L⌉₊ : ℝ), evalAtP p n A' ≠ 0 →
      L ≤ energy p n p (d * evalAtP p n A') := by
    intro A' hA' hA'0
    refine hmin A' ⟨classA_subset_classR hk ?_ hA', hA'0⟩
    have h1 : ⌈L⌉₊ ≤ p ^ (c - 2) := Nat.ceil_le.mpr (by exact_mod_cast hle)
    have h2 : p ^ (c - 2) + 6 ≤ p ^ c := by
      have h3 : p ^ c = p ^ (c - 2) * p ^ 2 := by rw [← pow_add]; congr 1; omega
      have h4 : 1 ≤ p ^ (c - 2) := Nat.one_le_pow _ _ (by omega)
      have h5 : 121 ≤ p ^ 2 := by nlinarith
      rw [h3]; nlinarith
    have : ⌈L⌉₊ + 6 ≤ p ^ c := by omega
    exact_mod_cast this
  have hcons := hC p n hp (by omega) d hd p p le_rfl le_rfl A₁ k (k * (c + 2)) hblocks L rfl
    (hL₀.trans hLL) hlarge
  have hpR1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [Real.logb_self_eq_one hpR1] at hcons
  have hz := hLstar L hLL
  push_cast at hcons
  have : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  rw [this] at hcons
  linarith

/-- **A lower bound for `E_p` by a power of `p`** (write-up: `prop:largeE`).  For all
integers `k ≥ 7` and `c ≥ 3` there is `p₆(k,c)` such that for every prime `p ≥ p₆(k,c)` and
every minimal counterexample `(n, d)` at `p`: `E_p(dA(p)) > p^{c-2}` for all
`A ∈ ℛ_n^*(k, p^c)`.  (Proof: `p₆(k,c) = p₅(k,c,L_*)` of `prop:norelation`.) -/
theorem lt_energy_of_isMinimalCounterexample (k c : ℕ) (hk : 7 ≤ k) (hc : 3 ≤ c) :
    ∃ p₆ : ℕ, ∀ p : ℕ, p₆ ≤ p → p.Prime → ∀ (n : ℕ) [NeZero n] (d : ZMod (p ^ n - 1)),
      IsMinimalCounterexample p n d →
      ∀ A ∈ classRStar p n k (p ^ c), (p : ℝ) ^ (c - 2) < energy p n p (d * evalAtP p n A) := by
  obtain ⟨C₇, L₀, -, -, hC⟩ := exists_consequenceConstant
  obtain ⟨Lstar, hL₀, hL1, hLstar⟩ := exists_Lstar k c C₇ L₀
  obtain ⟨p₅, hp₅⟩ := le_energy_of_isMinimalCounterexample k c (by omega) (by omega) Lstar hL1
  refine ⟨max p₅ 11, fun p hp hpp n _ d hd => ?_⟩
  exact lt_energy_of_isConsequenceConstant hC hL₀ hk hc hLstar hpp
    (le_trans (le_max_right _ _) hp) hd.1.2.1.a3
    (hp₅ p (le_trans (le_max_left _ _) hp) hpp n d hd)

/-- **The degree is larger than `p^{c-2}`** (write-up: `prop:largeE`, last assertion "In
particular, `n > p^{c-2}`"; take `A = 1` and use `E_p(d) ≤ n`).  For every `c ≥ 3` there is
`p₆` such that `n > p^{c-2}` for every prime `p ≥ p₆` and every minimal counterexample
`(n, d)` at `p`. -/
theorem pow_lt_of_isMinimalCounterexample (c : ℕ) (hc : 3 ≤ c) :
    ∃ p₆ : ℕ, ∀ p : ℕ, p₆ ≤ p → p.Prime → ∀ (n : ℕ) (d : ZMod (p ^ n - 1)),
      IsMinimalCounterexample p n d → p ^ (c - 2) < n := by
  obtain ⟨p₆, hp₆⟩ := lt_energy_of_isMinimalCounterexample 7 c le_rfl hc
  refine ⟨max p₆ 3, fun p hp hpp n d hd => ?_⟩
  have : NeZero n := ⟨by have := hd.1.1; omega⟩
  have h1 := hp₆ p (le_trans (le_max_left _ _) hp) hpp n d hd 1
    (one_mem_classRStar (le_trans (le_max_right _ _) hp) (by norm_num)
      (Nat.one_le_pow _ _ (by have := hpp.pos; omega)))
  rw [evalAtP_one, mul_one] at h1
  have h2 := energy_le p n p d
  have : ((p ^ (c - 2) : ℕ) : ℝ) < n := by push_cast; linarith
  exact_mod_cast this

end DembowskiOstrom
