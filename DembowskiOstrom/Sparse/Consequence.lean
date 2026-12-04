module

public import DembowskiOstrom.Fourier.Proof
public import DembowskiOstrom.Sparse.RandomInput

@[expose] public section

/-!
# A consequence of the Fourier inequality

Write-up: `sparse.tex`, Section "A consequence of the Fourier inequality"
(`lem:blocks`, `lem:consequence` with `eq:largeE` and `eq:consequence`).

The statement of `lem:consequence` for given constants is the `Prop`
`IsConsequenceConstant C₇ L₀`; `exists_consequenceConstant` says that admissible constants
exist.  The `Prop` form lets the later proofs (`prop:smallE`, and `prop:largeE` of
`primefactors.tex`) work with fixed constants.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- A block decomposition from a finite family of blocks. -/
theorem hasBlockDecomposition_of_finset {ι : Type*} (S : Finset ι) (c : ι → ℤ)
    (j : ι → ZMod n) (k : ι → ℕ) {s D : ℕ} {z : ZMod (p ^ n - 1)}
    (hc : ∀ i ∈ S, c i ≠ 0) (hk : ∀ i ∈ S, 0 < k i) (hck : ∀ i ∈ S, |c i| < (p : ℤ) ^ (k i))
    (hcard : S.card ≤ s) (hD : ∑ i ∈ S, k i ≤ D)
    (hz : z = ∑ i ∈ S, (c i : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (j i).val) :
    HasBlockDecomposition p n s D z := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hsum : ∑ b, k (e b) ≤ D := by
    calc ∑ b, k (e b) = ∑ x : S, k x := Equiv.sum_comp e (fun x : S => k x)
      _ = ∑ i ∈ S, k i := Finset.sum_coe_sort S k
      _ ≤ D := hD
  have heq : z = ∑ b, (c (e b) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (j (e b)).val := by
    rw [hz, ← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
  exact ⟨BlockDecomposition.mk S.card hcard (fun b => c (e b)) (fun b => j (e b))
    (fun b => k (e b)) (fun b => hc _ (e b).2) (fun b => hk _ (e b).2) (fun b => hck _ (e b).2)
    hsum heq⟩

/-- The number `k = ⌊log_p c⌋ + 1` of base-`p` digits of `c ≥ 1`: `c < p^k` and
`k ≤ 1 + log_p c`. -/
theorem digitCount_spec (hp : 2 ≤ p) {c : ℕ} (hc : c ≠ 0) :
    c < p ^ (Nat.log p c + 1) ∧ ((Nat.log p c + 1 : ℕ) : ℝ) ≤ 1 + Real.logb p c := by
  refine ⟨Nat.lt_pow_succ_log_self (by omega) c, ?_⟩
  have h1 : p ^ Nat.log p c ≤ c := Nat.pow_log_le_self p hc
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h3 : (Nat.log p c : ℝ) ≤ Real.logb p c := by
    rw [Real.le_logb_iff_rpow_le hp1 (by exact_mod_cast Nat.pos_of_ne_zero hc),
      Real.rpow_natCast]
    exact_mod_cast h1
  push_cast
  linarith

/-- `log_p x ≤ x - 1` for natural `x ≥ 1` and `p ≥ 2`. -/
theorem logb_natCast_le_sub_one (hp : 2 ≤ p) {x : ℕ} (hx : 1 ≤ x) :
    Real.logb p x ≤ (x : ℝ) - 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [Real.logb_le_iff_le_rpow hp1 (by exact_mod_cast hx),
    show (x : ℝ) - 1 = ((x - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hx]; ring, Real.rpow_natCast]
  have h1 : x - 1 < 2 ^ (x - 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (x - 1) ≤ p ^ (x - 1) := Nat.pow_le_pow_left hp _
  have : x ≤ p ^ (x - 1) := by omega
  exact_mod_cast this

/-- **Block decompositions of `ν A(p)` for `A ∈ 𝒜(B)`** (write-up:
`lem:blocks`).  Let `B ≥ 1`, `T ≥ p`, `A ∈ 𝒜(B)` and `D ≥ 7 + log_p B + 7 log_p(5T)`.
Then `ν A(p)` has a block decomposition of type `(7, D)` for every `1 ≤ ν ≤ ⌈4T⌉`.
(The write-up assumes `p ≥ 11` prime; `p ≥ 2` suffices.) -/
theorem hasBlockDecomposition_of_mem_classA [NeZero n] (hp : 2 ≤ p) {B T : ℝ} (hB : 1 ≤ B)
    (hT : (p : ℝ) ≤ T) {A : CyclicPoly n} (hA : A ∈ classA n B) {D : ℕ}
    (hD : 7 + Real.logb p B + 7 * Real.logb p (5 * T) ≤ D) (ν : ℕ) (hν : 1 ≤ ν)
    (hνT : ν ≤ ⌈4 * T⌉₊) :
    HasBlockDecomposition p n 7 D ((ν : ZMod (p ^ n - 1)) * evalAtP p n A) := by
  classical
  obtain ⟨h, hh, a, W, hW, rfl⟩ := hA
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT1 : 1 ≤ T := by linarith
  have hν5 : (ν : ℝ) ≤ 5 * T := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * T by linarith)
    have : (ν : ℝ) ≤ ⌈4 * T⌉₊ := by exact_mod_cast hνT
    linarith
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  -- the blocks, indexed by `Option (ZMod n)`
  let S : Finset (Option (ZMod n)) :=
    (if h = 0 then ∅ else {none}) ∪ W.coeff.support.image some
  let c : Option (ZMod n) → ℤ := fun i => match i with
    | none => ν * h
    | some a' => ν * W.coeff a'
  let j : Option (ZMod n) → ZMod n := fun i => match i with
    | none => a
    | some a' => a'
  let k : Option (ZMod n) → ℕ := fun i => Nat.log p (c i).natAbs + 1
  have hdisj : Disjoint (if h = 0 then (∅ : Finset (Option (ZMod n))) else {none})
      (W.coeff.support.image some) := by
    split_ifs
    · exact Finset.disjoint_empty_left _
    · simp
  have hcne : ∀ i ∈ S, c i ≠ 0 := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h1
    · split_ifs at h1 with h0
      · simp at h1
      · rw [Finset.mem_singleton.mp h1]
        simp only [c]
        exact mul_ne_zero (by exact_mod_cast (show ν ≠ 0 by omega)) h0
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp h1
      simp only [c]
      exact mul_ne_zero (by exact_mod_cast (show ν ≠ 0 by omega)) (Finsupp.mem_support_iff.mp ha')
  have hspec : ∀ i ∈ S, (c i).natAbs < p ^ k i ∧ (k i : ℝ) ≤ 1 + Real.logb p (c i).natAbs :=
    fun i hi => digitCount_spec hp (Int.natAbs_ne_zero.mpr (hcne i hi))
  refine hasBlockDecomposition_of_finset S c j k hcne (fun i _ => Nat.succ_pos _) ?_ ?_ ?_ ?_
  · intro i hi
    have := (hspec i hi).1
    rw [← Int.natCast_natAbs]
    exact_mod_cast this
  · -- at most `1 + |supp W| ≤ 7` blocks
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (if h = 0 then (∅ : Finset (Option (ZMod n))) else {none}).card ≤ 1 := by
      split_ifs <;> simp
    have h2 := Finset.card_image_le (s := W.coeff.support) (f := some)
    have h3 : W.coeff.support.card ≤ 6 := (numTerms_le_l1Norm W).trans hW
    have : W.coeff.support.card = numTerms W := rfl
    omega
  · -- `∑ k_b ≤ D`
    have hlogB : 0 ≤ Real.logb p B := Real.logb_nonneg hp1 hB
    have hlog5T : 0 ≤ Real.logb p (5 * T) := Real.logb_nonneg hp1 (by linarith)
    have hnone : h ≠ 0 → (k none : ℝ) ≤ 1 + Real.logb p (5 * T) + Real.logb p B := by
      intro h0
      have hmem : none ∈ S := Finset.mem_union_left _ (by simp [h0])
      refine (hspec none hmem).2.trans ?_
      have hpos : (0 : ℝ) < ((c none).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (hcne none hmem)
      have hle : ((c none).natAbs : ℝ) ≤ 5 * T * B := by
        simp only [c]
        rw [Int.natAbs_mul]
        push_cast
        rw [← Int.cast_abs] at hh
        have h1 : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [h1]
        have : (0 : ℝ) ≤ |(h : ℝ)| := abs_nonneg _
        have hh' : |(h : ℝ)| ≤ B := by rwa [Int.cast_abs] at hh
        calc (ν : ℝ) * |(h : ℝ)| ≤ 5 * T * B := by
              apply mul_le_mul hν5 hh' this (by linarith)
          _ = 5 * T * B := rfl
      have := Real.logb_le_logb_of_le hp1 hpos hle
      rw [Real.logb_mul (by positivity) (by positivity)] at this
      linarith
    have hsome : ∀ a' ∈ W.coeff.support, (k (some a') : ℝ) ≤
        1 + Real.logb p (5 * T) + ((W.coeff a').natAbs - 1 : ℝ) := by
      intro a' ha'
      have hmem : some a' ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha')
      refine (hspec _ hmem).2.trans ?_
      have hw1 : 1 ≤ (W.coeff a').natAbs := Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp ha')
      have heq : ((c (some a')).natAbs : ℝ) = (ν : ℝ) * ((W.coeff a').natAbs : ℝ) := by
        simp only [c]
        rw [Int.natAbs_mul]
        push_cast
        simp
      rw [heq, Real.logb_mul (by positivity) (by exact_mod_cast (show (W.coeff a').natAbs ≠ 0 by
        omega))]
      have h1 := Real.logb_le_logb_of_le hp1 (by positivity) hν5
      have h2 := logb_natCast_le_sub_one hp hw1
      linarith
    have hsum : (∑ i ∈ S, (k i : ℝ)) ≤ 7 + Real.logb p B + 7 * Real.logb p (5 * T) := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Option.some_injective _ h)]
      have hW' : ∑ a' ∈ W.coeff.support, ((W.coeff a').natAbs : ℝ) ≤ 6 := by
        have : l1Norm W = ∑ a' ∈ W.coeff.support, (W.coeff a').natAbs := rfl
        rw [← Nat.cast_sum, ← this]
        exact_mod_cast hW
      have hc6 : (W.coeff.support.card : ℝ) ≤ 6 := by
        have := (numTerms_le_l1Norm W).trans hW
        exact_mod_cast this
      have h2 : ∑ a' ∈ W.coeff.support, (k (some a') : ℝ) ≤
          6 * (1 + Real.logb p (5 * T)) := by
        calc ∑ a' ∈ W.coeff.support, (k (some a') : ℝ)
            ≤ ∑ a' ∈ W.coeff.support, (1 + Real.logb p (5 * T) + ((W.coeff a').natAbs - 1 : ℝ)) :=
              Finset.sum_le_sum hsome
          _ = W.coeff.support.card * Real.logb p (5 * T) +
                ∑ a' ∈ W.coeff.support, ((W.coeff a').natAbs : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const]
              simp only [nsmul_eq_mul, mul_one]
              ring
          _ ≤ 6 * Real.logb p (5 * T) + 6 := by nlinarith
          _ = 6 * (1 + Real.logb p (5 * T)) := by ring
      have h1 : ∑ i ∈ (if h = 0 then (∅ : Finset (Option (ZMod n))) else {none}), (k i : ℝ) ≤
          1 + Real.logb p (5 * T) + Real.logb p B := by
        split_ifs with h0
        · simp; linarith
        · rw [Finset.sum_singleton]; exact hnone h0
      linarith
    have : ((∑ i ∈ S, k i : ℕ) : ℝ) ≤ D := by push_cast; linarith
    exact_mod_cast this
  · -- the value
    rw [evalAtP_add, evalAtP_monomial, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => Option.some_injective _ h)]
    have hWv : evalAtP p n W = ∑ a' ∈ W.coeff.support, (W.coeff a' : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ a'.val := rfl
    rw [hWv, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs with h0
      · simp [h0]
      · simp [c, j]; ring
    · refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [c, j]
      push_cast
      ring

/-- **`lem:consequence` for the constants `C₇`, `L₀`** (write-up: `lem:consequence`).
For every prime `p ≥ 11`, `n ≥ 1`, `d` satisfying (A3), reals `T, τ ≥ p`, `A ∈ ℛ_n`, and
`s, D ∈ ℕ` such that `ν A(p)` has a block decomposition of type `(s, D)` for
`1 ≤ ν ≤ ⌈4T⌉`: if `L = E_T(dA(p)) ≥ L₀` and `E_τ(dA'(p)) ≥ L` for all `A' ∈ 𝒜(⌈L⌉)` with
`A'(p) ≠ 0` (`eq:largeE`), then
`1 ≤ C₇ (D/√L + (s + 1 + log_p τ) L^{-1/6} ln(2L))` (`eq:consequence`). -/
def IsConsequenceConstant (C₇ L₀ : ℝ) : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 11 ≤ p →
    ∀ d : ZMod (p ^ n - 1), SatisfiesA3 p n d →
    ∀ T τ : ℝ, (p : ℝ) ≤ T → (p : ℝ) ≤ τ → ∀ A : CyclicPoly n, ∀ s D : ℕ,
    (∀ ν : ℕ, 1 ≤ ν → ν ≤ ⌈4 * T⌉₊ →
      HasBlockDecomposition p n s D ((ν : ZMod (p ^ n - 1)) * evalAtP p n A)) →
    ∀ L : ℝ, L = energy p n T (d * evalAtP p n A) → L₀ ≤ L →
    (∀ A' ∈ classA n (⌈L⌉₊ : ℝ), evalAtP p n A' ≠ 0 →
      L ≤ energy p n τ (d * evalAtP p n A')) →
    1 ≤ C₇ * ((D : ℝ) / Real.sqrt L +
      ((s : ℝ) + 1 + Real.logb p τ) * L ^ (-(1 : ℝ) / 6) * Real.log (2 * L))

/-- `256 ln(2L) ≤ L` for `L ≥ 4096`. -/
theorem mul_log_two_mul_le {L : ℝ} (hL : 4096 ≤ L) : 256 * Real.log (2 * L) ≤ L := by
  have h1024 : Real.log 1024 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (1024 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
  have hsplit : Real.log (2 * L) = Real.log 1024 + Real.log (2 * L / 1024) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have := Real.log_le_sub_one_of_pos (show 0 < 2 * L / 1024 by positivity)
  rw [hsplit]
  nlinarith

/-- **A consequence of the Fourier inequality** (write-up: `lem:consequence`).
There are absolute constants `C₇ ≥ 1` and `L₀ ≥ 2` such that
`IsConsequenceConstant C₇ L₀` holds.  (Proof: `thm:fourier` applied to the random element
of `lem:randominput` with `α = 256 ln(2L)/L`; `C₇ = 257 C₀`.) -/
theorem exists_consequenceConstant :
    ∃ C₇ L₀ : ℝ, 1 ≤ C₇ ∧ 2 ≤ L₀ ∧ IsConsequenceConstant C₇ L₀ := by
  obtain ⟨C₀, E₀, hC₀, hE₀, hF⟩ := exists_fourierConstant
  refine ⟨257 * C₀, max E₀ 4096, by linarith, le_trans hE₀ (le_max_left _ _), ?_⟩
  intro p n _ hp hp11 d hd T τ hT hτ A s D hblocks L hL hL₀ hlarge
  have hp2 : 2 ≤ p := by omega
  have hL4096 : 4096 ≤ L := le_trans (le_max_right _ _) hL₀
  have hLE : E₀ ≤ L := le_trans (le_max_left _ _) hL₀
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log (2 * L) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have := Real.exp_one_lt_d9
    linarith
  set α := 256 * Real.log (2 * L) / L with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hL0]; exact mul_log_two_mul_le hL4096
  have hpτ : (p : ℝ) ≤ τ := hτ
  obtain ⟨Ξ, hΞ, hΞa, hΞb⟩ := exists_randomInput hp2 d hpτ hα0 hα1
  -- `eq:smallcoeff` for `Ξ`
  have hsmall : ∀ A' ∈ classA n (⌈L⌉₊ : ℝ), evalAtP p n A' ≠ 0 →
      ‖Ξ.expect (fun X => circleExp (divN p n (evalAtP p n A' * (d * evalAtP p n X))))‖ ≤
        (L ^ 4)⁻¹ := by
    intro A' hA' hA'0
    refine (hΞb _).trans ?_
    have hE := hlarge A' hA' hA'0
    have h1 : -(α * energy p n τ (d * evalAtP p n A')) / 64 ≤ -(α * L) / 64 := by
      have := mul_le_mul_of_nonneg_left hE hα0.le
      linarith
    have h2 : -(α * L) / 64 = -(4 * Real.log (2 * L)) := by
      rw [hα]; field_simp; ring
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [h2, show -(4 * Real.log (2 * L)) = Real.log (((2 * L) ^ 4)⁻¹) by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    gcongr
    linarith
  set γ := Ξ.expect (fun X => (l1Norm X : ℝ)) / ((n : ℝ) * ((p : ℝ) - 1)) with hγ
  have hfour := hF p n hp hp11 d hd T hT A L hL hLE s D hblocks Ξ hΞ hsmall γ hγ
  -- estimates
  have hp1 : (1 : ℝ) ≤ p - 1 := by
    have : (11 : ℝ) ≤ p := by exact_mod_cast hp11
    linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hLn : L ≤ n := by rw [hL]; exact energy_le p n T _
  have hK : 0 < (n : ℝ) * ((p : ℝ) - 1) := by positivity
  set lτ := Real.logb p τ with hlτ
  have hlτ0 : 0 ≤ lτ := Real.logb_nonneg (by exact_mod_cast (show 1 < p by omega))
    (by have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        linarith)
  have hγle : γ ≤ α * (1 + lτ) := by
    rw [hγ, div_le_iff₀ hK]
    linarith [hΞa]
  have hγ0 : 0 ≤ γ := by
    rw [hγ]
    refine div_nonneg (Finset.sum_nonneg fun X hX => smul_nonneg (Ξ.wt_nonneg X hX)
      (Nat.cast_nonneg _)) hK.le
  -- powers of `L`
  have r13 : L ^ ((4 : ℝ) / 3) = L * L ^ ((1 : ℝ) / 3) := by
    rw [show ((4 : ℝ) / 3) = 1 + 1 / 3 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have r16 : Real.sqrt L * L ^ (-(1 : ℝ) / 6) = L ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL0]; norm_num
  have hL13 : 0 < L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  -- `X ≤ 257 (D + (s + 1 + lτ) L^{1/3} ln(2L))`
  set P := L ^ ((1 : ℝ) / 3) * Real.log (2 * L) with hP
  have hP0 : 0 ≤ P := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hX : (D : ℝ) + (s : ℝ) * L ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) +
      L ^ ((4 : ℝ) / 3) * (γ + 1 / ((n : ℝ) * ((p : ℝ) - 1))) ≤
      257 * ((D : ℝ) + ((s : ℝ) + 1 + lτ) * L ^ ((1 : ℝ) / 3) * Real.log (2 * L)) := by
    have t1 : (s : ℝ) * L ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) ≤ (s : ℝ) * P := by
      rw [div_le_iff₀ (by linarith), hP]
      have h0 : 0 ≤ (s : ℝ) * L ^ ((1 : ℝ) / 3) := by positivity
      have h1 : 1 ≤ Real.log (2 * L) * ((p : ℝ) - 1) := by nlinarith
      calc (s : ℝ) * L ^ ((1 : ℝ) / 3) = (s : ℝ) * L ^ ((1 : ℝ) / 3) * 1 := by ring
        _ ≤ (s : ℝ) * L ^ ((1 : ℝ) / 3) * (Real.log (2 * L) * ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by ring
    have t2 : L ^ ((4 : ℝ) / 3) * γ ≤ 256 * P + 256 * (lτ * P) := by
      rw [r13]
      calc L * L ^ ((1 : ℝ) / 3) * γ ≤ L * L ^ ((1 : ℝ) / 3) * (α * (1 + lτ)) := by gcongr
        _ = 256 * P + 256 * (lτ * P) := by rw [hα, hP]; field_simp
    have t3 : L ^ ((4 : ℝ) / 3) * (1 / ((n : ℝ) * ((p : ℝ) - 1))) ≤ P := by
      rw [r13]
      have h1 : L * L ^ ((1 : ℝ) / 3) * (1 / ((n : ℝ) * ((p : ℝ) - 1))) ≤ L ^ ((1 : ℝ) / 3) := by
        rw [mul_one_div, div_le_iff₀ hK]
        have : L ≤ (n : ℝ) * ((p : ℝ) - 1) := by nlinarith
        calc L * L ^ ((1 : ℝ) / 3) = L ^ ((1 : ℝ) / 3) * L := by ring
          _ ≤ L ^ ((1 : ℝ) / 3) * ((n : ℝ) * ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left this hL13.le
      have h2 : L ^ ((1 : ℝ) / 3) ≤ P := by
        rw [hP]
        calc L ^ ((1 : ℝ) / 3) = L ^ ((1 : ℝ) / 3) * 1 := by ring
          _ ≤ L ^ ((1 : ℝ) / 3) * Real.log (2 * L) := mul_le_mul_of_nonneg_left hlog1 hL13.le
      linarith
    have hrhs : 257 * ((D : ℝ) + ((s : ℝ) + 1 + lτ) * L ^ ((1 : ℝ) / 3) * Real.log (2 * L)) =
        257 * (D : ℝ) + 257 * ((s : ℝ) * P) + 257 * P + 257 * (lτ * P) := by
      rw [hP]; ring
    rw [hrhs, mul_add]
    have : 0 ≤ (s : ℝ) * P := mul_nonneg hs0 hP0
    have : 0 ≤ lτ * P := mul_nonneg hlτ0 hP0
    linarith
  -- conclusion
  set Y := (D : ℝ) / Real.sqrt L + ((s : ℝ) + 1 + lτ) * L ^ (-(1 : ℝ) / 6) * Real.log (2 * L)
    with hY
  have e : Real.sqrt L * Y = (D : ℝ) + ((s : ℝ) + 1 + lτ) * L ^ ((1 : ℝ) / 3) *
      Real.log (2 * L) := by
    rw [hY, mul_add, mul_div_cancel₀ _ hsL.ne', ← r16]
    ring
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hfin : Real.sqrt L * 1 ≤ Real.sqrt L * (257 * C₀ * Y) := by
    calc Real.sqrt L * 1 = Real.sqrt L := mul_one _
      _ ≤ C₀ * ((D : ℝ) + (s : ℝ) * L ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) +
          L ^ ((4 : ℝ) / 3) * (γ + 1 / ((n : ℝ) * ((p : ℝ) - 1)))) := hfour
      _ ≤ C₀ * (257 * ((D : ℝ) + ((s : ℝ) + 1 + lτ) * L ^ ((1 : ℝ) / 3) *
            Real.log (2 * L))) := mul_le_mul_of_nonneg_left hX hC₀0
      _ = Real.sqrt L * (257 * C₀ * Y) := by rw [← e]; ring
  exact le_of_mul_le_mul_left hfin hsL

end DembowskiOstrom
