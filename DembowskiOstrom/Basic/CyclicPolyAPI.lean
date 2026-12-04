module

public import DembowskiOstrom.Basic.CyclicPoly
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section

/-!
# Basic API for `ℛ_n = CyclicPoly n`

Elementary facts about the definitions of `Basic/CyclicPoly`: evaluation at `p`
(`evalAtP`, a ring homomorphism `ℛ_n → ℤ/N_nℤ`, write-up: `sec:sparse` of overview.tex),
the norm `‖·‖₁` (`l1Norm`), the number of terms (`numTerms`), the support (`supp`) and
monomials.  These are used by all chapters; hypotheses are kept minimal.

* `xPow j` is the monomial `X^j = CyclicPoly.monomial j 1`.
* `powSum p n c` is `∑_{j ∈ ℤ/nℤ} c_j p^j ∈ ℤ/N_nℤ` (summed over the representatives
  `0 ≤ j < n`), for an arbitrary family of integers `c`.
-/

namespace DembowskiOstrom.CyclicPoly

variable {p n : ℕ}

/-- The monomial `X^j ∈ ℛ_n`. -/
noncomputable def xPow {n : ℕ} (j : ZMod n) : CyclicPoly n :=
  monomial j 1

/-- `∑_{j ∈ ℤ/nℤ} c_j p^j ∈ ℤ/N_nℤ`, summed over the representatives `0 ≤ j < n`. -/
def powSum (p n : ℕ) (c : ZMod n → ℤ) : ZMod (p ^ n - 1) :=
  ∑ j ∈ Finset.range n, (c (j : ZMod n) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ j

/-! ### Support -/

/-- `a ∈ supp E ↔ E_a ≠ 0`. -/
theorem mem_supp_iff {E : CyclicPoly n} {a : ZMod n} : a ∈ supp E ↔ E.coeff a ≠ 0 :=
  Finsupp.mem_support_iff

/-- `numTerms E = |supp E|`. -/
theorem numTerms_eq_card_supp (E : CyclicPoly n) : numTerms E = (supp E).card :=
  rfl

/-- `supp (E + E') ⊆ supp E ∪ supp E'`. -/
theorem supp_add_subset (E E' : CyclicPoly n) : supp (E + E') ⊆ supp E ∪ supp E' := by
  classical
  exact Finsupp.support_add

/-- Every exponent of `E E'` is the sum of an exponent of `E` and one of `E'`. -/
theorem exists_add_of_mem_supp_mul {E E' : CyclicPoly n} {a : ZMod n} (ha : a ∈ supp (E * E')) :
    ∃ b ∈ supp E, ∃ c ∈ supp E', a = b + c := by
  classical
  have h := AddMonoidAlgebra.support_coeff_mul_subset E E' ha
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.mem_add.mp h
  exact ⟨b, hb, c, hc, hbc.symm⟩

/-- The coefficients of `X^j E`: `(X^j E)_a = E_{a - j}`. -/
theorem coeff_xPow_mul (j : ZMod n) (E : CyclicPoly n) (a : ZMod n) :
    (xPow j * E).coeff a = E.coeff (a - j) := by
  unfold xPow monomial
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- `supp (X^j E) = j + supp E`. -/
theorem supp_xPow_mul (j : ZMod n) (E : CyclicPoly n) :
    supp (xPow j * E) = (supp E).image (j + ·) := by
  ext a
  rw [mem_supp_iff, coeff_xPow_mul, Finset.mem_image]
  constructor
  · intro h
    exact ⟨a - j, mem_supp_iff.mpr h, by rw [add_comm, sub_add_cancel]⟩
  · rintro ⟨b, hb, rfl⟩
    rw [add_sub_cancel_left]
    exact mem_supp_iff.mp hb

/-! ### Evaluation at `p` -/

/-- `0(p) = 0`. -/
theorem evalAtP_zero : evalAtP p n 0 = 0 := by
  simp [evalAtP]

/-- `1(p) = 1`. -/
theorem evalAtP_one : evalAtP p n 1 = 1 := by
  rw [evalAtP, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp

/-- Evaluation at `p` is additive. -/
theorem evalAtP_add (E E' : CyclicPoly n) :
    evalAtP p n (E + E') = evalAtP p n E + evalAtP p n E' := by
  classical
  unfold evalAtP
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]

/-- Evaluation at `p` commutes with negation. -/
theorem evalAtP_neg (E : CyclicPoly n) : evalAtP p n (-E) = -evalAtP p n E := by
  unfold evalAtP
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp), Finsupp.sum, Finsupp.sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  push_cast
  ring

/-- Evaluation at `p` commutes with subtraction. -/
theorem evalAtP_sub (E E' : CyclicPoly n) :
    evalAtP p n (E - E') = evalAtP p n E - evalAtP p n E' := by
  rw [sub_eq_add_neg, evalAtP_add, evalAtP_neg, ← sub_eq_add_neg]

/-- Evaluation at `p` commutes with finite sums. -/
theorem evalAtP_sum {ι : Type*} (s : Finset ι) (f : ι → CyclicPoly n) :
    evalAtP p n (∑ i ∈ s, f i) = ∑ i ∈ s, evalAtP p n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalAtP_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, evalAtP_add, ih]

/-- `(c X^a)(p) = c p^{⟨a⟩}`. -/
theorem evalAtP_monomial (a : ZMod n) (c : ℤ) :
    evalAtP p n (monomial a c) = (c : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ a.val := by
  rw [evalAtP, monomial, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- `X^j(p) = p^{⟨j⟩}`. -/
theorem evalAtP_xPow (j : ZMod n) :
    evalAtP p n (xPow j) = (p : ZMod (p ^ n - 1)) ^ j.val := by
  rw [xPow, evalAtP_monomial, Int.cast_one, one_mul]

/-- `p^n = 1` in `ℤ/N_nℤ` (for `p ≥ 1`). -/
theorem p_pow_n_eq_one (hp : 0 < p) : (p : ZMod (p ^ n - 1)) ^ n = 1 := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp
  rw [← Nat.cast_pow, show p ^ n = (p ^ n - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self,
    zero_add, Nat.cast_one]

/-- `p^k = p^{k mod n}` in `ℤ/N_nℤ`. -/
theorem p_pow_mod_n (hp : 0 < p) (k : ℕ) :
    (p : ZMod (p ^ n - 1)) ^ (k % n) = (p : ZMod (p ^ n - 1)) ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, p_pow_n_eq_one hp, one_pow, mul_one]

/-- `p^{⟨a + b⟩} = p^{⟨a⟩} p^{⟨b⟩}` in `ℤ/N_nℤ`. -/
theorem p_pow_val_add (hp : 0 < p) (hn : 0 < n) (a b : ZMod n) :
    (p : ZMod (p ^ n - 1)) ^ (a + b).val =
      (p : ZMod (p ^ n - 1)) ^ a.val * (p : ZMod (p ^ n - 1)) ^ b.val := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [ZMod.val_add, p_pow_mod_n hp, pow_add]

/-- Evaluation at `p` of a `Finsupp.sum`. -/
theorem evalAtP_finsuppSum {ι : Type*} {M : Type*} [Zero M] (f : ι →₀ M)
    (g : ι → M → CyclicPoly n) :
    evalAtP p n (f.sum g) = f.sum fun i m ↦ evalAtP p n (g i m) :=
  evalAtP_sum _ _

/-- **Evaluation at `p` is multiplicative** (write-up: `sec:sparse`, overview.tex), because
`p^n ≡ 1 (mod p^n - 1)`; this needs `p ≥ 1` and `n ≥ 1`. -/
theorem evalAtP_mul (hp : 0 < p) (hn : 0 < n) (E E' : CyclicPoly n) :
    evalAtP p n (E * E') = evalAtP p n E * evalAtP p n E' := by
  rw [AddMonoidAlgebra.mul_def, evalAtP_finsuppSum]
  simp only [evalAtP_finsuppSum]
  conv_rhs => rw [evalAtP, evalAtP, Finsupp.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hm := evalAtP_monomial (p := p) (a + b) (E.coeff a * E'.coeff b)
  unfold monomial at hm
  dsimp only
  rw [hm, p_pow_val_add hp hn]
  push_cast
  ring

/-- `E(p) = ∑_{j ∈ ℤ/nℤ} E_j p^j` in the notation `powSum`. -/
theorem evalAtP_eq_powSum (hn : 0 < n) (E : CyclicPoly n) :
    evalAtP p n E = powSum p n fun j => E.coeff j := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [evalAtP, Finsupp.sum_fintype _ _ (by simp), powSum]
  refine Finset.sum_nbij' (fun a ↦ a.val) (fun j ↦ (j : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    simpa using ZMod.val_lt a
  · intro j _
    simp
  · intro a _
    simp
  · intro j hj
    rw [Finset.mem_range] at hj
    simp [ZMod.val_cast_of_lt hj]
  · intro a _
    simp

/-! ### The norm `‖·‖₁` and the number of terms -/

/-- `‖0‖₁ = 0`. -/
theorem l1Norm_zero : l1Norm (0 : CyclicPoly n) = 0 := by
  simp [l1Norm]

/-- `‖E‖₁ = ∑_{a ∈ s} |E_a|` for every finite `s ⊇ supp E`. -/
theorem l1Norm_eq_sum_of_subset (E : CyclicPoly n) {s : Finset (ZMod n)} (h : supp E ⊆ s) :
    l1Norm E = ∑ a ∈ s, (E.coeff a).natAbs :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ ↦ Int.natAbs_zero

/-- `‖E‖₁ = 0 ↔ E = 0`. -/
theorem l1Norm_eq_zero_iff {E : CyclicPoly n} : l1Norm E = 0 ↔ E = 0 := by
  constructor
  · intro h
    rw [← AddMonoidAlgebra.coeff_eq_zero]
    ext a
    by_contra ha
    have hle := Finset.single_le_sum (f := fun a ↦ (E.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr ha)
    have : l1Norm E = ∑ a ∈ E.coeff.support, (E.coeff a).natAbs := rfl
    have hpos : 0 < (E.coeff a).natAbs := Int.natAbs_pos.mpr ha
    omega
  · rintro rfl
    exact l1Norm_zero

/-- `‖c X^a‖₁ = |c|`. -/
theorem l1Norm_monomial (a : ZMod n) (c : ℤ) : l1Norm (monomial a c) = c.natAbs := by
  rw [l1Norm, monomial, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index Int.natAbs_zero]

/-- `‖E + E'‖₁ ≤ ‖E‖₁ + ‖E'‖₁`. -/
theorem l1Norm_add_le (E E' : CyclicPoly n) : l1Norm (E + E') ≤ l1Norm E + l1Norm E' := by
  classical
  rw [l1Norm_eq_sum_of_subset _ (supp_add_subset E E'),
    l1Norm_eq_sum_of_subset E Finset.subset_union_left,
    l1Norm_eq_sum_of_subset E' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ Int.natAbs_add_le _ _

/-- `‖-E‖₁ = ‖E‖₁`. -/
theorem l1Norm_neg (E : CyclicPoly n) : l1Norm (-E) = l1Norm E := by
  unfold l1Norm
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum, Finsupp.support_neg, Finsupp.sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finsupp.neg_apply, Int.natAbs_neg]

/-- `‖E - E'‖₁ ≤ ‖E‖₁ + ‖E'‖₁`. -/
theorem l1Norm_sub_le (E E' : CyclicPoly n) : l1Norm (E - E') ≤ l1Norm E + l1Norm E' := by
  rw [sub_eq_add_neg, ← l1Norm_neg E']
  exact l1Norm_add_le _ _

/-- `‖∑_i E_i‖₁ ≤ ∑_i ‖E_i‖₁`. -/
theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → CyclicPoly n) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (l1Norm_add_le _ _).trans (by omega)

/-- `‖E E'‖₁ ≤ ‖E‖₁ ‖E'‖₁`. -/
theorem l1Norm_mul_le (E E' : CyclicPoly n) : l1Norm (E * E') ≤ l1Norm E * l1Norm E' := by
  rw [AddMonoidAlgebra.mul_def]
  refine (l1Norm_sum_le _ _).trans ?_
  rw [l1Norm, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine (l1Norm_sum_le _ _).trans ?_
  rw [l1Norm, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hm := l1Norm_monomial (n := n) (a + b) (E.coeff a * E'.coeff b)
  unfold monomial at hm
  rw [hm, Int.natAbs_mul]

/-- `‖X^j E‖₁ = ‖E‖₁`. -/
theorem l1Norm_xPow_mul (j : ZMod n) (E : CyclicPoly n) : l1Norm (xPow j * E) = l1Norm E := by
  rw [l1Norm_eq_sum_of_subset _ (supp_xPow_mul j E).subset, Finset.sum_image
    fun a _ b _ h ↦ add_left_cancel h]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [coeff_xPow_mul, add_sub_cancel_left]

/-- Every coefficient is bounded by the norm: `|E_a| ≤ ‖E‖₁`. -/
theorem natAbs_coeff_le_l1Norm (E : CyclicPoly n) (a : ZMod n) :
    (E.coeff a).natAbs ≤ l1Norm E := by
  by_cases ha : a ∈ supp E
  · exact Finset.single_le_sum (f := fun a ↦ (E.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _) ha
  · rw [mem_supp_iff, not_not] at ha
    rw [ha, Int.natAbs_zero]
    exact Nat.zero_le _

/-- The number of terms is at most the norm. -/
theorem numTerms_le_l1Norm (E : CyclicPoly n) : numTerms E ≤ l1Norm E := by
  rw [numTerms, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha ↦ Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp ha)

/-- The number of terms is subadditive. -/
theorem numTerms_add_le (E E' : CyclicPoly n) : numTerms (E + E') ≤ numTerms E + numTerms E' := by
  classical
  exact (Finset.card_le_card (supp_add_subset E E')).trans (Finset.card_union_le _ _)

/-- The number of terms of a product is at most the product of the numbers of terms. -/
theorem numTerms_mul_le (E E' : CyclicPoly n) : numTerms (E * E') ≤ numTerms E * numTerms E' :=
  AddMonoidAlgebra.card_support_coeff_mul_le E E'

end DembowskiOstrom.CyclicPoly
