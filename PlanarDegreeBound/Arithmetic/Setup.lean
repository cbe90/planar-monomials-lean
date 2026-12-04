module

public import Mathlib.Data.Int.Basic
public import PlanarDegreeBound.FiniteField.Basic

@[expose] public section

/-!
# Abstract arithmetic setup

The Fourier proof is carried out for an arbitrary setup: data (`SetupData`) together with
its laws (`SetupLaws`).  The general degree bound uses the concrete package built from
Witt vectors and the cyclotomic extension (`Arithmetic.Cyclotomic`).

The valuation is scaled as `ord_π`, not `ord_p`.  Thus `ord_π(p)=p-1`
and Stickelberger's formula is integral: the order of the relevant Gauss sum
is exactly a base-`p` digit weight.
-/

namespace PlanarDegreeBound.Arithmetic

universe u v

/-- Arithmetic data used by the explicit Fourier sums. -/
structure SetupData (p n : ℕ) (K : Type u) (C : Type v)
    [Field K] [Fintype K] [CharP K p] [Field C] where
  order : C → ℤ
  integral : C → Prop
  residue : C → K
  teichmuller : K → C
  additiveCharacter : K → K → C
  conjugate : C ≃+* C

/-- Lower valuation bound, with zero treated as having infinite order. -/
def OrderAtLeast
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (x : C) (z : ℤ) : Prop :=
  x = 0 ∨ z ≤ A.order x

/-- Exact finite valuation; in particular, the element is nonzero. -/
def HasOrder
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (x : C) (z : ℤ) : Prop :=
  x ≠ 0 ∧ A.order x = z

/-- A doubled lower bound, used to express half-sized bounds without division. -/
def TwiceOrderAtLeast
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (x : C) (z : ℤ) : Prop :=
  x = 0 ∨ z ≤ 2 * A.order x

/-- Exact doubled valuation, avoiding division by two in correlation bounds. -/
def HasTwiceOrder
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (x : C) (z : ℤ) : Prop :=
  x ≠ 0 ∧ 2 * A.order x = z

/-- All algebraic laws required of `SetupData`.  Keeping them in a separate
structure makes the assumptions of the conditional Fourier theorem visible. -/
structure SetupLaws
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) : Prop where
  order_mul : ∀ {x y : C}, x ≠ 0 → y ≠ 0 →
    A.order (x * y) = A.order x + A.order y
  order_add : ∀ {x y : C} {z : ℤ},
    OrderAtLeast A x z → OrderAtLeast A y z →
      OrderAtLeast A (x + y) z
  order_inv : ∀ {x : C}, x ≠ 0 → A.order (x⁻¹) = -A.order x
  order_p : HasOrder A (p : C) (p - 1)
  integral_iff : ∀ x : C,
    A.integral x ↔ OrderAtLeast A x 0
  integral_zero : A.integral 0
  integral_one : A.integral 1
  integral_add : ∀ {x y : C}, A.integral x → A.integral y →
    A.integral (x + y)
  integral_mul : ∀ {x y : C}, A.integral x → A.integral y →
    A.integral (x * y)
  residue_zero : A.residue 0 = 0
  residue_one : A.residue 1 = 1
  residue_add : ∀ {x y : C}, A.integral x → A.integral y →
    A.residue (x + y) = A.residue x + A.residue y
  residue_mul : ∀ {x y : C}, A.integral x → A.integral y →
    A.residue (x * y) = A.residue x * A.residue y
  residue_eq_zero_of_positive : ∀ {x : C},
    OrderAtLeast A x 1 → A.residue x = 0
  teichmuller_zero : A.teichmuller 0 = 0
  teichmuller_one : A.teichmuller 1 = 1
  teichmuller_mul : ∀ x y : K,
    A.teichmuller (x * y) = A.teichmuller x * A.teichmuller y
  teichmuller_integral : ∀ x : K, A.integral (A.teichmuller x)
  residue_teichmuller : ∀ x : K,
    A.residue (A.teichmuller x) = x
  additive_zero_index : ∀ x : K, A.additiveCharacter 0 x = 1
  additive_zero_argument : ∀ u : K, A.additiveCharacter u 0 = 1
  additive_add_index : ∀ u v x : K,
    A.additiveCharacter (u + v) x =
      A.additiveCharacter u x * A.additiveCharacter v x
  additive_add_argument : ∀ u x y : K,
    A.additiveCharacter u (x + y) =
      A.additiveCharacter u x * A.additiveCharacter u y
  additive_nonzero : ∀ u x : K, A.additiveCharacter u x ≠ 0
  additive_nontrivial : ∀ {u : K}, u ≠ 0 →
    ∃ x : K, A.additiveCharacter u x ≠ 1
  conjugate_order : ∀ {x : C}, x ≠ 0 →
    A.order (A.conjugate x) = A.order x
  conjugate_additive : ∀ u x : K,
    A.conjugate (A.additiveCharacter u x) =
      A.additiveCharacter (-u) x

/-- Natural-number scalars are integral in every arithmetic setup. -/
theorem integral_natCast
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (m : ℕ) :
    A.integral (m : C) := by
  induction m with
  | zero => simpa using hA.integral_zero
  | succ m ih =>
      rw [Nat.cast_succ]
      exact hA.integral_add ih hA.integral_one

/-- The residue operation agrees with natural-number casts. -/
theorem residue_natCast
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (m : ℕ) :
    A.residue (m : C) = (m : K) := by
  induction m with
  | zero => simpa using hA.residue_zero
  | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ,
        hA.residue_add (integral_natCast A hA m) hA.integral_one, ih,
        hA.residue_one]

/-- The valuation of one is zero. -/
theorem order_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) :
    A.order 1 = 0 := by
  have h := hA.order_mul (x := (1 : C)) (y := (1 : C)) one_ne_zero one_ne_zero
  simp only [one_mul] at h
  omega

/-- The valuation of negative one is zero. -/
theorem order_neg_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) :
    A.order (-1) = 0 := by
  have h := hA.order_mul (x := (-1 : C)) (y := (-1 : C))
    (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  simp only [neg_mul_neg, one_mul, order_one A hA] at h
  omega

/-- Valuation of a natural power of a nonzero element. -/
theorem order_pow
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : x ≠ 0) (m : ℕ) :
    A.order (x ^ m) = (m : ℤ) * A.order x := by
  induction m with
  | zero => simp [order_one A hA]
  | succ m ih =>
      rw [pow_succ, hA.order_mul (pow_ne_zero m hx) hx, ih, Nat.cast_succ]
      ring

/-- Negative one is integral in every arithmetic setup. -/
theorem integral_neg_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) :
    A.integral (-1) := by
  rw [hA.integral_iff]
  exact Or.inr (by rw [order_neg_one A hA])

/-- Integral elements are closed under negation. -/
theorem integral_neg
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : A.integral x) :
    A.integral (-x) := by
  rw [show -x = (-1 : C) * x by ring]
  exact hA.integral_mul (integral_neg_one A hA) hx

/-- Integral elements are closed under natural powers. -/
theorem integral_pow
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : A.integral x) (m : ℕ) :
    A.integral (x ^ m) := by
  induction m with
  | zero => simpa using hA.integral_one
  | succ m ih =>
      rw [pow_succ]
      exact hA.integral_mul ih hx

/-- Residue commutes with negation on integral elements. -/
theorem residue_neg
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : A.integral x) :
    A.residue (-x) = -A.residue x := by
  have h := hA.residue_add (integral_neg A hA hx) hx
  rw [neg_add_cancel, hA.residue_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Residue commutes with natural powers of an integral element. -/
theorem residue_pow
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : A.integral x) (m : ℕ) :
    A.residue (x ^ m) = A.residue x ^ m := by
  induction m with
  | zero => simpa using hA.residue_one
  | succ m ih =>
      rw [pow_succ, hA.residue_mul (integral_pow A hA hx m) hx, ih]
      exact (pow_succ _ _).symm

/-- A finite sum of integral elements is integral. -/
theorem integral_finset_sum
    {p n : ℕ} {K : Type u} {C : Type v} {ι : Type*}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (s : Finset ι) (f : ι → C)
    (hf : ∀ i ∈ s, A.integral (f i)) :
    A.integral (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA.integral_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hA.integral_add
        (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Residue commutes with finite sums of integral elements. -/
theorem residue_finset_sum
    {p n : ℕ} {K : Type u} {C : Type v} {ι : Type*}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (s : Finset ι) (f : ι → C)
    (hf : ∀ i ∈ s, A.integral (f i)) :
    A.residue (∑ i ∈ s, f i) = ∑ i ∈ s, A.residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA.residue_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hA.residue_add
          (hf a (Finset.mem_insert_self a s))
          (integral_finset_sum A hA s f
            (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- A sum over a finite type of integral elements is integral. -/
theorem integral_fintype_sum
    {p n : ℕ} {K : Type u} {C : Type v} {ι : Type*}
    [Field K] [Fintype K] [CharP K p] [Field C] [Fintype ι]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (f : ι → C) (hf : ∀ i, A.integral (f i)) :
    A.integral (∑ i, f i) :=
  integral_finset_sum A hA Finset.univ f (fun i _ ↦ hf i)

/-- Residue commutes with a sum over a finite type of integral elements. -/
theorem residue_fintype_sum
    {p n : ℕ} {K : Type u} {C : Type v} {ι : Type*}
    [Field K] [Fintype K] [CharP K p] [Field C] [Fintype ι]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (f : ι → C) (hf : ∀ i, A.integral (f i)) :
    A.residue (∑ i, f i) = ∑ i, A.residue (f i) :=
  residue_finset_sum A hA Finset.univ f (fun i _ ↦ hf i)

/-- An integral element with nonzero residue has valuation zero. -/
theorem order_eq_zero_of_integral_of_residue_ne_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : A.integral x) (hres : A.residue x ≠ 0) :
    A.order x = 0 := by
  have hx0 : x ≠ 0 := by
    intro hx0
    subst x
    exact hres hA.residue_zero
  have hnonneg : 0 ≤ A.order x := by
    rcases (hA.integral_iff x).mp hx with hzero | horder
    · exact (hx0 hzero).elim
    · exact horder
  by_contra horder
  have hpositive : (1 : ℤ) ≤ A.order x := by omega
  exact hres (hA.residue_eq_zero_of_positive (Or.inr hpositive))

/-- The inverse of an integral element with nonzero residue is integral. -/
theorem integral_inv_of_residue_ne_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) {x : C}
    (hx : A.integral x) (hres : A.residue x ≠ 0) :
    A.integral x⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro hx0
    subst x
    exact hres hA.residue_zero
  rw [hA.integral_iff]
  right
  rw [hA.order_inv hx0, order_eq_zero_of_integral_of_residue_ne_zero A hA hx hres]
  simp

/-- For a positive exponent endpoint, its residue is `-1`. -/
theorem residue_exponentModulus_of_pos
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (htop : 0 < Planar.exponentModulus p n) :
    A.residue (Planar.exponentModulus p n : C) = -1 := by
  rw [residue_natCast A hA]
  have hn : n ≠ 0 := by
    intro hn
    subst n
    simp [Planar.exponentModulus] at htop
  have hle : 1 ≤ p ^ n := by
    unfold Planar.exponentModulus at htop
    omega
  rw [Planar.exponentModulus, Nat.cast_sub hle,
    Nat.cast_pow, CharP.cast_eq_zero K p,
    zero_pow hn, zero_sub, Nat.cast_one]

/-- A positive exponent endpoint is nonzero in the coefficient field. -/
theorem exponentModulusCast_ne_zero_of_pos
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (htop : 0 < Planar.exponentModulus p n) :
    (Planar.exponentModulus p n : C) ≠ 0 := by
  intro hzero
  have hres := congrArg A.residue hzero
  rw [residue_exponentModulus_of_pos A hA htop, hA.residue_zero] at hres
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hres

/-- The inverse of a positive exponent endpoint is integral. -/
theorem integral_exponentModulus_inv_of_pos
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (htop : 0 < Planar.exponentModulus p n) :
    A.integral (Planar.exponentModulus p n : C)⁻¹ :=
  integral_inv_of_residue_ne_zero A hA
    (integral_natCast A hA (Planar.exponentModulus p n))
    (by rw [residue_exponentModulus_of_pos A hA htop]; exact neg_ne_zero.mpr one_ne_zero)

/-- The field cardinality is nonzero in the coefficient field. -/
theorem cardCast_ne_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) :
    (Fintype.card K : C) ≠ 0 := by
  obtain ⟨m, _, hcard⟩ := FiniteField.card (K := K) p
  rw [hcard, Nat.cast_pow]
  exact pow_ne_zero m hA.order_p.1

/-- The scaled valuation of the finite-field cardinality is `n * (p - 1)`. -/
theorem order_cardCast
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K) :
    A.order (Fintype.card K : C) = ((n * (p - 1) : ℕ) : ℤ) := by
  have hp0 : p ≠ 0 := by
    intro hp
    subst p
    exact hA.order_p.1 (by simp)
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
  change Fintype.card K = PlanarDegreeBound.fieldOrder p n at hcard
  rw [hcard, PlanarDegreeBound.fieldOrder, Nat.cast_pow,
    order_pow A hA hA.order_p.1, hA.order_p.2, Nat.cast_mul,
    Nat.cast_sub hp, Nat.cast_one]

/-- The nonzero-multiplicative-group cardinality `q - 1` is nonzero in the
coefficient field. -/
theorem exponentModulusCast_ne_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K) :
    (Planar.exponentModulus p n : C) ≠ 0 := by
  have htop : Planar.exponentModulus p n = Fintype.card K - 1 := by
    change Fintype.card K = p ^ n at hcard
    rw [Planar.exponentModulus, ← hcard]
  apply exponentModulusCast_ne_zero_of_pos A hA
  rw [htop]
  exact Nat.sub_pos_of_lt Fintype.one_lt_card

/-- A concrete coefficient field together with all setup laws. -/
structure Package (p n : ℕ) (K : Type u)
    [kField : Field K] [kFintype : Fintype K] [kCharP : CharP K p] where
  Coeff : Type u
  coeffField : Field Coeff
  data : @SetupData p n K Coeff kField kFintype kCharP coeffField
  laws : @SetupLaws p n K Coeff kField kFintype kCharP coeffField data

end PlanarDegreeBound.Arithmetic
