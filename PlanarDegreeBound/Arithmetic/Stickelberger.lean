module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import PlanarDegreeBound.Arithmetic.Cyclotomic
public import PlanarDegreeBound.Arithmetic.GaussSum

@[expose] public section

/-!
# Exact Stickelberger valuation

This module proves the exact valuation formula for inverse-character Gauss
sums. The project order is normalized by the ramified uniformizer, so the
generic case has integral order `s_p(j)`; the exceptional character
`j = q - 1` has order zero.

The proof uses Jacobi-sum recurrences for nonzero base-`p` digits, Frobenius
invariance for zero digits, and the product formula for complementary Gauss
sums to determine the order of the first Gauss sum.  A final multiplicative
shift transports the result from the canonical additive character to every
nonzero additive index.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Arithmetic

universe u v

def ExactStickelberger
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) : Prop :=
  ∀ (u : K) (j : ℕ), u ≠ 0 →
    PlanarDegreeBound.InExponentRange p n j →
      if j = Planar.exponentModulus p n then
        HasOrder A (inverseCharacterGaussSum A u j) 0
      else
        HasOrder A (inverseCharacterGaussSum A u j)
          (Planar.digitWeight p j)

def PackageSatisfiesStickelberger
    {p n : ℕ} {K : Type u}
    [kField : Field K] [kFintype : Fintype K] [kCharP : CharP K p]
    (P : Package p n K) : Prop :=
  @ExactStickelberger p n K P.Coeff
    kField kFintype kCharP P.coeffField P.data

noncomputable def negativeMulChar
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (a : ℕ) : MulChar K C :=
  (PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ a)⁻¹

noncomputable def stickGauss
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (u : K) (a : ℕ) : C :=
  _root_.gaussSum (negativeMulChar A hA a)
    (PlanarDegreeBound.Characters.additiveCharacterHom A hA u)

@[simp] lemma negativeMulChar_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) :
    negativeMulChar A hA 0 = 1 := by
  simp [negativeMulChar]

lemma negativeMulChar_add
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (a b : ℕ) :
    negativeMulChar A hA a * negativeMulChar A hA b =
      negativeMulChar A hA (a + b) := by
  simp [negativeMulChar, pow_add, mul_comm]

lemma negativeMulChar_ne_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha0 : a ≠ 0) (halt : a < Planar.exponentModulus p n) :
    negativeMulChar A hA a ≠ 1 := by
  rw [negativeMulChar, inv_ne_one]
  intro h
  have hdiv :=
    (PlanarDegreeBound.Characters.teichmullerMulChar_pow_eq_one_iff
      A hA hcard a).mp h
  exact (Nat.not_le_of_gt halt) (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdiv)

lemma negativeMulChar_eq_complement
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha : a ≤ Planar.exponentModulus p n) :
    negativeMulChar A hA a =
      PlanarDegreeBound.Characters.teichmullerMulChar A hA ^
        (Planar.exponentModulus p n - a) := by
  let τ := PlanarDegreeBound.Characters.teichmullerMulChar A hA
  have htop : τ ^ Planar.exponentModulus p n = 1 :=
    (PlanarDegreeBound.Characters.teichmullerMulChar_pow_eq_one_iff
      A hA hcard _).mpr (dvd_refl _)
  change (τ ^ a)⁻¹ = τ ^ (Planar.exponentModulus p n - a)
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel ha, htop]

lemma negativeMulChar_integral
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha : a < Planar.exponentModulus p n) (x : K) :
    A.integral (negativeMulChar A hA a x) := by
  rw [negativeMulChar_eq_complement A hA hcard ha.le,
    MulChar.pow_apply' _ (Nat.sub_pos_of_lt ha).ne',
    PlanarDegreeBound.Characters.teichmullerMulChar_apply]
  exact integral_pow A hA (hA.teichmuller_integral x) _

lemma residue_negativeMulChar
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha : a < Planar.exponentModulus p n) (x : K) :
    A.residue (negativeMulChar A hA a x) =
      x ^ (Planar.exponentModulus p n - a) := by
  rw [negativeMulChar_eq_complement A hA hcard ha.le,
    MulChar.pow_apply' _ (Nat.sub_pos_of_lt ha).ne',
    PlanarDegreeBound.Characters.teichmullerMulChar_apply,
    residue_pow A hA (hA.teichmuller_integral x),
    hA.residue_teichmuller]

private lemma finiteField_sum_pow
    {K : Type u} [Field K] [Fintype K] (i : ℕ) (hi : i ≠ 0) :
    (∑ x : K, x ^ i) =
      if Fintype.card K - 1 ∣ i then -1 else 0 := by
  classical
  let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
  have huniv : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, Finset.mem_sdiff, Finset.mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    (∑ x : K, x ^ i) = ∑ x ∈ Finset.univ \ {(0 : K)}, x ^ i := by
      rw [← Finset.sum_sdiff ({0} : Finset K).subset_univ,
        Finset.sum_singleton, zero_pow hi, add_zero]
    _ = ∑ x : Kˣ, ((x : K) ^ i) := by
      simp [φ, ← huniv, Finset.univ.sum_map φ]
    _ = if Fintype.card K - 1 ∣ i then -1 else 0 :=
      FiniteField.sum_pow_units K i

lemma jacobiSum_integral
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha1 : 1 < a) (hatop : a < Planar.exponentModulus p n) :
    A.integral (_root_.jacobiSum
      (negativeMulChar A hA 1) (negativeMulChar A hA (a - 1))) := by
  classical
  unfold _root_.jacobiSum
  apply integral_fintype_sum A hA
  intro x
  apply hA.integral_mul
  · exact negativeMulChar_integral A hA hcard (by omega) x
  · exact negativeMulChar_integral A hA hcard (by omega) (1 - x)

lemma residue_jacobiSum
    {p n : ℕ} {K : Type u} {C : Type v}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha1 : 1 < a) (hatop : a < Planar.exponentModulus p n) :
    A.residue (_root_.jacobiSum
      (negativeMulChar A hA 1) (negativeMulChar A hA (a - 1))) = -(a : K) := by
  classical
  unfold _root_.jacobiSum
  calc
    A.residue (∑ x : K,
        negativeMulChar A hA 1 x * negativeMulChar A hA (a - 1) (1 - x)) =
        ∑ x : K, A.residue
          (negativeMulChar A hA 1 x * negativeMulChar A hA (a - 1) (1 - x)) := by
      apply residue_fintype_sum A hA
      intro x
      exact hA.integral_mul
        (negativeMulChar_integral A hA hcard (by omega) x)
        (negativeMulChar_integral A hA hcard (by omega) (1 - x))
    _ = ∑ x : K,
        A.residue (negativeMulChar A hA 1 x) *
          A.residue (negativeMulChar A hA (a - 1) (1 - x)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact hA.residue_mul
        (negativeMulChar_integral A hA hcard (by omega) x)
        (negativeMulChar_integral A hA hcard (by omega) (1 - x))
    _ = ∑ x : K,
        x ^ (Planar.exponentModulus p n - 1) *
          (1 - x) ^ (Planar.exponentModulus p n - (a - 1)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [residue_negativeMulChar A hA hcard (by omega),
        residue_negativeMulChar A hA hcard (by omega)]
    _ = -(a : K) := by
      let N := Planar.exponentModulus p n
      let m := N - (a - 1)
      have hNcard : N = Fintype.card K - 1 := by
        have hcardEq : Fintype.card K = p ^ n := by
          simpa [PlanarDegreeBound.HasFieldOrder,
            PlanarDegreeBound.fieldOrder] using hcard
        simp [N, Planar.exponentModulus, hcardEq]
      have hN : 0 < N := by omega
      have hm1 : 1 < m := by
        dsimp [m]
        omega
      have hmN : m < N := by
        dsimp [m]
        omega
      have hma : m + a = Fintype.card K := by
        dsimp [m]
        rw [hNcard]
        omega
      have hpow (x : K) :
          (1 - x) ^ m = ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ k * x ^ k * (m.choose k : K) := by
        rw [show 1 - x = -x + 1 by ring, add_pow]
        apply Finset.sum_congr rfl
        intro k hk
        rw [neg_pow, one_pow]
        ring
      change (∑ x : K, x ^ (N - 1) * (1 - x) ^ m) = -(a : K)
      simp_rw [hpow]
      calc
        (∑ x : K, x ^ (N - 1) *
            ∑ k ∈ Finset.range (m + 1),
              (-1 : K) ^ k * x ^ k * (m.choose k : K)) =
            ∑ x : K, ∑ k ∈ Finset.range (m + 1),
              x ^ (N - 1) *
                ((-1 : K) ^ k * x ^ k * (m.choose k : K)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.range (m + 1), ∑ x : K,
              x ^ (N - 1) *
                ((-1 : K) ^ k * x ^ k * (m.choose k : K)) := by
          rw [Finset.sum_comm]
        _ =
            ∑ k ∈ Finset.range (m + 1),
              ((-1 : K) ^ k * (m.choose k : K)) *
                ∑ x : K, x ^ (N - 1 + k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [pow_add]
          ring
        _ = ((-1 : K) ^ 1 * (m.choose 1 : K)) *
              ∑ x : K, x ^ (N - 1 + 1) := by
          apply Finset.sum_eq_single 1
          · intro k hk hk1
            have hklt : k ≤ m := by simpa using hk
            have hexp : N - 1 + k ≠ 0 := by omega
            have hndvd : ¬N ∣ N - 1 + k := by
              rintro ⟨c, hc⟩
              have hlt : N - 1 + k < N * 2 := by omega
              have hpos : 0 < c := by
                by_contra hc0
                have : c = 0 := Nat.eq_zero_of_not_pos hc0
                subst c
                simp at hc
                omega
              have hc_lt : c < 2 := by
                apply (Nat.mul_lt_mul_left hN).mp
                rw [← hc]
                exact hlt
              have : c = 1 := by omega
              subst c
              simp at hc
              omega
            rw [finiteField_sum_pow (N - 1 + k) hexp]
            rw [ite_eq_right]
            · ring
            · simpa [hNcard] using hndvd
          · intro hm0
            exfalso
            apply hm0
            exact Finset.mem_range.mpr (by omega)
        _ = (m : K) := by
          have hsum : (∑ x : K, x ^ (N - 1 + 1)) = -1 := by
            have hexp : N - 1 + 1 = N := by omega
            rw [hexp, finiteField_sum_pow N hN.ne', ite_eq_left]
            simp [hNcard]
          rw [hsum, Nat.choose_one_right]
          ring
        _ = -(a : K) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← Nat.cast_add, hma]
          exact FiniteField.cast_card_eq_zero K

lemma jacobiSum_order_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha1 : 1 < a) (hatop : a < Planar.exponentModulus p n)
    (hamod : a % p ≠ 0) :
    A.order (_root_.jacobiSum
      (negativeMulChar A hA 1) (negativeMulChar A hA (a - 1))) = 0 := by
  apply order_eq_zero_of_integral_of_residue_ne_zero A hA
  · exact jacobiSum_integral A hA hcard ha1 hatop
  · rw [residue_jacobiSum A hA hcard ha1 hatop]
    exact neg_ne_zero.mpr (by
      intro hacast
      have hdiv : p ∣ a := (CharP.cast_eq_zero_iff K p a).mp hacast
      exact hamod ((Nat.dvd_iff_mod_eq_zero).mp hdiv))

lemma jacobiSum_ne_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha1 : 1 < a) (hatop : a < Planar.exponentModulus p n)
    (hamod : a % p ≠ 0) :
    _root_.jacobiSum
      (negativeMulChar A hA 1) (negativeMulChar A hA (a - 1)) ≠ 0 := by
  intro hzero
  have hres := congrArg A.residue hzero
  rw [residue_jacobiSum A hA hcard ha1 hatop, hA.residue_zero] at hres
  have hacast : (a : K) ≠ 0 := by
    intro hacast
    have hdiv : p ∣ a := (CharP.cast_eq_zero_iff K p a).mp hacast
    exact hamod ((Nat.dvd_iff_mod_eq_zero).mp hdiv)
  exact (neg_ne_zero.mpr hacast) hres

lemma stickGauss_ne_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {u : K} (hu : u ≠ 0) {a : ℕ} (ha0 : a ≠ 0)
    (hatop : a < Planar.exponentModulus p n) :
    stickGauss A hA u a ≠ 0 := by
  have hψ :
      AddChar.IsPrimitive
        (PlanarDegreeBound.Characters.additiveCharacterHom A hA u) :=
    AddChar.IsPrimitive.of_ne_one
      (PlanarDegreeBound.Characters.additiveCharacterHom_ne_one A hA hu)
  exact _root_.gaussSum_ne_zero_of_nontrivial
    (cardCast_ne_zero A hA)
    (negativeMulChar_ne_one A hA hcard ha0 hatop) hψ

lemma stickGauss_order_step
    {p n : ℕ} {K : Type u} {C : Type v}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {u : K} (hu : u ≠ 0) {a : ℕ}
    (ha1 : 1 < a) (hatop : a < Planar.exponentModulus p n)
    (hamod : a % p ≠ 0) :
    A.order (stickGauss A hA u a) =
      A.order (stickGauss A hA u 1) +
        A.order (stickGauss A hA u (a - 1)) := by
  let ψ := PlanarDegreeBound.Characters.additiveCharacterHom A hA u
  let J := _root_.jacobiSum
    (negativeMulChar A hA 1) (negativeMulChar A hA (a - 1))
  have hchar :
      negativeMulChar A hA 1 * negativeMulChar A hA (a - 1) =
        negativeMulChar A hA a := by
    rw [negativeMulChar_add]
    congr
    omega
  have hprod := _root_.jacobiSum_mul_nontrivial
    (ψ := ψ) (hchar ▸ negativeMulChar_ne_one A hA hcard (by omega) hatop)
  rw [hchar] at hprod
  have hga : stickGauss A hA u a ≠ 0 :=
    stickGauss_ne_zero A hA hcard hu (by omega) hatop
  have hg1 : stickGauss A hA u 1 ≠ 0 :=
    stickGauss_ne_zero A hA hcard hu one_ne_zero (by omega)
  have hgapred : stickGauss A hA u (a - 1) ≠ 0 :=
    stickGauss_ne_zero A hA hcard hu (by omega) (by omega)
  have hJ : J ≠ 0 := jacobiSum_ne_zero A hA hcard ha1 hatop hamod
  have hJorder : A.order J = 0 :=
    jacobiSum_order_zero A hA hcard ha1 hatop hamod
  change _root_.gaussSum (negativeMulChar A hA a) ψ ≠ 0 at hga
  change _root_.gaussSum (negativeMulChar A hA 1) ψ ≠ 0 at hg1
  change _root_.gaussSum (negativeMulChar A hA (a - 1)) ψ ≠ 0 at hgapred
  change A.order (_root_.gaussSum (negativeMulChar A hA a) ψ) = _
  calc
    A.order (_root_.gaussSum (negativeMulChar A hA a) ψ) =
        A.order (_root_.gaussSum (negativeMulChar A hA a) ψ * J) := by
      rw [hA.order_mul hga hJ, hJorder, add_zero]
    _ = A.order
        (_root_.gaussSum (negativeMulChar A hA 1) ψ *
          _root_.gaussSum (negativeMulChar A hA (a - 1)) ψ) := by
      rw [hprod]
    _ = A.order (_root_.gaussSum (negativeMulChar A hA 1) ψ) +
        A.order (_root_.gaussSum (negativeMulChar A hA (a - 1)) ψ) := by
      rw [hA.order_mul hg1 hgapred]

lemma digitWeight_eq_mod_add_div
    {p a : ℕ} (hp : 1 < p) (ha : a ≠ 0) :
    Planar.digitWeight p a =
      a % p + Planar.digitWeight p (a / p) := by
  unfold Planar.digitWeight
  rw [Nat.digits_eq_cons_digits_div hp ha, List.sum_cons]

lemma digitWeight_one {p : ℕ} (hp : 1 < p) :
    Planar.digitWeight p 1 = 1 := by
  simp [Planar.digitWeight, Nat.digits_of_lt p 1 one_ne_zero hp]

lemma digitWeight_eq_div_of_mod_eq_zero
    {p a : ℕ} (hp : 1 < p) (ha : a ≠ 0) (hamod : a % p = 0) :
    Planar.digitWeight p a =
      Planar.digitWeight p (a / p) := by
  rw [digitWeight_eq_mod_add_div hp ha, hamod, zero_add]

lemma digitWeight_pred_of_mod_ne_zero
    {p a : ℕ} (hp : 1 < p) (ha1 : 1 < a) (hamod : a % p ≠ 0) :
    Planar.digitWeight p a =
      Planar.digitWeight p (a - 1) + 1 := by
  let r := a % p
  let q := a / p
  have hrpos : 0 < r := Nat.pos_of_ne_zero hamod
  have hrlt : r < p := Nat.mod_lt _ (by omega)
  have hadecomp : r + p * q = a := Nat.mod_add_div a p
  have hpred : a - 1 = (r - 1) + p * q := by omega
  have hpred0 : r - 1 ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hr, hq⟩
    rw [hr, hq] at hpred
    simp at hpred
    omega
  rw [digitWeight_eq_mod_add_div hp (by omega)]
  rw [hpred]
  change r + (Nat.digits p q).sum =
    (Nat.digits p ((r - 1) + p * q)).sum + 1
  rw [Nat.digits_add p hp (r - 1) q (by omega) hpred0, List.sum_cons]
  change r + Planar.digitWeight p q =
    (r - 1 + Planar.digitWeight p q) + 1
  omega

lemma negativeMulChar_inv_apply_unit
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    {a : ℕ} (ha : a ≠ 0) (u : Kˣ) :
    (negativeMulChar A hA a)⁻¹ (u : K) = A.teichmuller (u : K) ^ a := by
  simp [negativeMulChar, MulChar.pow_apply' _ ha,
    PlanarDegreeBound.Characters.teichmullerMulChar_apply]

lemma negativeMulChar_inv_apply_unit_order_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    {a : ℕ} (ha : a ≠ 0) (u : Kˣ) :
    A.order ((negativeMulChar A hA a)⁻¹ (u : K)) = 0 := by
  rw [negativeMulChar_inv_apply_unit A hA ha]
  apply order_eq_zero_of_integral_of_residue_ne_zero A hA
  · exact integral_pow A hA (hA.teichmuller_integral (u : K)) a
  · rw [residue_pow A hA (hA.teichmuller_integral (u : K)),
      hA.residue_teichmuller]
    exact pow_ne_zero a u.ne_zero

lemma additiveCharacterHom_inv
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (u : K) :
    (PlanarDegreeBound.Characters.additiveCharacterHom A hA u)⁻¹ =
      PlanarDegreeBound.Characters.additiveCharacterHom A hA (-u) := by
  ext x
  simpa only [AddChar.inv_apply,
    PlanarDegreeBound.Characters.additiveCharacterHom_apply] using
      (PlanarDegreeBound.Characters.additiveCharacter_neg_index_eq_neg_argument
        A hA u x).symm

lemma order_neg
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    {x : C} (hx : x ≠ 0) : A.order (-x) = A.order x := by
  rw [show -x = (-1 : C) * x by ring,
    hA.order_mul (neg_ne_zero.mpr one_ne_zero) hx,
    order_neg_one A hA, zero_add]

lemma inverseCharacterGaussSum_eq_neg_stickGauss
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (u : K) {j : ℕ} (hj : PlanarDegreeBound.InExponentRange p n j)
    (hj0 : j ≠ 0) (hjtop : j ≠ Planar.exponentModulus p n) :
    inverseCharacterGaussSum A u j = -stickGauss A hA u j := by
  have hinv : PlanarDegreeBound.inverseExponent p n j =
      Planar.exponentModulus p n - j := by
    simp [PlanarDegreeBound.inverseExponent, hj0, hjtop]
  have hchar := negativeMulChar_eq_complement A hA hcard hj
  unfold inverseCharacterGaussSum stickGauss
  rw [gaussSum_eq_neg_mathlibGaussSum, hinv, ← hchar]

lemma inverseCharacterGaussSum_zero_eq_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    {u : K} (hu : u ≠ 0) :
    inverseCharacterGaussSum A u 0 = 1 := by
  have hψ := PlanarDegreeBound.Characters.additiveCharacterHom_ne_one A hA hu
  unfold inverseCharacterGaussSum
  rw [show PlanarDegreeBound.inverseExponent p n 0 = 0 by
      simp [PlanarDegreeBound.inverseExponent],
    gaussSum_eq_neg_mathlibGaussSum A hA u 0, pow_zero,
    _root_.gaussSum_one_left hψ]
  simp

lemma inverseCharacterGaussSum_top_eq_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (htop : 0 < Planar.exponentModulus p n)
    {u : K} (hu : u ≠ 0) :
    inverseCharacterGaussSum A u (Planar.exponentModulus p n) = 1 := by
  have hψ := PlanarDegreeBound.Characters.additiveCharacterHom_ne_one A hA hu
  have hchar : PlanarDegreeBound.Characters.teichmullerMulChar A hA ^
      Planar.exponentModulus p n = 1 :=
    (PlanarDegreeBound.Characters.teichmullerMulChar_pow_eq_one_iff
      A hA hcard _).mpr (dvd_refl _)
  unfold inverseCharacterGaussSum
  rw [show PlanarDegreeBound.inverseExponent p n
      (Planar.exponentModulus p n) =
        Planar.exponentModulus p n by
      simp [PlanarDegreeBound.inverseExponent, htop.ne'],
    gaussSum_eq_neg_mathlibGaussSum A hA u
      (Planar.exponentModulus p n), hchar,
    _root_.gaussSum_one_left hψ]
  simp

section ConcreteFrobenius

variable {p n : ℕ} {K : Type u}
  [Fact p.Prime] [Field K] [Fintype K] [CharP K p]

omit [CharP K p] in
lemma finiteField_trace_pow_prime [Algebra (ZMod p) K] (x : K) :
    Algebra.trace (ZMod p) K (x ^ p) = Algebra.trace (ZMod p) K x := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have h := Algebra.trace_eq_of_algEquiv σ x
  simpa [σ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using h

lemma ramifiedAdditiveCharacter_pow_prime
    (hpodd : Odd p) (x : K) :
    (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).additiveCharacter
        1 (x ^ p) =
      (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).additiveCharacter
        1 x := by
  let : PerfectRing K p := inferInstance
  let : IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K)) :=
    ramifiedIntegersIsDiscreteValuationRing hpodd
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  change ramifiedAdditiveCharacter (p := p) (K := K) hpodd 1 (x ^ p) =
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd 1 x
  simp only [ramifiedAdditiveCharacter, one_mul]
  rw [finiteField_trace_pow_prime]

lemma ramifiedNegativeMulChar_mul_prime
    (hpodd : Odd p) {b : ℕ} (hb : b ≠ 0) (x : K) :
    negativeMulChar
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd)
        (p * b) x =
      negativeMulChar
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd)
        b (x ^ p) := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [negativeMulChar, MulChar.inv_apply',
    MulChar.pow_apply' _ (Nat.mul_ne_zero hp0 hb), MulChar.pow_apply' _ hb,
    PlanarDegreeBound.Characters.teichmullerMulChar_apply]
  rw [pow_mul,
    ← PlanarDegreeBound.Characters.teichmuller_pow A hA,
    inv_pow]

lemma ramifiedStickGauss_mul_prime
    (hpodd : Odd p) {b : ℕ} (hb : b ≠ 0) :
    stickGauss
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1 (p * b) =
      stickGauss
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1 b := by
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hσ : Function.Bijective (fun x : K ↦ x ^ p) := by
    simpa [σ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
      σ.bijective
  unfold stickGauss _root_.gaussSum
  apply Fintype.sum_bijective (fun x : K ↦ x ^ p) hσ
  intro x
  rw [ramifiedNegativeMulChar_mul_prime hpodd hb]
  congr 1
  change (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).additiveCharacter
      1 x =
    (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).additiveCharacter
      1 (x ^ p)
  exact (ramifiedAdditiveCharacter_pow_prime (n := n) hpodd x).symm

lemma ramifiedAdditiveCharacterHom_eq_mulShift
    (hpodd : Odd p) {u : K} (hu : u ≠ 0) :
    PlanarDegreeBound.Characters.additiveCharacterHom
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) u =
      (PlanarDegreeBound.Characters.additiveCharacterHom
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1).mulShift
          (Units.mk0 u hu : Kˣ) := by
  let : PerfectRing K p := inferInstance
  let : IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K)) :=
    ramifiedIntegersIsDiscreteValuationRing hpodd
  ext x
  change ramifiedAdditiveCharacter (p := p) (K := K) hpodd u x =
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd 1 (u * x)
  simp [ramifiedAdditiveCharacter]

lemma ramifiedStickGauss_order_eq_one_index
    (hpodd : Odd p) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {u : K} (hu : u ≠ 0) {a : ℕ} (ha0 : a ≠ 0)
    (hatop : a < Planar.exponentModulus p n) :
    (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).order
        (stickGauss
          (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
          (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) u a) =
      (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).order
        (stickGauss
          (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
          (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1 a) := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  let u' : Kˣ := Units.mk0 u hu
  let χ := negativeMulChar A hA a
  let ψ := PlanarDegreeBound.Characters.additiveCharacterHom A hA 1
  have hshift := _root_.gaussSum_mulShift_eq χ ψ u'
  have hψu := ramifiedAdditiveCharacterHom_eq_mulShift (n := n) hpodd hu
  rw [← hψu] at hshift
  have hfactor : A.order (χ⁻¹ (u' : K)) = 0 :=
    negativeMulChar_inv_apply_unit_order_zero A hA ha0 u'
  have hfactor0 : χ⁻¹ (u' : K) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr u'.isUnit
  have hg1 : stickGauss A hA 1 a ≠ 0 :=
    stickGauss_ne_zero A hA hcard one_ne_zero ha0 hatop
  change _root_.gaussSum χ ψ ≠ 0 at hg1
  change A.order (_root_.gaussSum χ
      (PlanarDegreeBound.Characters.additiveCharacterHom A hA u)) =
    A.order (_root_.gaussSum χ ψ)
  rw [hshift, hA.order_mul hfactor0 hg1, hfactor, zero_add]

lemma ramifiedStickGauss_order_eq_digitWeight_mul
    (hpodd : Odd p) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {a : ℕ} (ha0 : a ≠ 0)
    (hatop : a < Planar.exponentModulus p n) :
    (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).order
        (stickGauss
          (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
          (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1 a) =
      (Planar.digitWeight p a : ℤ) *
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).order
          (stickGauss
            (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
            (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1 1) := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      by_cases ha1 : a = 1
      · subst a
        rw [digitWeight_one hp]
        simp
      by_cases hamod : a % p = 0
      · let b := a / p
        have hdecomp : p * b = a := by
          have h := Nat.mod_add_div a p
          rw [hamod, zero_add] at h
          exact h
        have hb0 : b ≠ 0 := by
          intro hb
          rw [hb, mul_zero] at hdecomp
          exact ha0 hdecomp.symm
        have hblt : b < a := by
          exact Nat.div_lt_self (Nat.pos_of_ne_zero ha0) hp
        have hbtop : b < Planar.exponentModulus p n :=
          lt_trans hblt hatop
        have hrec := ih b hblt hb0 hbtop
        have hga := ramifiedStickGauss_mul_prime
          (p := p) (n := n) (K := K) hpodd (b := b) hb0
        rw [hdecomp] at hga
        change A.order (stickGauss A hA 1 a) = _
        rw [hga, hrec, digitWeight_eq_div_of_mod_eq_zero hp ha0 hamod]
      · have ha1' : 1 < a := by omega
        have hpred0 : a - 1 ≠ 0 := by omega
        have hpredlt : a - 1 < a := by omega
        have hpredtop : a - 1 < Planar.exponentModulus p n :=
          lt_trans hpredlt hatop
        have hrec := ih (a - 1) hpredlt hpred0 hpredtop
        have hstep := stickGauss_order_step A hA hcard one_ne_zero
          ha1' hatop hamod
        change A.order (stickGauss A hA 1 a) = _
        rw [hstep, hrec, digitWeight_pred_of_mod_ne_zero hp ha1' hamod]
        push_cast
        ring

lemma negativeMulChar_one_inv
    (hpodd : Odd p) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (htop : 1 < Planar.exponentModulus p n) :
    (negativeMulChar
      (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
      (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1)⁻¹ =
        negativeMulChar
          (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
          (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd)
          (Planar.exponentModulus p n - 1) := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  change (negativeMulChar A hA 1)⁻¹ =
    negativeMulChar A hA (Planar.exponentModulus p n - 1)
  have hcomp := negativeMulChar_eq_complement A hA hcard
    (a := Planar.exponentModulus p n - 1) (Nat.sub_le _ _)
  have hsub : Planar.exponentModulus p n -
      (Planar.exponentModulus p n - 1) = 1 := by omega
  rw [hsub] at hcomp
  rw [hcomp]
  simp [negativeMulChar]

lemma ramifiedStickGauss_order_one
    (hn : 0 < n) (hpodd : Odd p)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K) :
    (ramifiedSetupData (p := p) (K := K) (n := n) hpodd).order
        (stickGauss
          (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
          (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) 1 1) = 1 := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  let χ := negativeMulChar A hA 1
  let ψ := PlanarDegreeBound.Characters.additiveCharacterHom A hA 1
  let N := Planar.exponentModulus p n
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpodd3 : 3 ≤ p := by
    rcases hpodd with ⟨k, hk⟩
    omega
  have htop : 1 < N := by
    dsimp [N, Planar.exponentModulus]
    have hpow : 3 ≤ p ^ n := by
      calc
        3 ≤ p := hpodd3
        _ ≤ p ^ n := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          rw [pow_succ]
          exact Nat.le_mul_of_pos_left p (pow_pos (by omega) m)
    omega
  have hχ : χ ≠ 1 :=
    negativeMulChar_ne_one A hA hcard one_ne_zero htop
  have hψ : AddChar.IsPrimitive ψ :=
    AddChar.IsPrimitive.of_ne_one
      (PlanarDegreeBound.Characters.additiveCharacterHom_ne_one A hA one_ne_zero)
  have hprod := _root_.gaussSum_mul_gaussSum_eq_card hχ hψ
  have hχinv := negativeMulChar_one_inv (p := p) (n := n) (K := K)
    hpodd hcard htop
  have hψinv := additiveCharacterHom_inv A hA 1
  rw [hχinv, hψinv] at hprod
  have hg1 : stickGauss A hA 1 1 ≠ 0 :=
    stickGauss_ne_zero A hA hcard one_ne_zero one_ne_zero htop
  have hNm1pos : N - 1 ≠ 0 := by omega
  have hNm1lt : N - 1 < N := by omega
  have hgcomp : stickGauss A hA (-1) (N - 1) ≠ 0 :=
    stickGauss_ne_zero A hA hcard (neg_ne_zero.mpr one_ne_zero)
      hNm1pos hNm1lt
  have horderProd := congrArg A.order hprod
  change stickGauss A hA 1 1 * stickGauss A hA (-1) (N - 1) =
    (Fintype.card K : RamifiedField (p := p) (K := K)) at hprod
  change A.order
      (stickGauss A hA 1 1 * stickGauss A hA (-1) (N - 1)) =
    A.order (Fintype.card K : RamifiedField (p := p) (K := K)) at horderProd
  rw [hA.order_mul hg1 hgcomp, order_cardCast A hA hcard] at horderProd
  have hindex := ramifiedStickGauss_order_eq_one_index
    (p := p) (n := n) (K := K) hpodd hcard
    (u := (-1 : K)) (neg_ne_zero.mpr one_ne_zero) hNm1pos hNm1lt
  have hdigits := ramifiedStickGauss_order_eq_digitWeight_mul
    (p := p) (n := n) (K := K) hpodd hcard hNm1pos hNm1lt
  have hinv : PlanarDegreeBound.inverseExponent p n 1 = N - 1 := by
    unfold PlanarDegreeBound.inverseExponent
    rw [ite_eq_right one_ne_zero, ite_eq_right htop.ne]
  have hweight := PlanarDegreeBound.digitWeight_inverseExponent
    (p := p) (n := n) (j := 1) hn (by
      change 1 ≤ N
      omega) one_ne_zero htop.ne
  rw [hinv, digitWeight_one hp] at hweight
  change A.order (stickGauss A hA 1 1) +
      A.order (stickGauss A hA (-1) (N - 1)) =
    ((n * (p - 1) : ℕ) : ℤ) at horderProd
  rw [hindex, hdigits, hweight] at horderProd
  change A.order (stickGauss A hA 1 1) +
      ((n * (p - 1) - 1 : ℕ) : ℤ) * A.order (stickGauss A hA 1 1) =
    ((n * (p - 1) : ℕ) : ℤ) at horderProd
  have htotalNat : 0 < n * (p - 1) := Nat.mul_pos hn (by omega)
  have hcast : ((n * (p - 1) - 1 : ℕ) : ℤ) =
      ((n * (p - 1) : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at horderProd
  have htotal : 0 < ((n * (p - 1) : ℕ) : ℤ) := by
    exact_mod_cast htotalNat
  nlinarith

lemma ramifiedStickGauss_hasOrder
    (hn : 0 < n) (hpodd : Odd p)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {u : K} (hu : u ≠ 0) {a : ℕ} (ha0 : a ≠ 0)
    (hatop : a < Planar.exponentModulus p n) :
    HasOrder
      (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
      (stickGauss
        (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
        (ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd) u a)
      (Planar.digitWeight p a) := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  refine ⟨stickGauss_ne_zero A hA hcard hu ha0 hatop, ?_⟩
  have hindex := ramifiedStickGauss_order_eq_one_index
    (p := p) (n := n) (K := K) hpodd hcard hu ha0 hatop
  have hdigits := ramifiedStickGauss_order_eq_digitWeight_mul
    (p := p) (n := n) (K := K) hpodd hcard ha0 hatop
  have hone := ramifiedStickGauss_order_one
    (p := p) (n := n) (K := K) hn hpodd hcard
  change A.order (stickGauss A hA u a) =
    (Planar.digitWeight p a : ℤ)
  rw [hindex, hdigits, hone, mul_one]

lemma ramifiedSetup_stickelberger
    (hn : 0 < n) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (hpodd : Odd p) :
    ExactStickelberger
      (ramifiedSetupData (p := p) (K := K) (n := n) hpodd) := by
  let A := ramifiedSetupData (p := p) (K := K) (n := n) hpodd
  let hA := ramifiedSetupLaws (p := p) (K := K) (n := n) hpodd
  have htop : 0 < Planar.exponentModulus p n := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hp)
  intro u j hu hj
  by_cases hjtop : j = Planar.exponentModulus p n
  · rw [ite_eq_left hjtop]
    subst j
    rw [inverseCharacterGaussSum_top_eq_one A hA hcard htop hu]
    exact ⟨one_ne_zero, order_one A hA⟩
  · rw [ite_eq_right hjtop]
    by_cases hj0 : j = 0
    · subst j
      rw [inverseCharacterGaussSum_zero_eq_one A hA hu]
      exact ⟨one_ne_zero, by
        rw [order_one A hA]
        simp [Planar.digitWeight]⟩
    · have hjlt : j < Planar.exponentModulus p n :=
        lt_of_le_of_ne hj hjtop
      have hg := ramifiedStickGauss_hasOrder
        (p := p) (n := n) (K := K) hn hpodd hcard hu hj0 hjlt
      rw [inverseCharacterGaussSum_eq_neg_stickGauss A hA hcard u hj hj0 hjtop]
      exact ⟨neg_ne_zero.mpr hg.1, (order_neg A hA hg.1).trans hg.2⟩

end ConcreteFrobenius

theorem concretePackage_stickelberger
    {p n : ℕ} {K : Type u}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p]
    (hn : 0 < n) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (hpodd : Odd p) :
    PackageSatisfiesStickelberger (concretePackage hn hcard hpodd) := by
  change ExactStickelberger
    (ramifiedSetupData (p := p) (K := K) (n := n) hpodd)
  exact ramifiedSetup_stickelberger hn hcard hpodd

end PlanarDegreeBound.Arithmetic
