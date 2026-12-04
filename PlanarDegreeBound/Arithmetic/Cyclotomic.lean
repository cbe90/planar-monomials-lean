module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Complete
public import PlanarDegreeBound.Arithmetic.WittLift

@[expose] public section

/-!
# Concrete Witt--cyclotomic arithmetic package

This module constructs the coefficient field required by `SetupData` from the
fraction field of the Eisenstein extension
`WittVector p K[X] / (cyclotomic p).comp (X + 1)`.  The adjoining root is
`ζₚ - 1`.  We prove the DVR, residue, Teichmüller, valuation-normalization,
trace-character, and cyclotomic-conjugation laws and package them as
`concretePackage`.

The exact valuation of Gauss sums is proved separately in
`Arithmetic.Stickelberger`.
-/

open scoped Polynomial

namespace PlanarDegreeBound.Arithmetic

noncomputable section

universe u

open Ideal Polynomial

variable {p : ℕ} {K : Type u} [Fact p.Prime]
  [Field K] [Fintype K] [CharP K p] [PerfectRing K p]

local notation "W" => WittRing p K

/-- The minimal polynomial of `ζₚ - 1` over the unramified Witt-vector field. -/
def ramificationPolynomial : W[X] :=
  (cyclotomic p W).comp (X + 1)

omit [Fintype K] [CharP K p] [PerfectRing K p] in
lemma ramificationPolynomial_monic :
    (ramificationPolynomial (p := p) (K := K)).Monic := by
  rw [ramificationPolynomial, show (X + 1 : W[X]) = X + C 1 by simp]
  exact (cyclotomic.monic p W).comp (monic_X_add_C 1) (by
    rw [natDegree_X_add_C]
    exact (one_ne_zero : (1 : ℕ) ≠ 0))

omit [Fintype K] [PerfectRing K p] in
lemma ramificationPolynomial_natDegree :
    (ramificationPolynomial (p := p) (K := K)).natDegree = p - 1 := by
  rw [ramificationPolynomial, natDegree_comp, natDegree_cyclotomic,
    show (X + 1 : W[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one,
    Nat.totient_prime Fact.out]

omit [Fintype K] [CharP K p] [PerfectRing K p] in
lemma ramificationPolynomial_coeff_zero :
    (ramificationPolynomial (p := p) (K := K)).coeff 0 = (p : W) := by
  rw [coeff_zero_eq_eval_zero, ramificationPolynomial, eval_comp, eval_add,
    eval_X, eval_one, zero_add, eval_one_cyclotomic_prime]

omit [Fintype K] [CharP K p] [PerfectRing K p] in
lemma ramificationPolynomial_isWeaklyEisenstein :
    (ramificationPolynomial (p := p) (K := K)).IsWeaklyEisensteinAt
      (Ideal.span {(p : W)}) := by
  have h := (cyclotomic_comp_X_add_one_isEisensteinAt p).isWeaklyEisensteinAt.map
    (Int.castRingHom W)
  have himage :
      Ideal.map (Int.castRingHom W) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : W)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  simpa [ramificationPolynomial, map_comp, himage] using h

omit [Fintype K] [PerfectRing K p] in
lemma ramificationPolynomial_isEisenstein :
    (ramificationPolynomial (p := p) (K := K)).IsEisensteinAt
      (Ideal.span {(p : W)}) := by
  refine
    { leading := ?_
      mem := ramificationPolynomial_isWeaklyEisenstein.mem
      notMem := ?_ }
  · rw [ramificationPolynomial_monic.leadingCoeff]
    apply (Ideal.ne_top_iff_one _).mp
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact (WittVector.irreducible p).not_isUnit
  · rw [ramificationPolynomial_coeff_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hp0 : (p : W) ≠ 0 := (WittVector.irreducible p).ne_zero
    have hpc : (1 : W) = p * c := by
      apply mul_left_cancel₀ hp0
      simpa [pow_two, mul_assoc] using hc
    exact (WittVector.irreducible p).not_isUnit
      (isUnit_of_dvd_one ⟨c, hpc⟩)

omit [Fintype K] in
lemma ramificationPolynomial_irreducible :
    Irreducible (ramificationPolynomial (p := p) (K := K)) := by
  have hp0 : (p : W) ≠ 0 := (WittVector.irreducible p).ne_zero
  have hprime : (Ideal.span {(p : W)}).IsPrime := by
    rw [Ideal.span_singleton_prime hp0]
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (WittVector.irreducible p))
  apply ramificationPolynomial_isEisenstein.irreducible hprime
    ramificationPolynomial_monic.isPrimitive
  rw [ramificationPolynomial_natDegree]
  have := (Fact.out : p.Prime).one_lt
  omega

omit [Fintype K] in
lemma ramificationPolynomial_prime :
    Prime (ramificationPolynomial (p := p) (K := K)) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    ramificationPolynomial_irreducible

/-- The integer ring obtained by adjoining `ζₚ - 1` to the Witt vectors. -/
abbrev RamifiedIntegers :=
  AdjoinRoot (ramificationPolynomial (p := p) (K := K))

/-- The distinguished uniformizer `ζₚ - 1`. -/
abbrev uniformizer : RamifiedIntegers (p := p) (K := K) :=
  AdjoinRoot.root (ramificationPolynomial (p := p) (K := K))

/-- The shifted cyclotomic root ring is a domain. -/
noncomputable instance ramifiedIntegersIsDomain :
    IsDomain (RamifiedIntegers (p := p) (K := K)) :=
  AdjoinRoot.isDomain_of_prime ramificationPolynomial_prime

/-- Reduction modulo `ζₚ - 1`, extending the zeroth Witt coefficient. -/
noncomputable def ramifiedResidueHom :
    RamifiedIntegers (p := p) (K := K) →+* K :=
  AdjoinRoot.lift WittVector.constantCoeff 0 (by
    rw [ramificationPolynomial, eval₂_comp]
    simp [eval_one_cyclotomic_prime])

omit [Fintype K] [PerfectRing K p] in
@[simp]
lemma ramifiedResidueHom_of (x : W) :
    ramifiedResidueHom (p := p) (K := K)
        (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)) x) =
      WittVector.constantCoeff x := by
  simp [ramifiedResidueHom]

omit [Fintype K] [PerfectRing K p] in
@[simp]
lemma ramifiedResidueHom_uniformizer :
    ramifiedResidueHom (p := p) (K := K)
        (uniformizer (p := p) (K := K)) = 0 := by
  simp [ramifiedResidueHom]

omit [Fintype K] [PerfectRing K p] in
lemma ramifiedResidueHom_surjective :
    Function.Surjective (ramifiedResidueHom (p := p) (K := K)) := by
  intro x
  refine ⟨AdjoinRoot.of (ramificationPolynomial (p := p) (K := K))
    ((WittVector.teichmuller p) x), ?_⟩
  simp

omit [Fintype K] [CharP K p] [PerfectRing K p] in
lemma uniformizer_dvd_p :
    uniformizer (p := p) (K := K) ∣
      (p : RamifiedIntegers (p := p) (K := K)) := by
  have hX : (X : W[X]) ∣
      ramificationPolynomial (p := p) (K := K) - C (p : W) := by
    rw [X_dvd_iff]
    simp [ramificationPolynomial_coeff_zero]
  obtain ⟨q, hq⟩ := hX
  refine ⟨-(AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K)) q), ?_⟩
  have hmap := congrArg
    (AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K))) hq
  simp only [map_sub, AdjoinRoot.mk_self, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, map_mul] at hmap
  rw [mul_neg, ← hmap]
  simp

omit [Fintype K] in
lemma ramifiedResidueHom_ker :
    RingHom.ker (ramifiedResidueHom (p := p) (K := K)) =
      Ideal.span {uniformizer (p := p) (K := K)} := by
  apply le_antisymm
  · intro x hx
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      rw [Ideal.mem_span_singleton]
      rw [RingHom.mem_ker] at hx
      have hcoeff : WittVector.constantCoeff (q.coeff 0) = 0 := by
        simpa [ramifiedResidueHom] using hx
      have hp : (p : W) ∣ q.coeff 0 := by
        rw [← Ideal.mem_span_singleton,
          WittVector.mem_span_p_iff_coeff_zero_eq_zero]
        exact hcoeff
      have htail : (X : W[X]) ∣ q - C (q.coeff 0) := by
        rw [X_dvd_iff]
        simp
      have htail' : uniformizer (p := p) (K := K) ∣
          AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K))
            (q - C (q.coeff 0)) := by
        obtain ⟨r, hr⟩ := htail
        refine ⟨AdjoinRoot.mk
          (ramificationPolynomial (p := p) (K := K)) r, ?_⟩
        rw [hr, map_mul, AdjoinRoot.mk_X]
      have hconst : uniformizer (p := p) (K := K) ∣
          AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K))
            (C (q.coeff 0)) := by
        obtain ⟨c, hc⟩ := hp
        rw [hc, AdjoinRoot.mk_C]
        rw [(AdjoinRoot.of
          (ramificationPolynomial (p := p) (K := K))).map_mul]
        exact dvd_mul_of_dvd_left uniformizer_dvd_p _
      rw [show q = (q - C (q.coeff 0)) + C (q.coeff 0) by ring,
        map_add]
      exact dvd_add htail' hconst
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change ramifiedResidueHom (p := p) (K := K)
      (uniformizer (p := p) (K := K)) = 0
    exact ramifiedResidueHom_uniformizer

omit [Fintype K] [PerfectRing K p] in
lemma p_dvd_ramificationPolynomial_sub_uniformizerPower :
    C (p : W) ∣
      ramificationPolynomial (p := p) (K := K) - X ^ (p - 1) := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  simp only [coeff_sub, coeff_X_pow]
  by_cases hi : i = p - 1
  · subst i
    rw [← ramificationPolynomial_natDegree (p := p) (K := K),
      (ramificationPolynomial_monic (p := p) (K := K)).coeff_natDegree]
    simp
  · have hmem :=
      (ramificationPolynomial_isEisenstein (p := p) (K := K)).coeff_mem (by
        rwa [ramificationPolynomial_natDegree (p := p) (K := K)])
    rw [Ideal.mem_span_singleton] at hmem
    simpa [hi] using hmem

omit [Fintype K] [PerfectRing K p] in
lemma uniformizer_power_mem_of_p_mem
    (I : Ideal (RamifiedIntegers (p := p) (K := K)))
    (hp : (p : RamifiedIntegers (p := p) (K := K)) ∈ I) :
    uniformizer (p := p) (K := K) ^ (p - 1) ∈ I := by
  obtain ⟨g, hg⟩ :=
    p_dvd_ramificationPolynomial_sub_uniformizerPower (p := p) (K := K)
  have hmap := congrArg
    (AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K))) hg
  simp only [map_sub, AdjoinRoot.mk_self, map_pow, AdjoinRoot.mk_X,
    map_mul, AdjoinRoot.mk_C] at hmap
  have hmap' : -(uniformizer (p := p) (K := K) ^ (p - 1)) =
      AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)) (p : W) *
        AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K)) g := by
    simpa only [zero_sub] using hmap
  have hpof :
      AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)) (p : W) ∈ I := by
    simpa only [map_natCast] using hp
  have hneg : -(uniformizer (p := p) (K := K) ^ (p - 1)) ∈ I := by
    rw [hmap']
    exact I.mul_mem_right _ hpof
  simpa using I.neg_mem hneg

omit [Fintype K] in
/-- The Eisenstein root ring is local, with maximal ideal generated by `ζₚ - 1`. -/
theorem ramifiedIntegersIsLocalRing :
    IsLocalRing (RamifiedIntegers (p := p) (K := K)) := by
  let : Module.Finite W (RamifiedIntegers (p := p) (K := K)) :=
    (ramificationPolynomial_monic (p := p) (K := K)).finite_adjoinRoot
  let : Algebra.IsIntegral W (RamifiedIntegers (p := p) (K := K)) :=
    Algebra.IsIntegral.of_finite W (RamifiedIntegers (p := p) (K := K))
  have hrootMax :
      (Ideal.span {uniformizer (p := p) (K := K)}).IsMaximal := by
    rw [← ramifiedResidueHom_ker]
    exact RingHom.ker_isMaximal_of_surjective _ ramifiedResidueHom_surjective
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨Ideal.span {uniformizer (p := p) (K := K)}, hrootMax, ?_⟩
  intro I hI
  let : I.IsMaximal := hI
  have hcomap :
      (I.comap (algebraMap W
        (RamifiedIntegers (p := p) (K := K)))).IsMaximal :=
    isMaximal_under_of_isIntegral_of_isMaximal (R := W) I
  have hmaxW : IsLocalRing.maximalIdeal W = Ideal.span {(p : W)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : W)).mp
      (WittVector.irreducible p)
  have hpW : (p : W) ∈ I.comap (algebraMap W
      (RamifiedIntegers (p := p) (K := K))) := by
    rw [IsLocalRing.eq_maximalIdeal hcomap, hmaxW]
    exact Submodule.mem_span_singleton_self (p : W)
  have hpA : (p : RamifiedIntegers (p := p) (K := K)) ∈ I := by
    simpa using hpW
  have hrootPow := uniformizer_power_mem_of_p_mem I hpA
  have hroot : uniformizer (p := p) (K := K) ∈ I :=
    hI.isPrime.mem_of_pow_mem (p - 1) hrootPow
  exact (hrootMax.eq_of_le hI.ne_top (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hroot)).symm

omit [Fintype K] in
lemma uniformizer_ne_zero (hpodd : Odd p) :
    uniformizer (p := p) (K := K) ≠ 0 := by
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt
    (ramificationPolynomial_monic (p := p) (K := K)) X_ne_zero
  rw [natDegree_X, ramificationPolynomial_natDegree (p := p) (K := K)]
  have hp2 : p ≠ 2 := by
    intro hp
    subst p
    exact (Nat.not_odd_iff_even.mpr (by decide)) hpodd
  have hpgt := (Fact.out : p.Prime).two_le
  omega

omit [Fintype K] in
/-- The ring of integers of the cyclotomic extension is a DVR. -/
theorem ramifiedIntegersIsDiscreteValuationRing (hpodd : Odd p) :
    IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K)) := by
  let : IsLocalRing (RamifiedIntegers (p := p) (K := K)) :=
    ramifiedIntegersIsLocalRing
  have hrootMax :
      (Ideal.span {uniformizer (p := p) (K := K)}).IsMaximal := by
    rw [← ramifiedResidueHom_ker]
    exact RingHom.ker_isMaximal_of_surjective _ ramifiedResidueHom_surjective
  have hmax :
      IsLocalRing.maximalIdeal (RamifiedIntegers (p := p) (K := K)) =
        Ideal.span {uniformizer (p := p) (K := K)} :=
    (IsLocalRing.eq_maximalIdeal hrootMax).symm
  have hnotField : ¬ IsField (RamifiedIntegers (p := p) (K := K)) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax]
    rw [Ideal.span_singleton_eq_bot]
    exact uniformizer_ne_zero hpodd
  apply ((IsDiscreteValuationRing.TFAE
    (RamifiedIntegers (p := p) (K := K)) hnotField).out 5 1).mp
  rw [hmax]
  infer_instance

/-- The characteristic-zero coefficient field: the fraction field of the
Eisenstein cyclotomic integer ring. -/
abbrev RamifiedField :=
  FractionRing (RamifiedIntegers (p := p) (K := K))

section Valuation

variable [IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K))]

local notation "A" => RamifiedIntegers (p := p) (K := K)
local notation "F" => RamifiedField (p := p) (K := K)

/-- The adic valuation attached to the unique maximal ideal. -/
noncomputable def ramifiedValuation :
    Valuation F (WithZero (Multiplicative ℤ)) :=
  (IsDiscreteValuationRing.maximalIdeal A).valuation F

local notation "v" => ramifiedValuation (p := p) (K := K)

/-- The integer-valued order normalized by `ord(ζₚ - 1) = 1`. -/
noncomputable def ramifiedOrder (x : F) : ℤ :=
  -WithZero.log (v x)

/-- The valuation ring predicate on the fraction field. -/
def ramifiedIntegral (x : F) : Prop :=
  v x ≤ 1

omit [Fintype K] in
lemma ramifiedOrder_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ramifiedOrder (p := p) (K := K) (x * y) =
      ramifiedOrder (p := p) (K := K) x +
        ramifiedOrder (p := p) (K := K) y := by
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [ramifiedOrder, ramifiedOrder, ramifiedOrder, map_mul,
    WithZero.log_mul hvx hvy]
  omega

omit [Fintype K] in
lemma ramifiedOrder_inv {x : F} (_hx : x ≠ 0) :
    ramifiedOrder (p := p) (K := K) x⁻¹ =
      -ramifiedOrder (p := p) (K := K) x := by
  simp [ramifiedOrder, map_inv₀]

omit [Fintype K] in
lemma ramifiedOrder_add {x y : F} {z : ℤ}
    (hx : x = 0 ∨ z ≤ ramifiedOrder (p := p) (K := K) x)
    (hy : y = 0 ∨ z ≤ ramifiedOrder (p := p) (K := K) y) :
    x + y = 0 ∨ z ≤ ramifiedOrder (p := p) (K := K) (x + y) := by
  by_cases hx0 : x = 0
  · subst x
    simpa only [zero_add] using hy
  by_cases hy0 : y = 0
  · subst y
    simpa only [add_zero] using hx
  have hx := hx.resolve_left hx0
  have hy := hy.resolve_left hy0
  by_cases hsum : x + y = 0
  · exact Or.inl hsum
  right
  by_cases hxy : v x ≤ v y
  · have hvadd : v (x + y) ≤ v y := by
      simpa [max_eq_right hxy] using Valuation.map_add v x y
    have hlog := (WithZero.log_le_log
      ((Valuation.ne_zero_iff v).mpr hsum)
      ((Valuation.ne_zero_iff v).mpr hy0)).mpr hvadd
    simp only [ramifiedOrder] at hx hy ⊢
    omega
  · have hyx : v y ≤ v x := le_of_not_ge hxy
    have hvadd : v (x + y) ≤ v x := by
      simpa [max_eq_left hyx] using Valuation.map_add v x y
    have hlog := (WithZero.log_le_log
      ((Valuation.ne_zero_iff v).mpr hsum)
      ((Valuation.ne_zero_iff v).mpr hx0)).mpr hvadd
    simp only [ramifiedOrder] at hx hy ⊢
    omega

omit [Fintype K] in
lemma ramifiedIntegral_iff (x : F) :
    ramifiedIntegral (p := p) (K := K) x ↔
      x = 0 ∨ 0 ≤ ramifiedOrder (p := p) (K := K) x := by
  by_cases hx : x = 0
  · subst x
    simp [ramifiedIntegral]
  rw [or_iff_right hx, ramifiedIntegral, ramifiedOrder, neg_nonneg]
  change v x ≤ WithZero.exp (0 : ℤ) ↔ WithZero.log (v x) ≤ 0
  exact (WithZero.log_le_iff_le_exp
    ((Valuation.ne_zero_iff v).mpr hx)).symm

omit [Fintype K] in
lemma ramifiedIntegral_zero :
    ramifiedIntegral (p := p) (K := K) (0 : F) := by
  simp [ramifiedIntegral]

omit [Fintype K] in
lemma ramifiedIntegral_one :
    ramifiedIntegral (p := p) (K := K) (1 : F) := by
  simp [ramifiedIntegral]

omit [Fintype K] in
lemma ramifiedIntegral_add {x y : F}
    (hx : ramifiedIntegral (p := p) (K := K) x)
    (hy : ramifiedIntegral (p := p) (K := K) y) :
    ramifiedIntegral (p := p) (K := K) (x + y) := by
  rw [ramifiedIntegral_iff] at hx hy ⊢
  exact ramifiedOrder_add hx hy

omit [Fintype K] in
lemma ramifiedIntegral_mul {x y : F}
    (hx : ramifiedIntegral (p := p) (K := K) x)
    (hy : ramifiedIntegral (p := p) (K := K) y) :
    ramifiedIntegral (p := p) (K := K) (x * y) := by
  rw [ramifiedIntegral_iff] at hx hy ⊢
  by_cases hx0 : x = 0
  · subst x
    simp
  by_cases hy0 : y = 0
  · subst y
    simp
  right
  rw [ramifiedOrder_mul hx0 hy0]
  have hx := hx.resolve_left hx0
  have hy := hy.resolve_left hy0
  omega

/-- The unique integer of the DVR representing an integral fraction-field element. -/
noncomputable def ramifiedIntegralLift (x : F)
    (hx : ramifiedIntegral (p := p) (K := K) x) : A :=
  Classical.choose (IsDiscreteValuationRing.exists_lift_of_le_one (x := x)
    (show (IsDiscreteValuationRing.maximalIdeal (RamifiedIntegers (p := p) (K := K))).valuation
        (RamifiedField (p := p) (K := K)) x ≤ 1 from hx))

omit [Fintype K] in
@[simp]
lemma algebraMap_ramifiedIntegralLift (x : F)
    (hx : ramifiedIntegral (p := p) (K := K) x) :
    algebraMap A F (ramifiedIntegralLift (p := p) (K := K) x hx) = x :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_lift_of_le_one (x := x)
    (show (IsDiscreteValuationRing.maximalIdeal (RamifiedIntegers (p := p) (K := K))).valuation
        (RamifiedField (p := p) (K := K)) x ≤ 1 from hx))

omit [Fintype K] in
lemma ramifiedIntegralLift_eq {x : F}
    (hx : ramifiedIntegral (p := p) (K := K) x) {a : A}
    (ha : algebraMap A F a = x) :
    ramifiedIntegralLift (p := p) (K := K) x hx = a := by
  apply IsFractionRing.injective A F
  rw [algebraMap_ramifiedIntegralLift, ha]

/-- Total reduction, with the stipulated junk value `0` outside the valuation ring. -/
noncomputable def ramifiedResidue (x : F) : K :=
  by
    classical
    exact if hx : ramifiedIntegral (p := p) (K := K) x then
      ramifiedResidueHom (p := p) (K := K)
        (ramifiedIntegralLift (p := p) (K := K) x hx)
    else 0

omit [Fintype K] in
lemma ramifiedResidue_of_integral {x : F}
    (hx : ramifiedIntegral (p := p) (K := K) x) :
    ramifiedResidue (p := p) (K := K) x =
      ramifiedResidueHom (p := p) (K := K)
        (ramifiedIntegralLift (p := p) (K := K) x hx) := by
  simp only [ramifiedResidue, dite_eq_left hx]

omit [Fintype K] in
@[simp]
lemma ramifiedResidue_zero :
    ramifiedResidue (p := p) (K := K) (0 : F) = 0 := by
  rw [ramifiedResidue_of_integral ramifiedIntegral_zero,
    ramifiedIntegralLift_eq ramifiedIntegral_zero (map_zero (algebraMap A F))]
  exact map_zero _

omit [Fintype K] in
@[simp]
lemma ramifiedResidue_one :
    ramifiedResidue (p := p) (K := K) (1 : F) = 1 := by
  rw [ramifiedResidue_of_integral ramifiedIntegral_one,
    ramifiedIntegralLift_eq ramifiedIntegral_one (map_one (algebraMap A F))]
  exact map_one _

omit [Fintype K] in
lemma ramifiedResidue_add {x y : F}
    (hx : ramifiedIntegral (p := p) (K := K) x)
    (hy : ramifiedIntegral (p := p) (K := K) y) :
    ramifiedResidue (p := p) (K := K) (x + y) =
      ramifiedResidue (p := p) (K := K) x +
        ramifiedResidue (p := p) (K := K) y := by
  have hxy := ramifiedIntegral_add hx hy
  have hlift :
      ramifiedIntegralLift (p := p) (K := K) (x + y) hxy =
        ramifiedIntegralLift (p := p) (K := K) x hx +
          ramifiedIntegralLift (p := p) (K := K) y hy := by
    apply ramifiedIntegralLift_eq hxy
    rw [map_add, algebraMap_ramifiedIntegralLift,
      algebraMap_ramifiedIntegralLift]
  rw [ramifiedResidue_of_integral hxy,
    ramifiedResidue_of_integral hx, ramifiedResidue_of_integral hy,
    hlift]
  exact map_add _ _ _

omit [Fintype K] in
lemma ramifiedResidue_mul {x y : F}
    (hx : ramifiedIntegral (p := p) (K := K) x)
    (hy : ramifiedIntegral (p := p) (K := K) y) :
    ramifiedResidue (p := p) (K := K) (x * y) =
      ramifiedResidue (p := p) (K := K) x *
        ramifiedResidue (p := p) (K := K) y := by
  have hxy := ramifiedIntegral_mul hx hy
  have hlift :
      ramifiedIntegralLift (p := p) (K := K) (x * y) hxy =
        ramifiedIntegralLift (p := p) (K := K) x hx *
          ramifiedIntegralLift (p := p) (K := K) y hy := by
    apply ramifiedIntegralLift_eq hxy
    rw [map_mul, algebraMap_ramifiedIntegralLift,
      algebraMap_ramifiedIntegralLift]
  rw [ramifiedResidue_of_integral hxy,
    ramifiedResidue_of_integral hx, ramifiedResidue_of_integral hy,
    hlift]
  exact map_mul _ _ _

omit [Fintype K] in
lemma ramifiedResidue_eq_zero_of_positive {x : F}
    (hx : x = 0 ∨ 1 ≤ ramifiedOrder (p := p) (K := K) x) :
    ramifiedResidue (p := p) (K := K) x = 0 := by
  rcases hx with rfl | hx
  · exact ramifiedResidue_zero
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    simp [ramifiedOrder] at hx
  have hxint : ramifiedIntegral (p := p) (K := K) x := by
    rw [ramifiedIntegral_iff]
    exact Or.inr (by omega)
  let a := ramifiedIntegralLift (p := p) (K := K) x hxint
  have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx0
  have hvlt : v x < (1 : WithZero (Multiplicative ℤ)) := by
    change v x < WithZero.exp (0 : ℤ)
    apply (WithZero.log_lt_iff_lt_exp hvx0).mp
    simp only [ramifiedOrder] at hx
    omega
  have haMax : a ∈ IsLocalRing.maximalIdeal A := by
    apply ((IsDiscreteValuationRing.maximalIdeal A).valuation_lt_one_iff_mem
      (K := F) a).mp
    simpa [a, ramifiedValuation] using hvlt
  have hrootMax :
      (Ideal.span {uniformizer (p := p) (K := K)}).IsMaximal := by
    rw [← ramifiedResidueHom_ker]
    exact RingHom.ker_isMaximal_of_surjective _ ramifiedResidueHom_surjective
  have hmax : IsLocalRing.maximalIdeal A =
      RingHom.ker (ramifiedResidueHom (p := p) (K := K)) := by
    rw [ramifiedResidueHom_ker]
    exact (IsLocalRing.eq_maximalIdeal hrootMax).symm
  have haKer : a ∈ RingHom.ker
      (ramifiedResidueHom (p := p) (K := K)) := hmax ▸ haMax
  rw [ramifiedResidue_of_integral hxint]
  exact haKer

/-- Teichmüller lift into the cyclotomic coefficient field. -/
noncomputable def ramifiedTeichmuller (x : K) : F :=
  algebraMap A F
    (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K))
      ((WittVector.teichmuller p) x))

omit [Fintype K] [CharP K p] [PerfectRing K p]
    [IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K))] in
@[simp]
lemma ramifiedTeichmuller_zero :
    ramifiedTeichmuller (p := p) (K := K) 0 = 0 := by
  simp [ramifiedTeichmuller]

omit [Fintype K] [CharP K p] [PerfectRing K p]
    [IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K))] in
@[simp]
lemma ramifiedTeichmuller_one :
    ramifiedTeichmuller (p := p) (K := K) 1 = 1 := by
  simp [ramifiedTeichmuller]

omit [Fintype K] [CharP K p] [PerfectRing K p]
    [IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K))] in
lemma ramifiedTeichmuller_mul (x y : K) :
    ramifiedTeichmuller (p := p) (K := K) (x * y) =
      ramifiedTeichmuller (p := p) (K := K) x *
        ramifiedTeichmuller (p := p) (K := K) y := by
  simp [ramifiedTeichmuller]

omit [Fintype K] in
lemma ramifiedTeichmuller_integral (x : K) :
    ramifiedIntegral (p := p) (K := K)
      (ramifiedTeichmuller (p := p) (K := K) x) := by
  apply (IsDiscreteValuationRing.maximalIdeal A).valuation_le_one

omit [Fintype K] in
lemma ramifiedResidue_teichmuller (x : K) :
    ramifiedResidue (p := p) (K := K)
      (ramifiedTeichmuller (p := p) (K := K) x) = x := by
  let a : A := AdjoinRoot.of
    (ramificationPolynomial (p := p) (K := K))
    ((WittVector.teichmuller p) x)
  have ha : ramifiedTeichmuller (p := p) (K := K) x = algebraMap A F a := rfl
  rw [ramifiedResidue_of_integral (ramifiedTeichmuller_integral x),
    ramifiedIntegralLift_eq (ramifiedTeichmuller_integral x) ha.symm]
  simp [a]

omit [Fintype K] in
lemma ramifiedOrder_p (hpodd : Odd p) :
    (p : F) ≠ 0 ∧
      ramifiedOrder (p := p) (K := K) (p : F) = (p - 1 : ℕ) := by
  have hrootMax :
      (Ideal.span {uniformizer (p := p) (K := K)}).IsMaximal := by
    rw [← ramifiedResidueHom_ker]
    exact RingHom.ker_isMaximal_of_surjective _ ramifiedResidueHom_surjective
  have hmax : IsLocalRing.maximalIdeal A =
      Ideal.span {uniformizer (p := p) (K := K)} :=
    (IsLocalRing.eq_maximalIdeal hrootMax).symm
  have hvpi : v (algebraMap A F (uniformizer (p := p) (K := K))) =
      WithZero.exp (-1 : ℤ) := by
    rw [ramifiedValuation,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton
      (uniformizer_ne_zero hpodd) hmax
  obtain ⟨g, hg⟩ :=
    p_dvd_ramificationPolynomial_sub_uniformizerPower (p := p) (K := K)
  have hg0 : g.coeff 0 = 1 := by
    have hc := congrArg (fun f : W[X] ↦ f.coeff 0) hg
    have hd0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
    simp only [coeff_sub, ramificationPolynomial_coeff_zero, coeff_X_pow,
      ite_eq_right hd0.symm, sub_zero, coeff_C_mul] at hc
    apply mul_left_cancel₀ (WittVector.irreducible p).ne_zero
    simpa using hc.symm
  let ug : A := AdjoinRoot.mk
    (ramificationPolynomial (p := p) (K := K)) g
  have hugResidue : ramifiedResidueHom (p := p) (K := K) ug = 1 := by
    simp [ug, ramifiedResidueHom, hg0]
  have hugNotMax : ug ∉ IsLocalRing.maximalIdeal A := by
    intro hug
    have hugKer : ug ∈ RingHom.ker
        (ramifiedResidueHom (p := p) (K := K)) := by
      rw [ramifiedResidueHom_ker, ← hmax]
      exact hug
    exact one_ne_zero (hugResidue.symm.trans hugKer)
  have hvug : v (algebraMap A F ug) = 1 := by
    simpa [ramifiedValuation] using
      ((IsDiscreteValuationRing.maximalIdeal A).valuation_eq_one_iff_notMem
        (K := F) (r := ug)).mpr hugNotMax
  have hmap := congrArg
    (AdjoinRoot.mk (ramificationPolynomial (p := p) (K := K))) hg
  simp only [map_sub, AdjoinRoot.mk_self, map_pow, AdjoinRoot.mk_X,
    map_mul, AdjoinRoot.mk_C] at hmap
  have hfield :
      -(algebraMap A F (uniformizer (p := p) (K := K)) ^ (p - 1)) =
        (p : F) * algebraMap A F ug := by
    have := congrArg (algebraMap A F) hmap
    simpa [ug, map_sub, map_mul, map_pow, map_neg, map_natCast] using this
  have hug0 : algebraMap A F ug ≠ 0 := by
    intro h
    have := congrArg v h
    simp [hvug] at this
  have hpEq : (p : F) =
      -(algebraMap A F (uniformizer (p := p) (K := K)) ^ (p - 1)) /
        algebraMap A F ug := by
    apply (eq_div_iff hug0).mpr
    exact hfield.symm
  have hvp : v (p : F) = WithZero.exp (-1 : ℤ) ^ (p - 1) := by
    rw [hpEq, Valuation.map_div, Valuation.map_neg, Valuation.map_pow,
      hvpi, hvug, div_one]
  have hvp0 : v (p : F) ≠ 0 := by
    rw [hvp]
    simp
  refine ⟨(Valuation.ne_zero_iff v).mp hvp0, ?_⟩
  rw [ramifiedOrder, hvp, WithZero.log_pow, WithZero.log_exp]
  simp

/-- The adjoined primitive root `ζₚ = 1 + (ζₚ - 1)` in the integer ring. -/
abbrev ramifiedZetaInteger : A :=
  1 + uniformizer (p := p) (K := K)

/-- The primitive root in the coefficient field. -/
abbrev ramifiedZeta : F :=
  algebraMap A F (ramifiedZetaInteger (p := p) (K := K))

omit [Fintype K] [CharP K p] [PerfectRing K p]
    [IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K))] in
lemma ramifiedZeta_isRoot :
    (cyclotomic p F).IsRoot (ramifiedZeta (p := p) (K := K)) := by
  have hroot :
      (ramificationPolynomial (p := p) (K := K)).eval₂
          (AdjoinRoot.of
            (ramificationPolynomial (p := p) (K := K)) : W →+* A)
          (uniformizer (p := p) (K := K)) = 0 :=
    AdjoinRoot.eval₂_root (ramificationPolynomial (p := p) (K := K))
  have hpoly : ramificationPolynomial (p := p) (K := K) =
      (cyclotomic p W).comp (X + 1) := rfl
  have h :
      ((cyclotomic p W).comp (X + 1)).eval₂
          (AdjoinRoot.of
            (ramificationPolynomial (p := p) (K := K)) : W →+* A)
          (uniformizer (p := p) (K := K)) = 0 :=
    (congrArg (fun q : W[X] => q.eval₂
      (AdjoinRoot.of
        (ramificationPolynomial (p := p) (K := K)) : W →+* A)
      (uniformizer (p := p) (K := K))) hpoly).symm.trans hroot
  rw [eval₂_comp] at h
  have hcyclotomic :
      cyclotomic p A =
        (cyclotomic p W).map
          (AdjoinRoot.of
            (ramificationPolynomial (p := p) (K := K)) : W →+* A) := by
    exact (map_cyclotomic p
      (AdjoinRoot.of
        (ramificationPolynomial (p := p) (K := K)) : W →+* A)).symm
  have hA : (cyclotomic p A).IsRoot
      (ramifiedZetaInteger (p := p) (K := K)) := by
    rw [show ramifiedZetaInteger (p := p) (K := K) =
      uniformizer (p := p) (K := K) + 1 by
        simp [ramifiedZetaInteger, add_comm]]
    rw [IsRoot, hcyclotomic, eval_map]
    simpa [RamifiedIntegers, uniformizer, eval₂_add] using h
  have hF := hA.map (f := algebraMap A F)
  simpa [map_cyclotomic, ramifiedZetaInteger, ramifiedZeta] using hF

omit [Fintype K] in
lemma ramifiedZeta_isPrimitiveRoot (hpodd : Odd p) :
    IsPrimitiveRoot (ramifiedZeta (p := p) (K := K)) p := by
  let : NeZero (p : F) := ⟨(ramifiedOrder_p hpodd).1⟩
  exact (isRoot_cyclotomic_iff (R := F)).mp ramifiedZeta_isRoot

/-- The standard primitive additive character of the prime field, evaluated
at the selected cyclotomic root. -/
noncomputable def ramifiedPrimeAddChar (hpodd : Odd p) :
    AddChar (ZMod p) F := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact AddChar.zmodChar p (ramifiedZeta_isPrimitiveRoot hpodd).pow_eq_one

/-- The trace-indexed additive character used in the Fourier sums. -/
noncomputable def ramifiedAdditiveCharacter (hpodd : Odd p) (u x : K) : F := by
  letI : Algebra (ZMod p) K := ZMod.algebra _ _
  exact ramifiedPrimeAddChar (p := p) (K := K) hpodd
    (Algebra.trace (ZMod p) K (u * x))

omit [Fintype K] in
lemma ramifiedAdditive_zero_index (hpodd : Odd p) (x : K) :
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd 0 x = 1 := by
  simp [ramifiedAdditiveCharacter]

omit [Fintype K] in
lemma ramifiedAdditive_zero_argument (hpodd : Odd p) (u : K) :
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd u 0 = 1 := by
  simp [ramifiedAdditiveCharacter]

omit [Fintype K] in
lemma ramifiedAdditive_add_index (hpodd : Odd p) (u w x : K) :
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd (u + w) x =
      ramifiedAdditiveCharacter (p := p) (K := K) hpodd u x *
        ramifiedAdditiveCharacter (p := p) (K := K) hpodd w x := by
  simp only [ramifiedAdditiveCharacter, add_mul, map_add, AddChar.map_add_eq_mul]

omit [Fintype K] in
lemma ramifiedAdditive_add_argument (hpodd : Odd p) (u x y : K) :
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd u (x + y) =
      ramifiedAdditiveCharacter (p := p) (K := K) hpodd u x *
        ramifiedAdditiveCharacter (p := p) (K := K) hpodd u y := by
  simp only [ramifiedAdditiveCharacter, mul_add, map_add, AddChar.map_add_eq_mul]

omit [Fintype K] in
lemma ramifiedAdditive_nonzero (hpodd : Odd p) (u x : K) :
    ramifiedAdditiveCharacter (p := p) (K := K) hpodd u x ≠ 0 := by
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  exact (ramifiedPrimeAddChar (p := p) (K := K) hpodd).val_isUnit _ |>.ne_zero

lemma ramifiedAdditive_nontrivial (hpodd : Odd p) {u : K} (hu : u ≠ 0) :
    ∃ x : K,
      ramifiedAdditiveCharacter (p := p) (K := K) hpodd u x ≠ 1 := by
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have htrace : ∃ x : K, Algebra.trace (ZMod p) K (u * x) ≠ 0 := by
    have htr := (traceForm_nondegenerate (ZMod p) K).1 u
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hf
    exact hu (htr hf)
  obtain ⟨x, hx⟩ := htrace
  refine ⟨x, ?_⟩
  intro hchar
  have hprim := AddChar.zmodChar_primitive_of_primitive_root p
    (ramifiedZeta_isPrimitiveRoot (p := p) (K := K) hpodd)
  have hzero := (hprim.zmod_char_eq_one_iff p
    (Algebra.trace (ZMod p) K (u * x))).mp hchar
  exact hx hzero

/-! ### Cyclotomic conjugation -/

omit [Fintype K] in
/-- The primitive root already belongs to the Eisenstein integer ring. -/
lemma ramifiedZetaInteger_isPrimitiveRoot (hpodd : Odd p) :
    IsPrimitiveRoot (ramifiedZetaInteger (p := p) (K := K)) p := by
  exact (ramifiedZeta_isPrimitiveRoot (p := p) (K := K) hpodd).of_map_of_injective
    (IsFractionRing.injective A F)

/-- The unit of the integer ring represented by the primitive root. -/
noncomputable def ramifiedZetaUnit (hpodd : Odd p) : Aˣ :=
  (ramifiedZetaInteger_isPrimitiveRoot (p := p) (K := K) hpodd).isUnit
      (Fact.out : p.Prime).ne_zero |>.unit

omit [Fintype K] in
@[simp]
lemma ramifiedZetaUnit_val (hpodd : Odd p) :
    (ramifiedZetaUnit (p := p) (K := K) hpodd : A) =
      ramifiedZetaInteger (p := p) (K := K) := by
  exact IsUnit.unit_spec _

/-- The conjugate uniformizer `ζₚ⁻¹ - 1`, kept inside the integer ring. -/
noncomputable def conjugateUniformizer (hpodd : Odd p) : A :=
  (((ramifiedZetaUnit (p := p) (K := K) hpodd)⁻¹ : Aˣ) : A) - 1

omit [Fintype K] in
lemma conjugateUniformizer_isRoot (hpodd : Odd p) :
    (ramificationPolynomial (p := p) (K := K)).eval₂
        (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)))
        (conjugateUniformizer (p := p) (K := K) hpodd) = 0 := by
  let ζu := ramifiedZetaUnit (p := p) (K := K) hpodd
  have hζu : IsPrimitiveRoot ζu p := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa [ζu] using ramifiedZetaInteger_isPrimitiveRoot (p := p) (K := K) hpodd
  have hζinv : IsPrimitiveRoot ((ζu⁻¹ : Aˣ) : A) p := by
    rw [IsPrimitiveRoot.coe_units_iff]
    exact hζu.inv
  let : NeZero (p : A) := ⟨by
    intro hpA
    have hpF := congrArg (algebraMap A F) hpA
    exact (ramifiedOrder_p (p := p) (K := K) hpodd).1 (by simpa using hpF)⟩
  have hroot : (cyclotomic p A).IsRoot ((ζu⁻¹ : Aˣ) : A) :=
    (isRoot_cyclotomic_iff (R := A)).mpr hζinv
  rw [IsRoot, ← map_cyclotomic p
    (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K))), eval_map] at hroot
  have harg :
      (X + 1 : W[X]).eval₂
          (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)))
          (conjugateUniformizer (p := p) (K := K) hpodd) =
        ((ζu⁻¹ : Aˣ) : A) := by
    rw [eval₂_add, eval₂_X, eval₂_one]
    change (((ζu⁻¹ : Aˣ) : A) - 1) + 1 = ((ζu⁻¹ : Aˣ) : A)
    ring
  have hcomp := eval₂_comp (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)))
    (p := cyclotomic p W) (q := X + 1) (x := conjugateUniformizer (p := p) (K := K) hpodd)
  rw [harg] at hcomp
  exact hcomp.trans hroot

/-- The integer-ring endomorphism sending `ζₚ` to `ζₚ⁻¹`. -/
noncomputable def ramifiedConjugationHom (hpodd : Odd p) : A →+* A :=
  AdjoinRoot.lift
    (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)))
    (conjugateUniformizer (p := p) (K := K) hpodd)
    (conjugateUniformizer_isRoot (p := p) (K := K) hpodd)

omit [Fintype K] in
@[simp]
lemma ramifiedConjugationHom_of (hpodd : Odd p) (x : W) :
    ramifiedConjugationHom (p := p) (K := K) hpodd
        (AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)) x) =
      AdjoinRoot.of (ramificationPolynomial (p := p) (K := K)) x := by
  exact AdjoinRoot.lift_of _

omit [Fintype K] in
@[simp]
lemma ramifiedConjugationHom_uniformizer (hpodd : Odd p) :
    ramifiedConjugationHom (p := p) (K := K) hpodd
        (uniformizer (p := p) (K := K)) =
      conjugateUniformizer (p := p) (K := K) hpodd := by
  exact AdjoinRoot.lift_root _

omit [Fintype K] in
lemma ramifiedConjugationHom_zeta (hpodd : Odd p) :
    ramifiedConjugationHom (p := p) (K := K) hpodd
        (ramifiedZetaInteger (p := p) (K := K)) =
      (((ramifiedZetaUnit (p := p) (K := K) hpodd)⁻¹ : Aˣ) : A) := by
  rw [show ramifiedZetaInteger (p := p) (K := K) =
      1 + uniformizer (p := p) (K := K) by rfl,
    map_add, map_one, ramifiedConjugationHom_uniformizer]
  simp [conjugateUniformizer]

omit [Fintype K] in
lemma ramifiedConjugationHom_involutive (hpodd : Odd p) :
    Function.Involutive (ramifiedConjugationHom (p := p) (K := K) hpodd) := by
  let σ := ramifiedConjugationHom (p := p) (K := K) hpodd
  let ζu := ramifiedZetaUnit (p := p) (K := K) hpodd
  have hσζ : σ (ζu : A) = ((ζu⁻¹ : Aˣ) : A) := by
    simpa [σ, ζu] using ramifiedConjugationHom_zeta (p := p) (K := K) hpodd
  have hmapζ : Units.map σ.toMonoidHom ζu = ζu⁻¹ := by
    ext
    exact hσζ
  have hσζinv : σ ((ζu⁻¹ : Aˣ) : A) = (ζu : A) := by
    change ((Units.map σ.toMonoidHom (ζu⁻¹) : Aˣ) : A) = (ζu : A)
    rw [map_inv, hmapζ]
    simp
  have hcomp : σ.comp σ = RingHom.id A := by
    apply AdjoinRoot.ringHom_ext
    · ext x
      simp [σ]
    · rw [RingHom.comp_apply, ramifiedConjugationHom_uniformizer]
      change σ (((ζu⁻¹ : Aˣ) : A) - 1) =
        uniformizer (p := p) (K := K)
      rw [map_sub, map_one, hσζinv]
      simp [ζu, ramifiedZetaUnit_val, ramifiedZetaInteger]
  intro x
  exact DFunLike.congr_fun hcomp x

/-- Cyclotomic conjugation on the integer ring. -/
noncomputable def ramifiedConjugationInteger (hpodd : Odd p) : A ≃+* A where
  toFun := ramifiedConjugationHom (p := p) (K := K) hpodd
  invFun := ramifiedConjugationHom (p := p) (K := K) hpodd
  left_inv := ramifiedConjugationHom_involutive (p := p) (K := K) hpodd
  right_inv := ramifiedConjugationHom_involutive (p := p) (K := K) hpodd
  map_add' := map_add _
  map_mul' := map_mul _

/-- Cyclotomic conjugation on the characteristic-zero coefficient field. -/
noncomputable def ramifiedConjugation (hpodd : Odd p) : F ≃+* F :=
  IsFractionRing.ringEquivOfRingEquiv
    (ramifiedConjugationInteger (p := p) (K := K) hpodd)

omit [Fintype K] in
@[simp]
lemma ramifiedConjugation_algebraMap (hpodd : Odd p) (a : A) :
    ramifiedConjugation (p := p) (K := K) hpodd (algebraMap A F a) =
      algebraMap A F (ramifiedConjugationInteger (p := p) (K := K) hpodd a) := by
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

omit [Fintype K] in
lemma ramifiedConjugation_zeta (hpodd : Odd p) :
    ramifiedConjugation (p := p) (K := K) hpodd
        (ramifiedZeta (p := p) (K := K)) =
      (ramifiedZeta (p := p) (K := K))⁻¹ := by
  rw [ramifiedZeta, ramifiedConjugation_algebraMap]
  change algebraMap A F
      (ramifiedConjugationHom (p := p) (K := K) hpodd
        (ramifiedZetaInteger (p := p) (K := K))) = _
  rw [ramifiedConjugationHom_zeta]
  simp [ramifiedZetaUnit_val]

omit [Fintype K] in
lemma ramifiedConjugation_primeAddChar (hpodd : Odd p) (a : ZMod p) :
    ramifiedConjugation (p := p) (K := K) hpodd
        (ramifiedPrimeAddChar (p := p) (K := K) hpodd a) =
      ramifiedPrimeAddChar (p := p) (K := K) hpodd (-a) := by
  rw [(ramifiedPrimeAddChar (p := p) (K := K) hpodd).map_neg_eq_inv]
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  change ramifiedConjugation (p := p) (K := K) hpodd
      (ramifiedZeta (p := p) (K := K) ^ a.val) =
    (ramifiedZeta (p := p) (K := K) ^ a.val)⁻¹
  rw [map_pow, ramifiedConjugation_zeta, inv_pow]

omit [Fintype K] in
lemma ramifiedConjugation_additiveCharacter (hpodd : Odd p) (u x : K) :
    ramifiedConjugation (p := p) (K := K) hpodd
        (ramifiedAdditiveCharacter (p := p) (K := K) hpodd u x) =
      ramifiedAdditiveCharacter (p := p) (K := K) hpodd (-u) x := by
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  change ramifiedConjugation (p := p) (K := K) hpodd
      (ramifiedPrimeAddChar (p := p) (K := K) hpodd
        (Algebra.trace (ZMod p) K (u * x))) =
    ramifiedPrimeAddChar (p := p) (K := K) hpodd
      (Algebra.trace (ZMod p) K ((-u) * x))
  rw [ramifiedConjugation_primeAddChar]
  congr 1
  simp

omit [Fintype K] in
lemma ramifiedValuation_algebraMap_isUnit {a : A} (ha : IsUnit a) :
    v (algebraMap A F a) = 1 := by
  exact Valuation.Integers.one_of_isUnit' ha
    ((IsDiscreteValuationRing.maximalIdeal A).valuation_le_one (K := F))

omit [Fintype K] in
lemma conjugateUniformizer_eq_unit_mul (hpodd : Odd p) :
    conjugateUniformizer (p := p) (K := K) hpodd =
      -(((ramifiedZetaUnit (p := p) (K := K) hpodd)⁻¹ : Aˣ) : A) *
        uniformizer (p := p) (K := K) := by
  let ζu := ramifiedZetaUnit (p := p) (K := K) hpodd
  have hmul : ((ζu⁻¹ : Aˣ) : A) * (ζu : A) = 1 := by simp
  change ((ζu⁻¹ : Aˣ) : A) - 1 =
    -((ζu⁻¹ : Aˣ) : A) * uniformizer (p := p) (K := K)
  rw [show uniformizer (p := p) (K := K) =
      (ζu : A) - 1 by simp [ζu, ramifiedZetaUnit_val, ramifiedZetaInteger]]
  calc
    ((ζu⁻¹ : Aˣ) : A) - 1 =
        ((ζu⁻¹ : Aˣ) : A) - ((ζu⁻¹ : Aˣ) : A) * (ζu : A) := by rw [hmul]
    _ = -((ζu⁻¹ : Aˣ) : A) * ((ζu : A) - 1) := by ring

omit [Fintype K] in
lemma ramifiedValuation_conjugateUniformizer (hpodd : Odd p) :
    v (ramifiedConjugation (p := p) (K := K) hpodd
        (algebraMap A F (uniformizer (p := p) (K := K)))) =
      v (algebraMap A F (uniformizer (p := p) (K := K))) := by
  rw [ramifiedConjugation_algebraMap]
  change v (algebraMap A F
      (ramifiedConjugationHom (p := p) (K := K) hpodd
        (uniformizer (p := p) (K := K)))) = _
  rw [ramifiedConjugationHom_uniformizer, conjugateUniformizer_eq_unit_mul,
    map_mul, Valuation.map_mul]
  have hunit : IsUnit
      (-(((ramifiedZetaUnit (p := p) (K := K) hpodd)⁻¹ : Aˣ) : A)) :=
    IsUnit.neg (Units.isUnit _)
  rw [ramifiedValuation_algebraMap_isUnit hunit, one_mul]

omit [Fintype K] in
lemma ramifiedValuation_conjugate (hpodd : Odd p) {x : F} (hx : x ≠ 0) :
    v (ramifiedConjugation (p := p) (K := K) hpodd x) = v x := by
  have hrootMax :
      (Ideal.span {uniformizer (p := p) (K := K)}).IsMaximal := by
    rw [← ramifiedResidueHom_ker]
    exact RingHom.ker_isMaximal_of_surjective _ ramifiedResidueHom_surjective
  have hmax : IsLocalRing.maximalIdeal A =
      Ideal.span {uniformizer (p := p) (K := K)} :=
    (IsLocalRing.eq_maximalIdeal hrootMax).symm
  have hirr : Irreducible (uniformizer (p := p) (K := K)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax
  obtain ⟨m, u, rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hirr hx
  simp only [Units.smul_def, Algebra.smul_def]
  rw [map_mul, map_zpow₀, ramifiedConjugation_algebraMap,
    Valuation.map_mul, map_zpow₀,
    Valuation.map_mul, map_zpow₀,
    ramifiedValuation_conjugateUniformizer]
  have hu : IsUnit (u : A) := u.isUnit
  have hσu : IsUnit
      (ramifiedConjugationInteger (p := p) (K := K) hpodd (u : A)) :=
    hu.map (ramifiedConjugationInteger (p := p) (K := K) hpodd).toRingHom
  rw [ramifiedValuation_algebraMap_isUnit hu,
    ramifiedValuation_algebraMap_isUnit hσu]

omit [Fintype K] in
lemma ramifiedOrder_conjugate (hpodd : Odd p) {x : F} (hx : x ≠ 0) :
    ramifiedOrder (p := p) (K := K)
        (ramifiedConjugation (p := p) (K := K) hpodd x) =
      ramifiedOrder (p := p) (K := K) x := by
  simp only [ramifiedOrder, ramifiedValuation_conjugate hpodd hx]

end Valuation

/-! ### The concrete arithmetic package -/

/-- The data of the Witt--cyclotomic coefficient field. -/
noncomputable def ramifiedSetupData {n : ℕ} (hpodd : Odd p) :
    SetupData p n K (RamifiedField (p := p) (K := K)) := by
  letI : IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K)) :=
    ramifiedIntegersIsDiscreteValuationRing hpodd
  exact
    { order := ramifiedOrder (p := p) (K := K)
      integral := ramifiedIntegral (p := p) (K := K)
      residue := ramifiedResidue (p := p) (K := K)
      teichmuller := ramifiedTeichmuller (p := p) (K := K)
      additiveCharacter := ramifiedAdditiveCharacter (p := p) (K := K) hpodd
      conjugate := ramifiedConjugation (p := p) (K := K) hpodd }

/-- All interface laws for the Witt--cyclotomic coefficient field. -/
theorem ramifiedSetupLaws {n : ℕ} (hpodd : Odd p) :
    SetupLaws (ramifiedSetupData (p := p) (K := K) (n := n) hpodd) := by
  let : IsDiscreteValuationRing (RamifiedIntegers (p := p) (K := K)) :=
    ramifiedIntegersIsDiscreteValuationRing hpodd
  refine
    { order_mul := ?_
      order_add := ?_
      order_inv := ?_
      order_p := ?_
      integral_iff := ?_
      integral_zero := ?_
      integral_one := ?_
      integral_add := ?_
      integral_mul := ?_
      residue_zero := ?_
      residue_one := ?_
      residue_add := ?_
      residue_mul := ?_
      residue_eq_zero_of_positive := ?_
      teichmuller_zero := ?_
      teichmuller_one := ?_
      teichmuller_mul := ?_
      teichmuller_integral := ?_
      residue_teichmuller := ?_
      additive_zero_index := ?_
      additive_zero_argument := ?_
      additive_add_index := ?_
      additive_add_argument := ?_
      additive_nonzero := ?_
      additive_nontrivial := ?_
      conjugate_order := ?_
      conjugate_additive := ?_ }
  · intro x y hx hy
    exact ramifiedOrder_mul hx hy
  · intro x y z hx hy
    exact ramifiedOrder_add hx hy
  · intro x hx
    exact ramifiedOrder_inv hx
  · obtain ⟨hp0, hporder⟩ := ramifiedOrder_p (p := p) (K := K) hpodd
    refine ⟨hp0, ?_⟩
    change ramifiedOrder (p := p) (K := K) (p : RamifiedField (p := p) (K := K)) =
      (p : ℤ) - 1
    simpa [Nat.cast_sub (show 1 ≤ p from (Fact.out : p.Prime).one_le)] using hporder
  · exact ramifiedIntegral_iff
  · exact ramifiedIntegral_zero
  · exact ramifiedIntegral_one
  · intro x y hx hy
    exact ramifiedIntegral_add hx hy
  · intro x y hx hy
    exact ramifiedIntegral_mul hx hy
  · exact ramifiedResidue_zero
  · exact ramifiedResidue_one
  · intro x y hx hy
    exact ramifiedResidue_add hx hy
  · intro x y hx hy
    exact ramifiedResidue_mul hx hy
  · intro x hx
    exact ramifiedResidue_eq_zero_of_positive hx
  · exact ramifiedTeichmuller_zero
  · exact ramifiedTeichmuller_one
  · exact ramifiedTeichmuller_mul
  · exact ramifiedTeichmuller_integral
  · exact ramifiedResidue_teichmuller
  · exact ramifiedAdditive_zero_index hpodd
  · exact ramifiedAdditive_zero_argument hpodd
  · exact ramifiedAdditive_add_index hpodd
  · exact ramifiedAdditive_add_argument hpodd
  · exact ramifiedAdditive_nonzero hpodd
  · intro u hu
    exact ramifiedAdditive_nontrivial hpodd hu
  · intro x hx
    exact ramifiedOrder_conjugate hpodd hx
  · exact ramifiedConjugation_additiveCharacter hpodd

/-- The coefficient-field package for a perfect field `K`; `concretePackage` is this
package for a finite field, where `PerfectRing K p` holds automatically. -/
noncomputable def ramifiedPackage {n : ℕ} (hpodd : Odd p) : Package p n K where
  Coeff := RamifiedField (p := p) (K := K)
  coeffField := inferInstance
  data := ramifiedSetupData (p := p) (K := K) hpodd
  laws := ramifiedSetupLaws (p := p) (K := K) hpodd

end

section Concrete

variable {p n : ℕ} {K : Type u}
  [Fact p.Prime] [Field K] [Fintype K] [CharP K p]

/-- The selected concrete coefficient-field package: the fraction field of the
Eisenstein extension of `WittVector p K` generated by `ζₚ - 1`. -/
noncomputable def concretePackage
    (_hn : 0 < n) (_hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (hpodd : Odd p) : Package p n K := by
  letI : PerfectRing K p := inferInstance
  exact ramifiedPackage (p := p) (K := K) hpodd

end Concrete

end PlanarDegreeBound.Arithmetic
