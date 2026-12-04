module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import DembowskiOstrom.Localization.Conjugation

@[expose] public section

/-!
# The element `Π` and annihilation by `Π`

Write-up: `localization.tex`, Section "A sign test" (`sec:signtest`): `def:Pi`,
`eq:Pinorm`, `eq:Pivalues`, `lem:primitivezero`.

`Π = ∏_{ℓ ∣ R} (1 - Y^{R/ℓ})` is `piElem R` (also used in smallradical.tex, `lem:liftF`,
through `locF`).
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### The element `Π` (`def:Pi`) -/

/-- `Π = ∏_ℓ (1 - Y^{R/ℓ}) ∈ ℛ'`, the product over the prime factors `ℓ` of
`R` (write-up: `def:Pi`).  Used in smallradical.tex (`lem:liftF`) through `locF`. -/
noncomputable def piElem (R : ℕ) : CyclicPoly R :=
  ∏ ℓ ∈ R.primeFactors, (1 - CyclicPoly.monomial ((R / ℓ : ℕ) : ZMod R) 1)

/-- `‖∏_i E_i‖₁ ≤ ∏_i ‖E_i‖₁`. -/
theorem l1Norm_prod_le {m : ℕ} {ι : Type*} (s : Finset ι) (E : ι → CyclicPoly m) :
    l1Norm (∏ i ∈ s, E i) ≤ ∏ i ∈ s, l1Norm (E i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, AddMonoidAlgebra.one_def]
    exact (l1Norm_monomial (0 : ZMod m) 1).le
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- **Norm of `Π`** (write-up: `eq:Pinorm`, first inequality): `‖Π‖₁ ≤ 2^{ω(R)}`. -/
theorem l1Norm_piElem_le (_hR : 0 < R) : l1Norm (piElem R) ≤ 2 ^ numPrimeFactors R := by
  refine (l1Norm_prod_le _ _).trans ?_
  rw [numPrimeFactors, ← Finset.prod_const]
  refine Finset.prod_le_prod fun ℓ _ ↦ (l1Norm_sub_le _ _).trans ?_
  rw [AddMonoidAlgebra.one_def]
  have h1 := l1Norm_monomial (0 : ZMod R) 1
  unfold monomial at h1
  rw [h1, l1Norm_monomial]
  rfl

/-- `2^{ω(R)} ≤ R` (write-up: `eq:Pinorm`, second inequality). -/
theorem two_pow_numPrimeFactors_le (hR : 0 < R) : 2 ^ numPrimeFactors R ≤ R := by
  rw [numPrimeFactors, ← Finset.prod_const]
  refine (Finset.prod_le_prod fun ℓ hℓ ↦ (Nat.prime_of_mem_primeFactors hℓ).two_le).trans ?_
  exact Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)

/-- `G ↦ G(ζ)` as a ring homomorphism, for an `R`-th root of unity `ζ`. -/
noncomputable def evalCRingHom (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) : CyclicPoly R →+* ℂ where
  toFun G := evalC G ζ
  map_zero' := evalC_zero ζ
  map_add' G H := evalC_add G H ζ
  map_one' := evalC_one hR ζ
  map_mul' G H := evalC_mul hR hζ G H

/-- `Π(ζ) = ∏_ℓ (1 - ζ^{R/ℓ})` for an `R`-th root of unity `ζ`. -/
theorem evalC_piElem (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) :
    evalC (piElem R) ζ = ∏ ℓ ∈ R.primeFactors, (1 - ζ ^ (R / ℓ)) := by
  have h := map_prod (evalCRingHom hR hζ)
    (fun ℓ ↦ 1 - CyclicPoly.monomial ((R / ℓ : ℕ) : ZMod R) 1) R.primeFactors
  change evalC (piElem R) ζ = _ at h
  rw [h]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have : NeZero R := ⟨hR.ne'⟩
  have hlt : R / ℓ < R := Nat.div_lt_self hR (Nat.prime_of_mem_primeFactors hℓ).one_lt
  rw [map_sub, map_one]
  change 1 - evalC (AddMonoidAlgebra.single _ 1) ζ = _
  rw [evalC_single, ZMod.val_cast_of_lt hlt, Int.cast_one, one_mul]

/-- `‖Π‖₁ ≤ R` (write-up: `eq:Pinorm`). -/
theorem l1Norm_piElem_le_self (hR : 0 < R) : l1Norm (piElem R) ≤ R :=
  (l1Norm_piElem_le hR).trans (two_pow_numPrimeFactors_le hR)

/-- **Values of `Π`** (write-up: `eq:Pivalues`): for an `R`-th root of unity `ζ`,
`Π(ζ) ≠ 0` iff `ζ` is a primitive `R`-th root of unity. -/
theorem evalC_piElem_ne_zero_iff (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) :
    evalC (piElem R) ζ ≠ 0 ↔ IsPrimitiveRoot ζ R := by
  rw [evalC_piElem hR hζ, Finset.prod_ne_zero_iff]
  simp only [sub_ne_zero]
  constructor
  · intro h
    have hord : orderOf ζ = R := orderOf_eq_of_pow_and_pow_div_prime hζ fun ℓ hℓ hdvd ↦
      (h ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hdvd, hR.ne'⟩)).symm
    rw [← hord]
    exact IsPrimitiveRoot.orderOf ζ
  · intro hprim ℓ hℓ
    have hℓ' := Nat.prime_of_mem_primeFactors hℓ
    have hdvd := Nat.dvd_of_mem_primeFactors hℓ
    refine (hprim.pow_ne_one_of_pos_of_lt ?_ (Nat.div_lt_self hR hℓ'.one_lt)).symm
    exact (Nat.div_pos (Nat.le_of_dvd hR hdvd) hℓ'.pos).ne'

/-- `Π ≠ 0` (write-up: after `eq:Pivalues`). -/
theorem piElem_ne_zero (hR : 0 < R) : piElem R ≠ 0 := by
  have hprim := Complex.isPrimitiveRoot_exp R hR.ne'
  intro h
  have := (evalC_piElem_ne_zero_iff hR hprim.pow_eq_one).mpr hprim
  rw [h, evalC_zero] at this
  exact this rfl

/-! ### `lem:primitivezero` -/

/-- **Annihilation by `Π`, (i) ⇔ (ii)** (write-up: `lem:primitivezero`): `Π G = 0` iff
`G(ζ) = 0` for every primitive `R`-th root of unity `ζ`. -/
theorem piElem_mul_eq_zero_iff_forall (hR : 0 < R) (G : CyclicPoly R) :
    piElem R * G = 0 ↔ ∀ ζ : ℂ, IsPrimitiveRoot ζ R → evalC G ζ = 0 := by
  constructor
  · intro h ζ hζ
    have hmul := evalC_mul hR hζ.pow_eq_one (piElem R) G
    rw [h, evalC_zero] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left
      ((evalC_piElem_ne_zero_iff hR hζ.pow_eq_one).mpr hζ)
  · intro h
    refine eq_zero_of_forall_evalC_eq_zero hR fun ζ hζ ↦ ?_
    rw [evalC_mul hR hζ]
    by_cases hp : IsPrimitiveRoot ζ R
    · rw [h ζ hp, mul_zero]
    · rw [not_not.mp (mt (evalC_piElem_ne_zero_iff hR hζ).mp hp), zero_mul]

/-- **Galois conjugates, (iii) ⇒ (ii)** (write-up: `lem:primitivezero`): if `G` vanishes
at one primitive `R`-th root of unity, then at all of them (they are the conjugates over
`ℚ`; Mathlib: `Polynomial.cyclotomic_eq_minpoly_rat`). -/
theorem evalC_eq_zero_of_isPrimitiveRoot (hR : 0 < R) {G : CyclicPoly R} {ζ₀ ζ : ℂ}
    (hζ₀ : IsPrimitiveRoot ζ₀ R) (h0 : evalC G ζ₀ = 0) (hζ : IsPrimitiveRoot ζ R) :
    evalC G ζ = 0 := by
  classical
  have : NeZero R := ⟨hR.ne'⟩
  set P : Polynomial ℚ :=
    ∑ q : ZMod R, Polynomial.C (G.coeff q : ℚ) * Polynomial.X ^ q.val with hP
  have haeval : ∀ x : ℂ, Polynomial.aeval x P = evalC G x := fun x ↦ by
    rw [evalC, Finsupp.sum_fintype _ _ (by simp), hP, map_sum]
    simp
  have hdvd : minpoly ℚ ζ₀ ∣ P := minpoly.dvd ℚ ζ₀ (by rw [haeval]; exact h0)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ₀ hR,
    Polynomial.cyclotomic_eq_minpoly_rat hζ hR] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  rw [← haeval, hQ, map_mul, minpoly.aeval, zero_mul]

/-- **Annihilation by `Π`, (i) ⇔ (iii)** (write-up: `lem:primitivezero`): `Π G = 0` iff
`G(ζ) = 0` for some primitive `R`-th root of unity `ζ`. -/
theorem piElem_mul_eq_zero_iff_exists (hR : 0 < R) (G : CyclicPoly R) :
    piElem R * G = 0 ↔ ∃ ζ : ℂ, IsPrimitiveRoot ζ R ∧ evalC G ζ = 0 := by
  rw [piElem_mul_eq_zero_iff_forall hR]
  constructor
  · intro h
    have hprim := Complex.isPrimitiveRoot_exp R hR.ne'
    exact ⟨_, hprim, h _ hprim⟩
  · rintro ⟨ζ₀, hζ₀, h0⟩ ζ hζ
    exact evalC_eq_zero_of_isPrimitiveRoot hR hζ₀ h0 hζ

end DembowskiOstrom.Localization
