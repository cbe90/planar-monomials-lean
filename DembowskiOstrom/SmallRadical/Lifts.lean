module

public import DembowskiOstrom.Strip.Regular
public import DembowskiOstrom.Strip.Primitive
public import DembowskiOstrom.Strip.Kummer
public import DembowskiOstrom.Overview.Dilation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
# Lifts: vanishing at all pairs, Galois conjugation, lifts of products

Write-up: `smallradical.tex`, Section "The lift of the localized relation" (`sec:lifts`):
`lem:allpairs`, `lem:conjugate`, `lem:liftproduct` (these concern arbitrary strip data).

* `lem:allpairs` is reduced to shift polynomials with support in `Σ⁺`
  (`ShiftPoly.exists_nonnegSupport_ofShift_mul`) and to `𝖤 = 0`
  (`regularMatrix_eq_zero_of_forall_chi_eq_zero`, from `lem:eigenvectors`).
* In `lem:conjugate` the numbers `f_{i,s}` are `S.repCoeff p E` (`chi_eq_sum_repCoeff`, which
  holds for every shift polynomial, so no reduction to `Σ⁺` is needed); the Galois step is
  `sum_rat_mul_pow_eq_zero_of_isPrimitiveRoot`.
* In `lem:liftproduct` the hypothesis `|[e a]_h| + |[e a']_h| < h/2` is doubled.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- **Shifting into `Σ⁺`** (write-up: first step of the proof of `lem:allpairs`): for every
shift polynomial `E` there is `u₀ ≥ 0` such that `S^{(u₀,0)} E` has support in `Σ⁺`. -/
theorem ShiftPoly.exists_nonnegSupport_ofShift_mul {m : ℕ} (E : ShiftPoly m) :
    ∃ u₀ : ℕ,
      ShiftPoly.NonnegSupport (ShiftPoly.ofShift (((u₀ : ℤ), (0 : ZMod m)) : Strip m) * E) := by
  classical
  refine ⟨E.coeff.support.sup fun g => (-g.1).toNat, fun g hg => ?_⟩
  set u₀ := E.coeff.support.sup fun g => (-g.1).toNat
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hg
  have hx : -((u₀ : ℤ), (0 : ZMod m)) + g ∈ E.coeff.support := Finsupp.mem_support_iff.mpr hg
  have hle : (-(-((u₀ : ℤ), (0 : ZMod m)) + g).1).toNat ≤ u₀ :=
    Finset.le_sup (f := fun g : Strip m => (-g.1).toNat) hx
  simp only [Prod.fst_add, Prod.fst_neg] at hle
  omega

/-- **Galois conjugation of sums of roots of unity** (write-up: step in the proof of
`lem:conjugate`): if `f : ℤ/mℤ → ℚ` and `∑_s f_s ζ₀^s = 0` for one primitive `m`-th root of
unity `ζ₀`, then `∑_s f_s ζ^s = 0` for every primitive `m`-th root of unity `ζ` (they are the
conjugates of `ζ₀` over `ℚ`; Mathlib: `Polynomial.cyclotomic_eq_minpoly_rat`,
`Polynomial.cyclotomic.irreducible_rat`; cf. `Localization.evalC_eq_zero_of_isPrimitiveRoot`
for integer coefficients). -/
theorem sum_rat_mul_pow_eq_zero_of_isPrimitiveRoot {m : ℕ} [NeZero m] (f : ZMod m → ℚ)
    {ζ₀ ζ : ℂ} (hζ₀ : IsPrimitiveRoot ζ₀ m) (h0 : ∑ s : ZMod m, (f s : ℂ) * ζ₀ ^ s.val = 0)
    (hζ : IsPrimitiveRoot ζ m) : ∑ s : ZMod m, (f s : ℂ) * ζ ^ s.val = 0 := by
  classical
  have hm : 0 < m := NeZero.pos m
  set P : Polynomial ℚ := ∑ s : ZMod m, Polynomial.C (f s) * Polynomial.X ^ s.val with hP
  have haeval : ∀ x : ℂ, Polynomial.aeval x P = ∑ s : ZMod m, (f s : ℂ) * x ^ s.val := fun x => by
    rw [hP, map_sum]
    simp
  have hdvd : minpoly ℚ ζ₀ ∣ P := minpoly.dvd ℚ ζ₀ (by rw [haeval]; exact h0)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ₀ hm,
    Polynomial.cyclotomic_eq_minpoly_rat hζ hm] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  rw [← haeval, hQ, map_mul, minpoly.aeval, zero_mul]

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- **`χ(E) = 0` on `Ω` forces `𝖤 = 0`** (write-up: step in the proof of `lem:allpairs`): for
`E` with support in `Σ⁺`, the endomorphism `𝖤` annihilates the basis `(v_{ϑ,ζ})_{Ω}` of
`V ⊗ ℂ` (`lem:eigenvectors`: `regularMatrix_mulVec_eigenvector`,
`linearIndependent_eigenvector`, `card_pairs`), hence vanishes. -/
theorem regularMatrix_eq_zero_of_forall_chi_eq_zero {p : ℕ} (hp : p.Prime) {E : ShiftPoly S.m}
    (hE : ShiftPoly.NonnegSupport E) (h : ∀ ω ∈ S.pairs p, ShiftPoly.chi ω E = 0) :
    S.regularMatrix p E = 0 := by
  classical
  set M : Matrix S.Rep S.Rep ℂ := (S.regularMatrix p E).map (Int.cast : ℤ → ℂ) with hM
  have hli := S.linearIndependent_eigenvector hp
  have hcard : Fintype.card (S.pairs p) = Module.finrank ℂ (S.Rep → ℂ) := by
    rw [Fintype.card_coe, S.card_pairs hp, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
  have hne : Nonempty (S.pairs p) := by
    rw [← Fintype.card_pos_iff, hcard, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
    exact Nat.mul_pos S.e_pos S.m_pos
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  have hker : Matrix.toLin' M = 0 := by
    have hle : Submodule.span ℂ (Set.range fun ω : S.pairs p => S.eigenvector (ω : ℂ × ℂ)) ≤
        LinearMap.ker (Matrix.toLin' M) := by
      rw [Submodule.span_le]
      rintro _ ⟨ω, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply, hM,
        S.regularMatrix_mulVec_eigenvector hp ω.2 hE, h ω ω.2, zero_smul]
    rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
    exact hle
  have hM0 : M = 0 := Matrix.toLin'.map_eq_zero_iff.mp hker
  ext i j
  have := congrFun (congrFun hM0 i) j
  simp only [hM, Matrix.map_apply, Matrix.zero_apply, Int.cast_eq_zero] at this
  simpa using this

/-- `p` is a unit of `ℤ/N_nℤ` for `n ≥ 1` (write-up: proof of `lem:allpairs`, "a unit of
`ℤ/Nℤ`"). -/
theorem isUnit_p_zmod {p n : ℕ} (hp : 1 ≤ p) (hn : 0 < n) : IsUnit (p : ZMod (p ^ n - 1)) := by
  have h1 : (p : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    have h : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp
    rw [← Nat.cast_pow, show p ^ n = (p ^ n - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self,
      zero_add, Nat.cast_one]
  exact IsUnit.of_mul_eq_one _ h1

/-- **Shift polynomials vanishing at all pairs** (write-up: `lem:allpairs`).  If a
shift polynomial `E` vanishes at every pair of `Ω`, then `E(p) = 0`.  Uses
`lem:regular`(b) (`shiftValue_eq_zero_of_regularMatrix_eq_zero`). -/
theorem shiftValue_eq_zero_of_forall_chi_eq_zero {p : ℕ} (hp : p.Prime) {E : ShiftPoly S.m}
    (h : ∀ ω ∈ S.pairs p, ShiftPoly.chi ω E = 0) : S.shiftValue p E = 0 := by
  obtain ⟨u₀, hu₀⟩ := ShiftPoly.exists_nonnegSupport_ofShift_mul E
  set g : Strip S.m := ((u₀ : ℤ), (0 : ZMod S.m))
  have h1 : ∀ ω ∈ S.pairs p, ShiftPoly.chi ω (ShiftPoly.ofShift g * E) = 0 := by
    intro ω hω
    rw [ShiftPoly.chi_mul ((S.mem_pairs p ω).1 hω).1 (S.fst_ne_zero_of_mem_pairs hp hω), h ω hω,
      mul_zero]
  have h2 := S.shiftValue_eq_zero_of_regularMatrix_eq_zero hp hu₀
    (S.regularMatrix_eq_zero_of_forall_chi_eq_zero hp hu₀ h1)
  rw [S.shiftValue_mul hp, ShiftPoly.ofShift, S.shiftValue_single, Int.cast_one, one_mul] at h2
  exact ((isUnit_p_zmod hp.one_lt.le S.n_pos).pow _).mul_right_eq_zero.mp h2

/-- **Galois conjugate pairs** (write-up: `lem:conjugate`).  Suppose `p ∤ m`.  If a
shift polynomial vanishes at one primitive pair, then it vanishes at every primitive pair.
Uses `chi_eq_sum_repCoeff`, `lem:kummer` (`eq_zero_of_sum_mul_pow_eq_zero`) and
`sum_rat_mul_pow_eq_zero_of_isPrimitiveRoot`. -/
theorem chi_eq_zero_of_isPrimitiveRoot {p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ S.m)
    (E : ShiftPoly S.m) {ω₀ ω : ℂ × ℂ} (hω₀ : ω₀ ∈ S.pairs p)
    (hprim₀ : IsPrimitiveRoot ω₀.2 S.m) (h0 : ShiftPoly.chi ω₀ E = 0) (hω : ω ∈ S.pairs p)
    (hprim : IsPrimitiveRoot ω.2 S.m) : ShiftPoly.chi ω E = 0 := by
  classical
  set f := S.repCoeff p E
  -- `χ(E) = ∑_{i<e} ϑ^i c_i(ζ)` with `c_i(ζ) = ∑_s f_{i,s} ζ^s`
  have hsplit : ∀ ω' ∈ S.pairs p, ShiftPoly.chi ω' E =
      ∑ i : Fin S.e, (∑ s : ZMod S.m, (f (i, s) : ℂ) * ω'.2 ^ s.val) * ω'.1 ^ (i : ℕ) := by
    intro ω' hω'
    rw [S.chi_eq_sum_repCoeff hp E hω', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  -- Kummer: all `c_i(ζ₀) = 0`
  have hc0 : ∀ i : Fin S.e, ∑ s : ZMod S.m, (f (i, s) : ℂ) * ω₀.2 ^ s.val = 0 := by
    obtain ⟨-, hϑ⟩ := (S.mem_pairs p ω₀).1 hω₀
    refine eq_zero_of_sum_mul_pow_eq_zero hp S.m_pos hpm hprim₀ hϑ
      (fun i => ∑ s : ZMod S.m, (f (i, s) : ℂ) * ω₀.2 ^ s.val) (fun i => ?_) ?_
    · refine sum_mem fun s _ => mul_mem ?_ ?_
      · have := IntermediateField.algebraMap_mem
          (IntermediateField.adjoin ℚ ({ω₀.2} : Set ℂ)) (f (i, s))
        rwa [eq_ratCast] at this
      · exact pow_mem (IntermediateField.subset_adjoin ℚ ({ω₀.2} : Set ℂ) rfl) _
    · rw [← hsplit ω₀ hω₀]
      exact h0
  rw [hsplit ω hω]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sum_rat_mul_pow_eq_zero_of_isPrimitiveRoot (fun s => f (i, s)) hprim₀ (hc0 i) hprim,
    zero_mul]

/-- **Sum of centred lifts** (write-up: proof of `lem:liftproduct`): if
`|[e a]_h| + |[e a']_h| < h/2`, then `a^* + a'^* = (a + a')^*`.  Uses
`eq_centredLift_of_rho_eq`. -/
theorem centredLift_add_centredLift (a a' : ZMod n)
    (h : 2 * (|centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| +
      |centredResidue S.h ((S.e : ℤ) * (a'.val : ℤ))|) < (S.h : ℤ)) :
    S.centredLift a + S.centredLift a' = S.centredLift (a + a') := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  apply S.eq_centredLift_of_rho_eq
  · rw [map_add, S.rho_centredLift, S.rho_centredLift]
  · rw [Prod.fst_add, S.centredLift_fst, S.centredLift_fst]
    symm
    apply centredResidue_eq_of_dvd_sub
    · -- `(a + a').val ≡ a.val + a'.val (mod n)` and `h ∣ n`
      have hn : (S.h : ℤ) ∣ (n : ℤ) := ⟨S.m, by exact_mod_cast S.n_eq⟩
      have h1 : (n : ℤ) ∣ ((a + a').val : ℤ) - (a.val + a'.val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      have h2 := dvd_centredResidue_sub S.h ((S.e : ℤ) * (a.val : ℤ))
      have h3 := dvd_centredResidue_sub S.h ((S.e : ℤ) * (a'.val : ℤ))
      have h4 : (S.h : ℤ) ∣ (S.e : ℤ) * (((a + a').val : ℤ) - (a.val + a'.val)) :=
        Dvd.dvd.mul_left (hn.trans h1) _
      have := dvd_sub h4 (dvd_add h2 h3)
      convert this using 1
      ring
    · calc 2 * |centredResidue S.h ((S.e : ℤ) * (a.val : ℤ)) +
            centredResidue S.h ((S.e : ℤ) * (a'.val : ℤ))|
          ≤ 2 * (|centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| +
            |centredResidue S.h ((S.e : ℤ) * (a'.val : ℤ))|) := by
            gcongr
            exact abs_add_le _ _
        _ < S.h := h

/-- `E ↦ E^*` as an additive homomorphism `ℛ_n → ℤ[Σ]` (write-up: proof of
`lem:liftproduct`). -/
noncomputable def liftPolyHom : CyclicPoly n →+ ShiftPoly S.m where
  toFun := S.liftPoly
  map_zero' := by
    rw [liftPoly, AddMonoidAlgebra.coeff_zero, Finsupp.mapDomain_zero]
    rfl
  map_add' := S.liftPoly_add

/-- **The lift of a product** (write-up: `lem:liftproduct`).  If
`|[e a]_h| + |[e a']_h| < h/2` for all `a ∈ supp E`, `a' ∈ supp E'`, then
`(E E')^* = E^* E'^*`. -/
theorem liftPoly_mul_of_small {E E' : CyclicPoly n}
    (h : ∀ a ∈ supp E, ∀ a' ∈ supp E',
      2 * (|centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| +
        |centredResidue S.h ((S.e : ℤ) * (a'.val : ℤ))|) < (S.h : ℤ)) :
    S.liftPoly (E * E') = S.liftPoly E * S.liftPoly E' := by
  have hsingle : ∀ (a : ZMod n) (c : ℤ),
      S.liftPoly (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (S.centredLift a) c :=
    fun a c => S.liftPoly_monomial a c
  rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.mul_def]
  change S.liftPolyHom _ = _
  rw [map_finsuppSum]
  simp only [map_finsuppSum]
  rw [liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index_inj S.centredLift_injective]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index_inj S.centredLift_injective]
  refine Finsupp.sum_congr fun a' ha' => ?_
  change S.liftPoly _ = _
  rw [hsingle, S.centredLift_add_centredLift a a' (h a ha a' ha')]

end StripDatum

end DembowskiOstrom
