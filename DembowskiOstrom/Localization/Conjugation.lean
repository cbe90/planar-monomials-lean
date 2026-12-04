module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import DembowskiOstrom.Localization.Subring

@[expose] public section

/-!
# Values at roots of unity and the maps `T_j`

Write-up: `localization.tex`, Section "A sign test" (`sec:signtest`), first part:
values `G(ζ)` at `R`-th roots of unity, `def:Tj`, `eq:conjvalue`, `lem:conjugation`,
and the coefficients `γ_j`.

* `G(ζ) = ∑_q G_q ζ^q` for `G ∈ ℛ' = CyclicPoly R` and `ζ ∈ ℂ` is `evalC G ζ`
  (computed with the representatives `⟨q⟩`; a ring homomorphism when `ζ^R = 1`).
* `T_j` depends only on `j mod R`; it is `conjR u` (on `ℛ'`) and `conjN n₀ u` (on
  `ℛ_n`) for `u ∈ ℤ/Rℤ`; for an integer `j` prime to `R`, `T_j = conjR (j : ZMod R)` and
  `T_j^{-1} = conjR (j : ZMod R)⁻¹`.  `conjR u` is defined for every `u` (the ring
  endomorphism induced by `Y ↦ Y^u`); it is an automorphism when `u` is a unit.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### Values at roots of unity -/

/-- `G(ζ) = ∑_{q ∈ ℤ/Rℤ} G_q ζ^{⟨q⟩}` for `G ∈ ℛ'` and `ζ ∈ ℂ` (write-up: `sec:signtest`,
"Values at roots of unity"). -/
noncomputable def evalC {R : ℕ} (G : CyclicPoly R) (ζ : ℂ) : ℂ :=
  G.coeff.sum fun q c => (c : ℂ) * ζ ^ q.val

/-- `G ↦ G(ζ)` is additive. -/
theorem evalC_add (G H : CyclicPoly R) (ζ : ℂ) : evalC (G + H) ζ = evalC G ζ + evalC H ζ := by
  rw [evalC, evalC, evalC, AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]

/-- `0(ζ) = 0`. -/
theorem evalC_zero (ζ : ℂ) : evalC (0 : CyclicPoly R) ζ = 0 := by
  rw [evalC, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

/-- `G ↦ G(ζ)` as an additive homomorphism. -/
noncomputable def evalCHom (R : ℕ) (ζ : ℂ) : CyclicPoly R →+ ℂ where
  toFun G := evalC G ζ
  map_zero' := evalC_zero ζ
  map_add' G H := evalC_add G H ζ

/-- Values of a `Finsupp.sum`. -/
theorem evalC_finsuppSum {ι M : Type*} [Zero M] (f : ι →₀ M) (g : ι → M → CyclicPoly R)
    (ζ : ℂ) : evalC (f.sum g) ζ = f.sum fun i m ↦ evalC (g i m) ζ :=
  map_sum (evalCHom R ζ) _ _

/-- `(c Y^q)(ζ) = c ζ^{⟨q⟩}`. -/
theorem evalC_single (q : ZMod R) (c : ℤ) (ζ : ℂ) :
    evalC (AddMonoidAlgebra.single q c) ζ = (c : ℂ) * ζ ^ q.val := by
  rw [evalC, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- `ζ^{m mod R} = ζ^m` for an `R`-th root of unity `ζ`. -/
theorem pow_mod_of_pow_eq_one {ζ : ℂ} (hζ : ζ ^ R = 1) (m : ℕ) : ζ ^ (m % R) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m R, pow_add, pow_mul, hζ, one_pow, mul_one]

/-- `ζ^{⟨a + b⟩} = ζ^{⟨a⟩} ζ^{⟨b⟩}` for an `R`-th root of unity `ζ`. -/
theorem pow_val_add (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) (a b : ZMod R) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  have : NeZero R := ⟨hR.ne'⟩
  rw [ZMod.val_add, pow_mod_of_pow_eq_one hζ, pow_add]

/-- `ζ^{⟨u q⟩} = (ζ^{⟨u⟩})^{⟨q⟩}` for an `R`-th root of unity `ζ`. -/
theorem pow_val_mul (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) (u q : ZMod R) :
    ζ ^ (u * q).val = (ζ ^ u.val) ^ q.val := by
  have : NeZero R := ⟨hR.ne'⟩
  rw [ZMod.val_mul, pow_mod_of_pow_eq_one hζ, pow_mul]

/-- `G ↦ G(ζ)` is multiplicative for an `R`-th root of unity `ζ` (write-up:
`sec:signtest`: "is a homomorphism of rings from `ℛ'` to `ℂ`"). -/
theorem evalC_mul (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) (G H : CyclicPoly R) :
    evalC (G * H) ζ = evalC G ζ * evalC H ζ := by
  rw [AddMonoidAlgebra.mul_def, evalC_finsuppSum]
  simp only [evalC_finsuppSum]
  conv_rhs => rw [evalC, evalC, Finsupp.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only
  rw [evalC_single, pow_val_add hR hζ]
  push_cast
  ring

/-- `1(ζ) = 1`. -/
theorem evalC_one (_hR : 0 < R) (ζ : ℂ) : evalC (1 : CyclicPoly R) ζ = 1 := by
  rw [AddMonoidAlgebra.one_def, evalC_single, ZMod.val_zero, pow_zero, Int.cast_one, one_mul]

/-- An element of `ℛ'` that vanishes at all `R`-th roots of unity is `0` (write-up:
`sec:signtest`, "Values at roots of unity"). -/
theorem eq_zero_of_forall_evalC_eq_zero (hR : 0 < R) {G : CyclicPoly R}
    (h : ∀ ζ : ℂ, ζ ^ R = 1 → evalC G ζ = 0) : G = 0 := by
  classical
  have : NeZero R := ⟨hR.ne'⟩
  set P : Polynomial ℂ :=
    ∑ q : ZMod R, Polynomial.C (G.coeff q : ℂ) * Polynomial.X ^ q.val with hP
  have hevalP : ∀ x : ℂ, P.eval x = evalC G x := fun x ↦ by
    rw [hP, Polynomial.eval_finsetSum, evalC, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have hcoeffP : ∀ q : ZMod R, P.coeff q.val = G.coeff q := fun q ↦ by
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, (ZMod.val_injective R).eq_iff]
    rw [Finset.sum_ite_eq]
    simp
  have hdeg : P.natDegree < Fintype.card (ZMod R) := by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := R - 1)
      fun q _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_) (by omega)
    have := ZMod.val_lt q
    omega
  obtain ⟨ζ₀, hprim⟩ : ∃ ζ₀ : ℂ, IsPrimitiveRoot ζ₀ R :=
    ⟨_, Complex.isPrimitiveRoot_exp R hR.ne'⟩
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun q : ZMod R ↦ ζ₀ ^ q.val) ?_ ?_ hdeg
    · intro q q' hqq'
      exact ZMod.val_injective R (hprim.pow_inj (ZMod.val_lt q) (ZMod.val_lt q') hqq')
    · intro q
      rw [hevalP]
      refine h _ ?_
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)
  have := hcoeffP q
  rw [hP0, Polynomial.coeff_zero] at this
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact_mod_cast this.symm

/-! ### The maps `T_j` (`def:Tj`) -/

/-- `T_u` on `ℛ'` (write-up: `def:Tj`(a)): `∑ G_q Y^q ↦ ∑ G_q Y^{uq}`, the ring
endomorphism induced by `Y ↦ Y^u`. -/
noncomputable def conjR {R : ℕ} (u : ZMod R) : CyclicPoly R →+* CyclicPoly R :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft u)

/-- `T_u` on `ℛ_n` (write-up: `def:Tj`(b)): `∑_{i<n₀} X^i E^{(i)} ↦ ∑_{i<n₀} X^i T_u E^{(i)}`. -/
noncomputable def conjN (n₀ : ℕ) {n R : ℕ} (u : ZMod R) (E : CyclicPoly n) : CyclicPoly n :=
  ∑ i ∈ Finset.range n₀, xPow (i : ZMod n) * incl n n₀ (conjR u (coord n₀ R E i))

/-- `T_u T_{u'} = T_{u u'}` on `ℛ'` (write-up: after `def:Tj`). -/
theorem conjR_conjR (u u' : ZMod R) (G : CyclicPoly R) :
    conjR u (conjR u' G) = conjR (u * u') G := by
  have h : (AddMonoidHom.mulLeft u).comp (AddMonoidHom.mulLeft u') =
      AddMonoidHom.mulLeft (u * u') := by
    ext q
    simp [mul_assoc]
  unfold conjR
  rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp, h]

/-- `T_1` is the identity. -/
theorem conjR_one (G : CyclicPoly R) : conjR (1 : ZMod R) G = G := by
  have h : AddMonoidHom.mulLeft (1 : ZMod R) = AddMonoidHom.id _ := by
    ext q
    simp
  unfold conjR
  rw [h, AddMonoidAlgebra.mapDomainRingHom_id]
  rfl

/-- For a unit `u`, the coefficient of `T_u G` at `Y^{uq}` is `G_q` (write-up: after
`def:Tj`). -/
theorem coeff_conjR_mul (hu : IsUnit u) (G : CyclicPoly R) (q : ZMod R) :
    (conjR u G).coeff (u * q) = G.coeff q := by
  show (Finsupp.mapDomain (fun q : ZMod R ↦ u * q) G.coeff) (u * q) = G.coeff q
  exact Finsupp.mapDomain_apply_of_injective hu.mul_right_injective G.coeff q

/-- `‖T_u G‖₁ = ‖G‖₁` for a unit `u` (write-up: after `def:Tj`). -/
theorem l1Norm_conjR (hu : IsUnit u) (G : CyclicPoly R) : l1Norm (conjR u G) = l1Norm G := by
  show (Finsupp.mapDomain (fun q : ZMod R ↦ u * q) G.coeff).sum (fun _ c ↦ c.natAbs) = _
  exact Finsupp.sum_mapDomain_index_inj hu.mul_right_injective

/-- **Values of conjugates** (write-up: `eq:conjvalue`): `(T_u G)(ζ) = G(ζ^u)` for every
`R`-th root of unity `ζ`. -/
theorem evalC_conjR (hR : 0 < R) {ζ : ℂ} (hζ : ζ ^ R = 1) (u : ZMod R) (G : CyclicPoly R) :
    evalC (conjR u G) ζ = evalC G (ζ ^ u.val) := by
  show (Finsupp.mapDomain (fun q : ZMod R ↦ u * q) G.coeff).sum
    (fun q c ↦ (c : ℂ) * ζ ^ q.val) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring), evalC]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only
  rw [pow_val_mul hR hζ]

/-- The coordinates of `T_u E` are the `T_u E^{(i)}`. -/
theorem coord_conjN (hS : SubringSetup n n₀ R) (u : ZMod R) (E : CyclicPoly n) {i : ℕ}
    (hi : i < n₀) : coord n₀ R (conjN n₀ u E) i = conjR u (coord n₀ R E i) :=
  coord_sum_xPow_mul_incl hS _ hi

/-- The coordinates of `G ∈ ℛ'` are `G` (for `i = 0`) and `0`. -/
theorem coord_incl (hS : SubringSetup n n₀ R) (G : CyclicPoly R) {i : ℕ} (hi : i < n₀) :
    coord n₀ R (incl n n₀ G) i = if i = 0 then G else 0 := by
  have hx0 : xPow (0 : ZMod n) = 1 := by
    rw [xPow, monomial, AddMonoidAlgebra.one_def]
  have h : incl n n₀ G = ∑ i' ∈ Finset.range n₀,
      xPow (i' : ZMod n) * incl n n₀ (if i' = 0 then G else 0) := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, Nat.cast_zero, hx0, one_mul]
    · intro b _ hb
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, incl_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hS.n₀_pos) h
  rw [h, coord_sum_xPow_mul_incl hS _ hi]

/-- On `ℛ'`, part (b) of `def:Tj` agrees with part (a) (write-up: after `def:Tj`). -/
theorem conjN_incl (hS : SubringSetup n n₀ R) (u : ZMod R) (G : CyclicPoly R) :
    conjN n₀ u (incl n n₀ G) = incl n n₀ (conjR u G) := by
  have hx0 : xPow (0 : ZMod n) = 1 := by
    rw [xPow, monomial, AddMonoidAlgebra.one_def]
  rw [conjN, Finset.sum_eq_single 0]
  · rw [coord_incl hS G hS.n₀_pos]
    simp only [↓reduceIte, Nat.cast_zero, hx0, one_mul]
  · intro b hb hb0
    rw [coord_incl hS G (Finset.mem_range.mp hb), ite_eq_right_iff.mpr fun h ↦ absurd h hb0,
      map_zero, incl_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hS.n₀_pos) h

/-- `T_u` is additive on `ℛ_n` (write-up: after `def:Tj`). -/
theorem conjN_add (u : ZMod R) (E E' : CyclicPoly n) :
    conjN n₀ u (E + E') = conjN n₀ u E + conjN n₀ u E' := by
  unfold conjN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coord_add, map_add, incl_add, mul_add]

/-- `T_u T_{u'} = T_{u u'}` on `ℛ_n` (write-up: after `def:Tj`). -/
theorem conjN_conjN (hS : SubringSetup n n₀ R) (u u' : ZMod R) (E : CyclicPoly n) :
    conjN n₀ u (conjN n₀ u' E) = conjN n₀ (u * u') E := by
  conv_lhs => rw [conjN]
  conv_rhs => rw [conjN]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coord_conjN hS _ _ (Finset.mem_range.mp hi), conjR_conjR]

/-- `T_1` is the identity on `ℛ_n`. -/
theorem conjN_one (hS : SubringSetup n n₀ R) (E : CyclicPoly n) :
    conjN n₀ (1 : ZMod R) E = E := by
  rw [conjN]
  simp only [conjR_one]
  exact sum_xPow_mul_incl_coord hS E

/-- `T_u` is `ℛ'`-semilinear on `ℛ_n`: `T_u(G E) = T_u(G) T_u(E)` for `G ∈ ℛ'`. -/
theorem conjN_incl_mul (hS : SubringSetup n n₀ R) (u : ZMod R) (G : CyclicPoly R)
    (E : CyclicPoly n) :
    conjN n₀ u (incl n n₀ G * E) = incl n n₀ (conjR u G) * conjN n₀ u E := by
  unfold conjN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coord_incl_mul hS, map_mul, incl_mul hS]
  ring

/-! ### `lem:conjugation` -/

/-- **`T_u` preserves the norm** (write-up: `lem:conjugation`, first assertion). -/
theorem l1Norm_conjN (hS : SubringSetup n n₀ R) {u : ZMod R} (hu : IsUnit u)
    (E : CyclicPoly n) : l1Norm (conjN n₀ u E) = l1Norm E := by
  rw [l1Norm_eq_sum_coord hS, l1Norm_eq_sum_coord hS E]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coord_conjN hS _ _ (Finset.mem_range.mp hi), l1Norm_conjR hu]

/-- The residues of the exponents of `T_u E` belong to `supp₀ E`, for every `u` (used in
the proof of `lem:signmultiplier`(d)). -/
theorem supp0_conjN_subset (hS : SubringSetup n n₀ R) (u : ZMod R) (E : CyclicPoly n) :
    supp0 n₀ (conjN n₀ u E) ⊆ supp0 n₀ E := by
  rw [supp0_eq_coord hS, supp0_eq_coord hS]
  apply Finset.image_subset_image
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨hi.1, fun h0 ↦ hi.2 ?_⟩
  rw [coord_conjN hS _ _ hi.1, h0, map_zero]

/-- **`T_u` preserves `supp₀`** (write-up: `lem:conjugation`, second assertion). -/
theorem supp0_conjN (hS : SubringSetup n n₀ R) {u : ZMod R} (hu : IsUnit u)
    (E : CyclicPoly n) : supp0 n₀ (conjN n₀ u E) = supp0 n₀ E := by
  refine (supp0_conjN_subset hS u E).antisymm ?_
  have h : conjN n₀ u⁻¹ (conjN n₀ u E) = E := by
    rw [conjN_conjN hS, ZMod.inv_mul_of_unit u hu, conjN_one hS]
  conv_lhs => rw [← h]
  exact supp0_conjN_subset hS _ _

/-- **`T_u` commutes with collected forms** (write-up: `lem:conjugation`, third
assertion): `(T_u E)° = T_u(E°)`; this holds for every `u`. -/
theorem collected_conjN (hS : SubringSetup n n₀ R) (u : ZMod R) (E : CyclicPoly n) :
    collected n₀ R p (conjN n₀ u E) = conjR u (collected n₀ R p E) := by
  unfold collected
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coord_conjN hS _ _ (Finset.mem_range.mp hi), map_zsmul]

/-- **`T_u` preserves the width** (write-up: `lem:conjugation`, last assertion); this holds
for every `u`. -/
theorem hasWidthLE_conjN (hS : SubringSetup n n₀ R) (u : ZMod R) {k : ℕ} {E : CyclicPoly n}
    (hE : HasWidthLE n₀ k E) : HasWidthLE n₀ k (conjN n₀ u E) := by
  by_cases hk : k < n₀
  · rw [hasWidthLE_iff_coord hS hk] at hE ⊢
    intro i hki hi
    rw [coord_conjN hS _ _ hi, hE i hki hi, map_zero]
  · intro j _
    have : NeZero n₀ := ⟨hS.n₀_pos.ne'⟩
    have := ZMod.val_lt (residue n₀ j)
    omega

/-! ### The coefficients `γ_j` and the combination `∑_j γ_j T_j^{-1}` -/

/-- `(γ₁, γ₂, γ₃, γ₄) = (3, 2, 1, 2)`, the coefficients of the function `f` of
`lem:cosine` (write-up: before `lem:signtest`); `γ_j = 0` for other `j`. -/
def gammaCoeff : ℕ → ℤ
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | _ => 0

/-- `∑_{j=1}^4 γ_j T_j^{-1} H` for `H ∈ ℛ'` (write-up: `lem:signtest`), where
`T_j^{-1} = T_{j^{-1} mod R}`; meaningful when `R` is prime to `6`. -/
noncomputable def gammaSum {R : ℕ} (H : CyclicPoly R) : CyclicPoly R :=
  ∑ j ∈ Finset.Icc 1 4, gammaCoeff j • conjR ((j : ZMod R)⁻¹) H

end DembowskiOstrom.Localization
