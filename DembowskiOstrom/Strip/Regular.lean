module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import DembowskiOstrom.Strip.Characters

@[expose] public section

/-!
# The regular representation on `V = ℤ^R`

Write-up: `strip.tex`, Section "Counting" (`sec:counting`): `def:regular`, `lem:regular`,
`lem:eigenvectors`, `lem:norm`.

Formalisation note.  The free module `V` with basis `(b_ϱ)_{ϱ ∈ R}` is `S.Rep → ℤ`, and the
endomorphism `𝖤 = ∑_g E_g s_g` associated with a shift polynomial `E` with support in `Σ⁺`
is represented by its matrix `S.regularMatrix p E : Matrix S.Rep S.Rep ℤ` in this basis
(column `ϱ` is `𝖤 b_ϱ`): if `ϱ + g = ϱ' + q σ` with `ϱ' ∈ R`, `q ≥ 0`, then `s_g b_ϱ = p^q b_ϱ'`.
The matrix is defined for every `E`, but only meaningful when `ShiftPoly.NonnegSupport E`.
Determinant and characteristic polynomial are Mathlib's `Matrix.det`, `Matrix.charpoly`.
-/

namespace DembowskiOstrom

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-! ### The decomposition `g = ϱ + q σ` (`lem:rho`(c)) -/

/-- `rep(ϱ) = ϱ` for `ϱ ∈ R` (write-up: `lem:rho`(c)). -/
theorem rep_repEmb (ϱ : S.Rep) : S.rep (S.repEmb ϱ) = ϱ :=
  (S.rep_eq_and_quot_eq (q := 0) (by simp)).1

/-- `q(ϱ) = 0` for `ϱ ∈ R` (write-up: `lem:rho`(c)). -/
theorem quot_repEmb (ϱ : S.Rep) : S.quot (S.repEmb ϱ) = 0 :=
  (S.rep_eq_and_quot_eq (ϱ := ϱ) (q := 0) (by simp)).2

/-- Translation by `k σ` does not change `ϱ` and adds `k` to `q` (write-up: `lem:rho`(c)). -/
theorem rep_quot_add_zsmul_sigma (g : Strip S.m) (k : ℤ) :
    S.rep (g + k • S.σ) = S.rep g ∧ S.quot (g + k • S.σ) = S.quot g + k :=
  S.rep_eq_and_quot_eq (by rw [add_zsmul, ← add_assoc, S.repEmb_rep_add_quot_smul])

/-- `ϱ ↦ ϱ'` in `eq:reduce` is a bijection of `R` (write-up: proof of `lem:eigenvectors`):
`rep(ϱ + g) = ϱ'` iff `ϱ = rep(ϱ' - g)`. -/
theorem rep_repEmb_add_eq_iff (g : Strip S.m) (ϱ ϱ' : S.Rep) :
    S.rep (S.repEmb ϱ + g) = ϱ' ↔ ϱ = S.rep (S.repEmb ϱ' - g) := by
  constructor
  · intro h
    have hdec := S.repEmb_rep_add_quot_smul (S.repEmb ϱ + g)
    set q := S.quot (S.repEmb ϱ + g)
    rw [h] at hdec
    have : S.repEmb ϱ' - g = S.repEmb ϱ + (-q) • S.σ := by
      rw [eq_sub_of_add_eq hdec, neg_zsmul]
      abel
    rw [this, (S.rep_quot_add_zsmul_sigma _ _).1, S.rep_repEmb]
  · intro h
    have hdec := S.repEmb_rep_add_quot_smul (S.repEmb ϱ' - g)
    set q := S.quot (S.repEmb ϱ' - g)
    rw [← h] at hdec
    have : S.repEmb ϱ + g = S.repEmb ϱ' + (-q) • S.σ := by
      rw [eq_add_of_sub_eq hdec.symm, neg_zsmul]
      abel
    rw [this, (S.rep_quot_add_zsmul_sigma _ _).1, S.rep_repEmb]

/-- **The endomorphism `𝖤` associated with `E`** (write-up: `def:regular`), as a matrix:
the entry at `(ϱ', ϱ)` is `∑ E_g p^q` over the `g` with `ϱ + g = ϱ' + q σ`. -/
noncomputable def regularMatrix (p : ℕ) (E : ShiftPoly S.m) : Matrix S.Rep S.Rep ℤ :=
  Matrix.of fun ϱ' ϱ => E.coeff.sum fun g c =>
    if S.rep (S.repEmb ϱ + g) = ϱ' then c * (p : ℤ) ^ (S.quot (S.repEmb ϱ + g)).toNat else 0

/-- The matrix of `c S^g`: `s_g b_ϱ = p^q b_ϱ'` (write-up: `def:regular`). -/
theorem regularMatrix_single (p : ℕ) (g : Strip S.m) (c : ℤ) :
    S.regularMatrix p (AddMonoidAlgebra.single g c) = Matrix.of fun ϱ' ϱ =>
      if S.rep (S.repEmb ϱ + g) = ϱ' then c * (p : ℤ) ^ (S.quot (S.repEmb ϱ + g)).toNat
      else 0 := by
  ext ϱ' ϱ
  simp [regularMatrix, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- `0 ↦ 0`. -/
theorem regularMatrix_zero (p : ℕ) : S.regularMatrix p 0 = 0 := by
  ext ϱ' ϱ
  simp [regularMatrix]

/-- **`E ↦ 𝖤` is additive** (write-up: `lem:regular`(a)). -/
theorem regularMatrix_add (p : ℕ) (E E' : ShiftPoly S.m) :
    S.regularMatrix p (E + E') = S.regularMatrix p E + S.regularMatrix p E' := by
  ext ϱ' ϱ
  simp only [regularMatrix, Matrix.of_apply, Matrix.add_apply, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index' (by intros; simp) (by intros; split_ifs <;> ring)]

/-- **`E ↦ 𝖤` is `ℤ`-linear** (write-up: `lem:regular`(a)). -/
theorem regularMatrix_zsmul (p : ℕ) (k : ℤ) (E : ShiftPoly S.m) :
    S.regularMatrix p (k • E) = k • S.regularMatrix p E := by
  induction E using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, regularMatrix_zero, smul_zero]
  | add E E' hE hE' => rw [smul_add, regularMatrix_add, regularMatrix_add, hE, hE', smul_add]
  | single g c =>
    rw [AddMonoidAlgebra.smul_single, regularMatrix_single, regularMatrix_single]
    ext ϱ' ϱ
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- **`1 ↦ 1`** (write-up: `lem:regular`(a), "`s_0` is the identity"). -/
theorem regularMatrix_one (p : ℕ) : S.regularMatrix p 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, regularMatrix_single]
  ext ϱ' ϱ
  simp only [Matrix.of_apply, add_zero, S.rep_repEmb, S.quot_repEmb, Int.toNat_zero, pow_zero,
    mul_one, Matrix.one_apply]
  by_cases h : ϱ = ϱ'
  · simp [h]
  · simp [h, Ne.symm h]

/-- **`s_g s_{g'} = s_{g+g'}`** for `g, g' ∈ Σ⁺` (write-up: proof of `lem:regular`(a)). -/
theorem regularMatrix_single_mul_single (p : ℕ) {g g' : Strip S.m} (hg : 0 ≤ g.1)
    (hg' : 0 ≤ g'.1) (c c' : ℤ) :
    S.regularMatrix p (AddMonoidAlgebra.single g c * AddMonoidAlgebra.single g' c') =
      S.regularMatrix p (AddMonoidAlgebra.single g c) *
        S.regularMatrix p (AddMonoidAlgebra.single g' c') := by
  classical
  rw [AddMonoidAlgebra.single_mul_single, regularMatrix_single, regularMatrix_single,
    regularMatrix_single]
  ext ϱ'' ϱ
  simp only [Matrix.of_apply, Matrix.mul_apply]
  set ϱ₁ := S.rep (S.repEmb ϱ + g') with hϱ₁
  rw [Finset.sum_eq_single ϱ₁]
  · have hdec := S.repEmb_rep_add_quot_smul (S.repEmb ϱ + g')
    have hq₁ : 0 ≤ S.quot (S.repEmb ϱ + g') := by
      rw [S.quot_nonneg_iff]
      simp only [Prod.fst_add, repEmb]
      positivity
    have hq₂ : 0 ≤ S.quot (S.repEmb ϱ₁ + g) := by
      rw [S.quot_nonneg_iff]
      simp only [Prod.fst_add, repEmb]
      positivity
    have hsum : S.repEmb ϱ + (g + g') = (S.repEmb ϱ₁ + g) + S.quot (S.repEmb ϱ + g') • S.σ := by
      rw [← hϱ₁] at hdec
      rw [show S.repEmb ϱ₁ + g + S.quot (S.repEmb ϱ + g') • S.σ =
        (S.repEmb ϱ₁ + S.quot (S.repEmb ϱ + g') • S.σ) + g by abel, hdec]
      abel
    obtain ⟨hr, hq⟩ := S.rep_quot_add_zsmul_sigma (S.repEmb ϱ₁ + g) (S.quot (S.repEmb ϱ + g'))
    rw [hsum, hr, hq, Int.toNat_add hq₂ hq₁, pow_add]
    simp only [ite_true]
    split_ifs <;> ring
  · intro ϱ' _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`E ↦ 𝖤` is multiplicative on shift polynomials with support in `Σ⁺`** (write-up:
`lem:regular`(a), from `s_{g'} s_g = s_{g+g'}`). -/
theorem regularMatrix_mul (p : ℕ) {E E' : ShiftPoly S.m} (hE : ShiftPoly.NonnegSupport E)
    (hE' : ShiftPoly.NonnegSupport E') :
    S.regularMatrix p (E * E') = S.regularMatrix p E * S.regularMatrix p E' := by
  classical
  let Mh : ShiftPoly S.m →+ Matrix S.Rep S.Rep ℤ :=
    AddMonoidHom.mk' (S.regularMatrix p) (S.regularMatrix_add p)
  have hMh : ∀ F, Mh F = S.regularMatrix p F := fun _ => rfl
  have hE0 : E = ∑ g ∈ E.coeff.support, AddMonoidAlgebra.single g (E.coeff g) :=
    (AddMonoidAlgebra.sum_coeff_single E).symm
  have hE'0 : E' = ∑ g ∈ E'.coeff.support, AddMonoidAlgebra.single g (E'.coeff g) :=
    (AddMonoidAlgebra.sum_coeff_single E').symm
  calc S.regularMatrix p (E * E')
      = Mh ((∑ g ∈ E.coeff.support, AddMonoidAlgebra.single g (E.coeff g)) *
          (∑ g' ∈ E'.coeff.support, AddMonoidAlgebra.single g' (E'.coeff g'))) := by
        rw [← hE0, ← hE'0]
        rfl
    _ = ∑ g ∈ E.coeff.support, ∑ g' ∈ E'.coeff.support,
          Mh (AddMonoidAlgebra.single g (E.coeff g) * AddMonoidAlgebra.single g' (E'.coeff g')) := by
        rw [Finset.sum_mul_sum, map_sum]
        simp_rw [map_sum]
    _ = ∑ g ∈ E.coeff.support, ∑ g' ∈ E'.coeff.support,
          Mh (AddMonoidAlgebra.single g (E.coeff g)) *
            Mh (AddMonoidAlgebra.single g' (E'.coeff g')) := by
        refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun g' hg' => ?_
        simp only [hMh]
        exact S.regularMatrix_single_mul_single p (hE g hg) (hE' g' hg') _ _
    _ = Mh (∑ g ∈ E.coeff.support, AddMonoidAlgebra.single g (E.coeff g)) *
          Mh (∑ g' ∈ E'.coeff.support, AddMonoidAlgebra.single g' (E'.coeff g')) := by
        rw [map_sum, map_sum, Finset.sum_mul_sum]
    _ = S.regularMatrix p E * S.regularMatrix p E' := by
        rw [← hE0, ← hE'0]
        rfl

/-- **`𝖤 = 0` implies `E = 0` on `𝐇`** (write-up: `lem:regular`(b)).  (Used in
smallradical.tex, `lem:allpairs`.) -/
theorem act_eq_zero_of_regularMatrix_eq_zero {p : ℕ} (_hp : p.Prime) {E : ShiftPoly S.m}
    (hE : ShiftPoly.NonnegSupport E) (h0 : S.regularMatrix p E = 0)
    {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p) : ShiftPoly.act E x = 0 := by
  classical
  have : NeZero S.e := ⟨S.e_pos.ne'⟩
  let ϱ0 : S.Rep := (0, 0)
  have hrep0 : S.repEmb ϱ0 = 0 := by
    simp [repEmb, ϱ0]
  -- the column of `𝖤` at `b_0` vanishes
  have hcol : ∀ ϱ, (∑ g ∈ E.coeff.support,
      if S.rep g = ϱ then E.coeff g * (p : ℤ) ^ (S.quot g).toNat else 0) = 0 := by
    intro ϱ
    have := congrFun (congrFun h0 ϱ) ϱ0
    simpa [regularMatrix, hrep0, Finsupp.sum] using this
  -- `S^g x = p^{q_g} S^{ϱ_g} x` on `𝐇`
  have hshift : ∀ g ∈ E.coeff.support,
      shift g x = (p ^ (S.quot g).toNat : ℕ) • shift (S.repEmb (S.rep g)) x := by
    intro g hg
    have hq : 0 ≤ S.quot g := (S.quot_nonneg_iff g).2 (hE g hg)
    have hdec := S.repEmb_rep_add_quot_smul g
    funext y
    simp only [shift, Pi.smul_apply]
    rw [pow_nsmul_apply_of_mem_configurations hx]
    congr 1
    conv_lhs => rw [← hdec]
    rw [← natCast_zsmul, Int.toNat_of_nonneg hq]
    abel
  rw [ShiftPoly.act, Finsupp.sum, Finset.sum_congr rfl (fun g hg => by rw [hshift g hg]),
    ← Finset.sum_fiberwise (s := E.coeff.support) (g := S.rep)]
  refine Finset.sum_eq_zero fun ϱ _ => ?_
  rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.1 hg).2])]
  have hterm : ∀ g ∈ E.coeff.support.filter (fun g => S.rep g = ϱ),
      E.coeff g • ((p ^ (S.quot g).toNat : ℕ) • shift (S.repEmb ϱ) x) =
        (E.coeff g * (p : ℤ) ^ (S.quot g).toNat) • shift (S.repEmb ϱ) x := by
    intro g _
    rw [← natCast_zsmul, smul_smul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_filter, hcol ϱ, zero_smul]

/-- **`𝖤 = 0` implies `E(p) = 0`** (write-up: `lem:regular`(b); uses
`lem:shiftpol`(b)).  (Used in smallradical.tex, `lem:allpairs`.) -/
theorem shiftValue_eq_zero_of_regularMatrix_eq_zero {p : ℕ} (hp : p.Prime) {E : ShiftPoly S.m}
    (hE : ShiftPoly.NonnegSupport E) (h0 : S.regularMatrix p E = 0) :
    S.shiftValue p E = 0 :=
  S.shiftValue_eq_zero_of_act_eq_zero hp fun _ hx =>
    S.act_eq_zero_of_regularMatrix_eq_zero hp hE h0 hx

/-- The vector `v_{ϑ,ζ} = ∑_ϱ χ_{ϑ,ζ}(S^ϱ)^{-1} b_ϱ ∈ V ⊗ ℂ` (write-up: `lem:eigenvectors`). -/
noncomputable def eigenvector (ω : ℂ × ℂ) : S.Rep → ℂ :=
  fun ϱ => (ShiftPoly.chi ω (ShiftPoly.ofShift (S.repEmb ϱ)))⁻¹

/-- `χ_{ϑ,ζ}(S^g) ≠ 0` for `(ϑ, ζ) ∈ Ω`. -/
theorem chi_ofShift_ne_zero {p : ℕ} (hp : p.Prime) {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p)
    (g : Strip S.m) : ShiftPoly.chi ω (ShiftPoly.ofShift g) ≠ 0 := by
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  have hϑ0 := S.fst_ne_zero_of_mem_pairs hp hω
  have hζ0 : ω.2 ≠ 0 := fun h => by
    rw [h, zero_pow S.m_pos.ne'] at hζ
    exact zero_ne_one hζ
  rw [ShiftPoly.ofShift, ShiftPoly.chi_single, Int.cast_one, one_mul]
  exact mul_ne_zero (zpow_ne_zero _ hϑ0) (pow_ne_zero _ hζ0)

/-- `χ_{ϑ,ζ}(S^{a+b}) = χ_{ϑ,ζ}(S^a) χ_{ϑ,ζ}(S^b)` for `(ϑ, ζ) ∈ Ω`. -/
theorem chi_ofShift_add {p : ℕ} (hp : p.Prime) {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p)
    (a b : Strip S.m) :
    ShiftPoly.chi ω (ShiftPoly.ofShift (a + b)) =
      ShiftPoly.chi ω (ShiftPoly.ofShift a) * ShiftPoly.chi ω (ShiftPoly.ofShift b) := by
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  rw [← ShiftPoly.chi_mul hζ (S.fst_ne_zero_of_mem_pairs hp hω), ShiftPoly.ofShift,
    ShiftPoly.ofShift, ShiftPoly.ofShift, AddMonoidAlgebra.single_mul_single, one_mul]

/-- `χ_{ϑ,ζ}(S^{kσ}) = p^k` for `(ϑ, ζ) ∈ Ω` and `k ≥ 0` (write-up: after `def:pairs`). -/
theorem chi_ofShift_nsmul_sigma {p : ℕ} (hp : p.Prime) {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p)
    (k : ℕ) : ShiftPoly.chi ω (ShiftPoly.ofShift ((k : ℤ) • S.σ)) = (p : ℂ) ^ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul, ShiftPoly.ofShift, ← AddMonoidAlgebra.one_def,
      ShiftPoly.chi_one, pow_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_zsmul, one_zsmul, S.chi_ofShift_add hp hω, ih, S.chi_sigma hω,
      pow_succ]

/-- **Eigenvectors** (write-up: `lem:eigenvectors`): for `(ϑ, ζ) ∈ Ω` and `E` with
support in `Σ⁺`, `𝖤 v_{ϑ,ζ} = χ_{ϑ,ζ}(E) v_{ϑ,ζ}`.  (Used in smallradical.tex,
`lem:allpairs`.) -/
theorem regularMatrix_mulVec_eigenvector {p : ℕ} (hp : p.Prime) {ω : ℂ × ℂ}
    (hω : ω ∈ S.pairs p) {E : ShiftPoly S.m} (hE : ShiftPoly.NonnegSupport E) :
    ((S.regularMatrix p E).map (Int.cast : ℤ → ℂ)).mulVec (S.eigenvector ω) =
      ShiftPoly.chi ω E • S.eigenvector ω := by
  classical
  set χs : Strip S.m → ℂ := fun g => ShiftPoly.chi ω (ShiftPoly.ofShift g) with hχs
  -- the contribution of one `g ∈ Σ⁺`
  have hg_id : ∀ g : Strip S.m, 0 ≤ g.1 → ∀ (c : ℤ) (ϱ' : S.Rep),
      ∑ ϱ : S.Rep, (((if S.rep (S.repEmb ϱ + g) = ϱ' then
          c * (p : ℤ) ^ (S.quot (S.repEmb ϱ + g)).toNat else 0 : ℤ) : ℂ) *
          (χs (S.repEmb ϱ))⁻¹) = (c : ℂ) * χs g * (χs (S.repEmb ϱ'))⁻¹ := by
    intro g hg c ϱ'
    set ϱ₀ := S.rep (S.repEmb ϱ' - g) with hϱ₀
    rw [Finset.sum_eq_single ϱ₀]
    · have hr : S.rep (S.repEmb ϱ₀ + g) = ϱ' := (S.rep_repEmb_add_eq_iff g ϱ₀ ϱ').2 rfl
      have hq : 0 ≤ S.quot (S.repEmb ϱ₀ + g) := by
        rw [S.quot_nonneg_iff]
        simp only [Prod.fst_add, repEmb]
        positivity
      have hdec := S.repEmb_rep_add_quot_smul (S.repEmb ϱ₀ + g)
      set k := (S.quot (S.repEmb ϱ₀ + g)).toNat with hk
      rw [hr, ← Int.toNat_of_nonneg hq, ← hk] at hdec
      have hrel : χs (S.repEmb ϱ₀) * χs g = χs (S.repEmb ϱ') * (p : ℂ) ^ k := by
        simp only [hχs]
        rw [← S.chi_ofShift_add hp hω, ← hdec, S.chi_ofShift_add hp hω,
          S.chi_ofShift_nsmul_sigma hp hω]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      have h0 : χs (S.repEmb ϱ₀) ≠ 0 := S.chi_ofShift_ne_zero hp hω (S.repEmb ϱ₀)
      have h1 : χs (S.repEmb ϱ') ≠ 0 := S.chi_ofShift_ne_zero hp hω (S.repEmb ϱ')
      have hχg : χs g = χs (S.repEmb ϱ') * (p : ℂ) ^ k / χs (S.repEmb ϱ₀) := by
        rw [eq_div_iff h0, mul_comm]
        exact hrel
      push_cast
      rw [hχg]
      field_simp
    · intro ϱ _ hne
      have : S.rep (S.repEmb ϱ + g) ≠ ϱ' := fun h => hne ((S.rep_repEmb_add_eq_iff g ϱ ϱ').1 h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  funext ϱ'
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, regularMatrix, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, eigenvector, Finsupp.sum, Int.cast_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ShiftPoly.chi, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hg_id g (hE g hg)]
  simp only [hχs, ShiftPoly.ofShift, ShiftPoly.chi_single, Int.cast_one, one_mul]
  ring

/-- **The eigenvectors form a basis** (write-up: `lem:eigenvectors`): the `e m`
vectors `v_{ϑ,ζ}`, `(ϑ, ζ) ∈ Ω`, are linearly independent (and `|Ω| = e m = rank V`, see
`card_pairs`).  (Used in smallradical.tex, `lem:allpairs`.) -/
theorem linearIndependent_eigenvector {p : ℕ} (hp : p.Prime) :
    LinearIndependent ℂ (fun ω : S.pairs p => S.eigenvector (ω : ℂ × ℂ)) := by
  classical
  -- `E = S^{(1,0)} + N S^{(0,1)}` has the eigenvalues `ϑ + N ζ`, distinct for suitable `N`
  set T : Finset ℂ := ((S.pairs p) ×ˢ (S.pairs p)).image
    fun ωω => (ωω.1.1 - ωω.2.1) / (ωω.2.2 - ωω.1.2) with hT
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset
    (T.preimage (Nat.cast : ℕ → ℂ) (fun _ _ _ _ h => Nat.cast_injective h))
  have hN' : (N : ℂ) ∉ T := fun h => hN (Finset.mem_preimage.2 h)
  set E : ShiftPoly S.m := ShiftPoly.ofShift ((1 : ℤ), (0 : ZMod S.m)) +
    (N : ℤ) • ShiftPoly.ofShift ((0 : ℤ), (1 : ZMod S.m)) with hEdef
  have hsingle : ∀ g : Strip S.m, 0 ≤ g.1 → ShiftPoly.NonnegSupport (ShiftPoly.ofShift g) := by
    intro g hg g' hg'
    rw [ShiftPoly.ofShift, AddMonoidAlgebra.coeff_single] at hg'
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]
    exact hg
  have hE : ShiftPoly.NonnegSupport E :=
    (hsingle _ zero_le_one).add ((hsingle _ le_rfl).zsmul _)
  have hχE : ∀ ω ∈ S.pairs p, ShiftPoly.chi ω E = ω.1 + N * ω.2 := by
    intro ω hω
    obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
    rw [hEdef, ShiftPoly.chi_add, ShiftPoly.chi_zsmul, ShiftPoly.ofShift, ShiftPoly.ofShift,
      ShiftPoly.chi_single, ShiftPoly.chi_single,
      ShiftPoly.pow_val_eq_zpow hζ (v := (1 : ZMod S.m)) (k := 1) (by simp)]
    simp
  have hinj : Function.Injective fun ω : S.pairs p => ShiftPoly.chi (ω : ℂ × ℂ) E := by
    rintro ⟨ω, hω⟩ ⟨ω', hω'⟩ h
    simp only at h
    rw [hχE ω hω, hχE ω' hω'] at h
    apply Subtype.ext
    by_cases hζ : ω.2 = ω'.2
    · have hϑ : ω.1 = ω'.1 := by
        rw [hζ] at h
        linear_combination h
      exact Prod.ext hϑ hζ
    · exfalso
      apply hN'
      rw [hT, Finset.mem_image]
      refine ⟨(ω, ω'), Finset.mem_product.2 ⟨hω, hω'⟩, ?_⟩
      have hne : ω'.2 - ω.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hζ)
      simp only
      rw [div_eq_iff hne]
      linear_combination h
  refine Module.End.eigenvectors_linearIndependent'
    (Matrix.toLin' ((S.regularMatrix p E).map (Int.cast : ℤ → ℂ))) _ hinj _ fun ω => ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  refine ⟨S.regularMatrix_mulVec_eigenvector hp ω.2 hE, ?_⟩
  intro h0
  have := congrFun h0 (S.rep 0)
  simp only [eigenvector, Pi.zero_apply, inv_eq_zero] at this
  exact S.chi_ofShift_ne_zero hp ω.2 _ this

/-- **`det 𝖤 = ∏_{Ω} χ_{ϑ,ζ}(E)`** (write-up: `lem:eigenvectors`). -/
theorem det_regularMatrix {p : ℕ} (hp : p.Prime) {E : ShiftPoly S.m}
    (hE : ShiftPoly.NonnegSupport E) :
    ((S.regularMatrix p E).det : ℂ) = ∏ ω ∈ S.pairs p, ShiftPoly.chi ω E := by
  classical
  have hcard : Fintype.card S.Rep = Fintype.card (S.pairs p) := by
    rw [Fintype.card_coe, S.card_pairs hp, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let eqv : S.Rep ≃ S.pairs p := Fintype.equivOfCardEq hcard
  let P : Matrix S.Rep S.Rep ℂ := Matrix.of fun ϱ ϱ' => S.eigenvector (eqv ϱ' : ℂ × ℂ) ϱ
  have hPcol : P.col = fun ϱ' => S.eigenvector (eqv ϱ' : ℂ × ℂ) := by
    ext ϱ' ϱ
    rfl
  have hPunit : IsUnit P := by
    rw [← Matrix.linearIndependent_col_iff_isUnit, hPcol]
    exact (S.linearIndependent_eigenvector hp).comp eqv eqv.injective
  have hPdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).1 hPunit).ne_zero
  set M' := (S.regularMatrix p E).map (Int.cast : ℤ → ℂ) with hM'def
  have hMP : M' * P = P * Matrix.diagonal fun ϱ' => ShiftPoly.chi (eqv ϱ' : ℂ × ℂ) E := by
    ext ϱ ϱ'
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (S.regularMatrix_mulVec_eigenvector hp (eqv ϱ').2 hE) ϱ
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [P, Matrix.of_apply]
    rw [this, mul_comm]
  have hdet := congrArg Matrix.det hMP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm P.det] at hdet
  have hM' : M'.det = ((S.regularMatrix p E).det : ℂ) :=
    ((Int.castRingHom ℂ).map_det (S.regularMatrix p E)).symm
  rw [← hM', mul_right_cancel₀ hPdet hdet,
    Equiv.prod_comp eqv (fun ω : S.pairs p => ShiftPoly.chi (ω : ℂ × ℂ) E)]
  exact Finset.prod_coe_sort (S.pairs p) (fun ω => ShiftPoly.chi ω E)

/-- **The norm `c = ∏_Ω χ(F)` and an inverse up to `c`** (write-up: `lem:norm`).  For `F` with
support in `Σ⁺`, `c = det 𝖥 = ∏_Ω χ_{ϑ,ζ}(F)` is an integer (see `det_regularMatrix`), and there
is a shift polynomial `F'` (with support in `Σ⁺`) such that `F' F x = c x` for all `x ∈ 𝐇` and
`F'(p) F(p) = c` in `ℤ/N_nℤ`.  The proof uses Cayley–Hamilton
(`Matrix.aeval_self_charpoly`) and `lem:regular`. -/
theorem exists_mul_eq_det {p : ℕ} (hp : p.Prime) {F : ShiftPoly S.m}
    (hF : ShiftPoly.NonnegSupport F) :
    ∃ F' : ShiftPoly S.m, ShiftPoly.NonnegSupport F' ∧
      (∀ x ∈ S.configs p, ShiftPoly.act (F' * F) x = (S.regularMatrix p F).det • x) ∧
      S.shiftValue p F' * S.shiftValue p F = ((S.regularMatrix p F).det : ZMod (p ^ n - 1)) := by
  classical
  set M := S.regularMatrix p F with hMdef
  set P := M.charpoly with hPdef
  set N := Fintype.card S.Rep with hNdef
  have hpow : ∀ k : ℕ, ShiftPoly.NonnegSupport (F ^ k) ∧ S.regularMatrix p (F ^ k) = M ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [pow_zero]
        exact ShiftPoly.nonnegSupport_one
      · rw [pow_zero, pow_zero, regularMatrix_one]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ]
        exact ih.1.mul hF
      · rw [pow_succ, pow_succ, S.regularMatrix_mul p ih.1 hF, ih.2]
  let Mh : ShiftPoly S.m →+ Matrix S.Rep S.Rep ℤ :=
    AddMonoidHom.mk' (S.regularMatrix p) (S.regularMatrix_add p)
  have haeval : ∀ Q : Polynomial ℤ, ShiftPoly.NonnegSupport (Polynomial.aeval F Q) ∧
      S.regularMatrix p (Polynomial.aeval F Q) = Polynomial.aeval M Q := by
    intro Q
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
    constructor
    · refine Finset.sum_induction _ ShiftPoly.NonnegSupport (fun a b ha hb => ha.add hb) ?_
        fun i _ => (hpow i).1.zsmul _
      intro g hg
      simp at hg
    · change Mh _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show S.regularMatrix p (Q.coeff i • F ^ i) = Q.coeff i • M ^ i
      rw [regularMatrix_zsmul, (hpow i).2]
  set F' : ShiftPoly S.m := (-(-1 : ℤ) ^ N) • Polynomial.aeval F (Polynomial.divX P) with hF'def
  have h1 : Polynomial.aeval F P =
      Polynomial.aeval F (Polynomial.divX P) * F + P.coeff 0 • (1 : ShiftPoly S.m) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add P]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hE : F' * F - M.det • (1 : ShiftPoly S.m) = (-(-1 : ℤ) ^ N) • Polynomial.aeval F P := by
    have h2 : Polynomial.aeval F (Polynomial.divX P) * F =
        Polynomial.aeval F P - P.coeff 0 • (1 : ShiftPoly S.m) := eq_sub_of_add_eq h1.symm
    rw [hF'def, smul_mul_assoc, h2, smul_sub, smul_smul, Matrix.det_eq_sign_charpoly_coeff,
      ← hPdef, ← hNdef]
    rw [sub_sub, ← add_smul]
    ring
  have hEM : S.regularMatrix p (F' * F - M.det • (1 : ShiftPoly S.m)) = 0 := by
    rw [hE, regularMatrix_zsmul, (haeval P).2, hPdef, Matrix.aeval_self_charpoly, smul_zero]
  have hEnn : ShiftPoly.NonnegSupport (F' * F - M.det • (1 : ShiftPoly S.m)) := by
    rw [hE]
    exact (haeval P).1.zsmul _
  have hF'nn : ShiftPoly.NonnegSupport F' := (haeval _).1.zsmul _
  refine ⟨F', hF'nn, fun x hx => ?_, ?_⟩
  · have h0 := S.act_eq_zero_of_regularMatrix_eq_zero hp hEnn hEM hx
    rw [sub_eq_add_neg, ShiftPoly.act_add, ← neg_smul, ShiftPoly.act_zsmul, ShiftPoly.act_one,
      neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
    exact h0
  · have h0 := S.shiftValue_eq_zero_of_regularMatrix_eq_zero hp hEnn hEM
    rw [sub_eq_add_neg, S.shiftValue_add, ← neg_smul, S.shiftValue_zsmul, S.shiftValue_one hp,
      mul_one, S.shiftValue_mul hp, Int.cast_neg, ← sub_eq_add_neg, sub_eq_zero] at h0
    exact h0

end StripDatum

end DembowskiOstrom
