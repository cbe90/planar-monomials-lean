module

public import DembowskiOstrom.Lifting.GraphProperty

@[expose] public section

/-!
# The random elements of the proof of `lem:thetabound`

Write-up: `lifting.tex`, Section "The integral circulant", definition of `θ_j`, `Θ`, and
the steps "A random element" and "Sums of independent copies" of the proof of
`lem:thetabound` (`eq:mbounds`, `eq:zetasmall`, `eq:fourierprod`, `eq:firstcoefficient`).

* `centredRep ξ ∈ [-1/2, 1/2)` is the representative of `ξ ∈ ℝ/ℤ`;
* `liftingTheta p σ U j = θ_j`, the representative of `F(u^{(j)})_0` with `F = graphFun U`;
* `liftingThetaSq p σ U = Θ = ∑_j θ_j²`;
* `thetaMultiplier Θ = m = max {1, ⌊1/(2√Θ)⌋}`;
* `thetaRandomElement p σ U m k` is the distribution of `(z^{[k]}, F(z^{[k]}))`, where
  `z^{[k]} = ζ_{(1)} + ⋯ + ζ_{(k)}` is a sum of `k` independent copies of
  `ζ = ∑_j m (B_j - B'_j) u^{(j)}`.  It is realised directly as the image of the uniform
  distribution of `(B_{l,j}, B'_{l,j})_{l < k, j ∈ G}` under
  `B ↦ Λ(m ∑_l (B_{l,·} - B'_{l,·}))` (by `lem:units`(b) and `lem:reading`(b) this is the
  sum of the `k` copies).  For `k = 1` this is `(ζ, F(ζ))`.

The bound itself is in `ThetaBound.lean`.
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- The representative in `[-1/2, 1/2)` of a point of `ℝ/ℤ`. -/
noncomputable def centredRep (ξ : UnitAddCircle) : ℝ :=
  frac (ξ + ((1 / 2 : ℝ) : UnitAddCircle)) - 1 / 2

/-- `centredRep ξ ∈ [-1/2, 1/2)` represents `ξ`, and `|centredRep ξ| = ‖ξ‖`. -/
theorem centredRep_spec (ξ : UnitAddCircle) :
    -(1 / 2) ≤ centredRep ξ ∧ centredRep ξ < 1 / 2 ∧
      ((centredRep ξ : ℝ) : UnitAddCircle) = ξ ∧ |centredRep ξ| = ‖ξ‖ := by
  have h0 := frac_nonneg (ξ + ((1 / 2 : ℝ) : UnitAddCircle))
  have h1 := frac_lt_one (ξ + ((1 / 2 : ℝ) : UnitAddCircle))
  have hcoe : ((centredRep ξ : ℝ) : UnitAddCircle) = ξ := by
    unfold centredRep
    rw [AddCircle.coe_sub, coe_frac, add_sub_cancel_right]
  refine ⟨by unfold centredRep; linarith, by unfold centredRep; linarith, hcoe, ?_⟩
  conv_rhs => rw [← hcoe]
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr]
  rw [abs_one, abs_le]
  unfold centredRep
  constructor <;> linarith

section Defs

variable {G : Type*} [AddCommGroup G]

/-- `θ_j`: the real number in `[-1/2, 1/2)` representing `F(u^{(j)})_0`, where `F` is the
homomorphism of `prop:graphprop` (here `graphFun U`) and `u^{(j)}` is the elementary
configuration (write-up: Section "The integral circulant"). -/
noncomputable def liftingTheta (p : ℕ) (σ : G) (U : AddSubgroup (FamilyPair G)) (j : G) : ℝ :=
  centredRep (graphFun (U : Set (FamilyPair G)) (elementaryConfig p σ j) 0)

/-- `Θ = ∑_j θ_j²` (write-up: Section "The integral circulant"). -/
noncomputable def liftingThetaSq [Fintype G] (p : ℕ) (σ : G) (U : AddSubgroup (FamilyPair G)) :
    ℝ :=
  ∑ j, liftingTheta p σ U j ^ 2

/-- `m = max {1, ⌊1/(2√Θ)⌋}` (write-up: proof of `lem:thetabound`). -/
noncomputable def thetaMultiplier (Θ : ℝ) : ℕ :=
  max 1 ⌊1 / (2 * Real.sqrt Θ)⌋₊

/-- The integer family `m ∑_{l < k} (B_{l,j} - B'_{l,j})`, `j ∈ G`, for
`B : Fin k → G → Bool × Bool` (`B l j = (B_{l,j}, B'_{l,j})`). -/
def thetaFamily (m k : ℕ) (B : Fin k → G → Bool × Bool) : G → ℤ :=
  fun j => (m : ℤ) * ∑ l, (((B l j).1.toNat : ℤ) - (B l j).2.toNat)

/-- The distribution of `(z^{[k]}, F(z^{[k]}))`, `z^{[k]} = Λ(m ∑_{l<k} (B_l - B'_l))`, with
all `B_{l,j}, B'_{l,j}` independent and uniform on `{0, 1}` (write-up: proof of
`lem:thetabound`, steps "A random element" (`k = 1`) and "Sums of independent copies"). -/
noncomputable def thetaRandomElement [Finite G] (p : ℕ) (σ : G) (U : AddSubgroup (FamilyPair G))
    (m k : ℕ) : ProbabilityMeasure (FamilyPair G) :=
  ProbabilityMeasure.map
    ⟨ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → G → Bool × Bool)), inferInstance⟩
    fun B => (value p σ (thetaFamily m k B),
      graphFun (U : Set (FamilyPair G)) (value p σ (thetaFamily m k B)))

end Defs

/-- **Properties of `m`** (write-up: proof of `lem:thetabound`, `eq:mbounds`).  If
`|θ_j| ≤ 1/2` for all `j`, `Θ = ∑ θ_j² > 0` and `p ≥ 2`, then `m = thetaMultiplier Θ`
satisfies `m/(p-1) ≤ 1/(p-1) + 1/(p√Θ)`, `m² Θ ≥ 1/16` and `|m θ_j| ≤ 1/2`. -/
theorem thetaMultiplier_spec {G : Type*} [Fintype G] (θ : G → ℝ) (hθ : ∀ j, |θ j| ≤ 1 / 2)
    (hΘ : 0 < ∑ j, θ j ^ 2) {p : ℕ} (hp : 2 ≤ p) :
    (thetaMultiplier (∑ j, θ j ^ 2) : ℝ) / (p - 1) ≤
        1 / (p - 1) + 1 / (p * Real.sqrt (∑ j, θ j ^ 2)) ∧
      1 / 16 ≤ (thetaMultiplier (∑ j, θ j ^ 2) : ℝ) ^ 2 * ∑ j, θ j ^ 2 ∧
      ∀ j, |(thetaMultiplier (∑ j, θ j ^ 2) : ℝ) * θ j| ≤ 1 / 2 := by
  set Θ := ∑ j, θ j ^ 2 with hΘdef
  set s := Real.sqrt Θ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hΘ
  have hss : s * s = Θ := Real.mul_self_sqrt hΘ.le
  set x : ℝ := 1 / (2 * s) with hx
  have hx0 : 0 < x := by positivity
  set m := thetaMultiplier Θ with hm
  have hmdef : m = max 1 ⌊x⌋₊ := rfl
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  -- `m ≤ 1 + x` and `x / 2 ≤ m`
  have hfl := Nat.floor_le hx0.le
  have hfl' := Nat.lt_floor_add_one x
  have hm_le : (m : ℝ) ≤ 1 + x := by
    rw [hmdef]; push_cast
    exact max_le (by linarith) (by linarith)
  have hm_ge : x / 2 ≤ (m : ℝ) := by
    rw [hmdef]; push_cast
    by_cases h1 : (1 : ℝ) ≤ ⌊x⌋₊
    · exact le_max_of_le_right (by linarith)
    · push Not at h1
      exact le_max_of_le_left (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- `m/(p-1) ≤ 1/(p-1) + 1/(p √Θ)`
    have hp1 : (0 : ℝ) < p - 1 := by linarith
    rw [div_le_iff₀ hp1, add_mul, show 1 / ((p : ℝ) - 1) * (p - 1) = 1 by field_simp]
    have : x ≤ 1 / (p * s) * (p - 1) := by
      rw [hx, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · -- `m² Θ ≥ 1/16`
    have hxs : x * s = 1 / 2 := by rw [hx]; field_simp
    have : (x / 2) ^ 2 * Θ ≤ (m : ℝ) ^ 2 * Θ := by
      gcongr
    have hval : (x / 2) ^ 2 * Θ = 1 / 16 := by
      rw [← hss]
      have : (x / 2) ^ 2 * (s * s) = (x * s) ^ 2 / 4 := by ring
      rw [this, hxs]; norm_num
    linarith
  · -- `|m θ_j| ≤ 1/2`
    intro j
    have hθs : |θ j| ≤ s := Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (θ i))
      (Finset.mem_univ j))
    rw [abs_mul, Nat.abs_cast]
    rcases le_total ⌊x⌋₊ 1 with h | h
    · have : m = 1 := by rw [hmdef]; exact max_eq_left h
      rw [this]; simpa using hθ j
    · have : m = ⌊x⌋₊ := by rw [hmdef]; exact max_eq_right h
      rw [this]
      calc (⌊x⌋₊ : ℝ) * |θ j| ≤ x * s := mul_le_mul hfl hθs (abs_nonneg _) hx0.le
        _ = 1 / 2 := by rw [hx]; field_simp

/-- **The first Fourier coefficient is small** (write-up: proof of `lem:thetabound`,
`eq:firstcoefficient`).  If `|m θ_j| ≤ 1/2` for all `j` and `m² ∑ θ_j² ≥ 1/16`, then
`∏_j cos²(π m θ_j) ≤ e^{-1/4}` (using `sin(π|ξ|) ≥ 2|ξ|` for `|ξ| ≤ 1/2`). -/
theorem prod_cos_sq_le_exp {G : Type*} [Fintype G] (θ : G → ℝ) (m : ℕ)
    (h1 : ∀ j, |(m : ℝ) * θ j| ≤ 1 / 2) (h2 : 1 / 16 ≤ (m : ℝ) ^ 2 * ∑ j, θ j ^ 2) :
    ∏ j, Real.cos (Real.pi * m * θ j) ^ 2 ≤ Real.exp (-(1 / 4)) := by
  have hfac : ∀ j, Real.cos (Real.pi * m * θ j) ^ 2 ≤ Real.exp (-(4 * ((m : ℝ) * θ j) ^ 2)) := by
    intro j
    set y := (m : ℝ) * θ j with hy
    have hya : |y| ≤ 1 / 2 := h1 j
    have hsin : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
      have hπ := Real.pi_pos
      have hle := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith [abs_nonneg y])
      have : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
      rw [this] at hle
      have habs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [abs_of_nonneg hy0])
        · rw [abs_of_nonpos hy0, show Real.pi * y = -(Real.pi * -y) by ring, Real.sin_neg,
            abs_neg, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [abs_of_nonpos hy0])
      linarith
    have hcos : Real.cos (Real.pi * m * θ j) ^ 2 = 1 - Real.sin (Real.pi * y) ^ 2 := by
      rw [hy, ← mul_assoc]; linarith [Real.sin_sq_add_cos_sq (Real.pi * m * θ j)]
    rw [hcos]
    have : 4 * y ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hsin
      rw [abs_mul_abs_self] at this
      have hy2 : |y| * |y| = y ^ 2 := by rw [abs_mul_abs_self, sq]
      nlinarith [hy2]
    have := Real.add_one_le_exp (-(4 * y ^ 2))
    linarith
  calc ∏ j, Real.cos (Real.pi * m * θ j) ^ 2
      ≤ ∏ j, Real.exp (-(4 * ((m : ℝ) * θ j) ^ 2)) :=
        Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) (fun j _ => hfac j)
    _ = Real.exp (-(4 * ((m : ℝ) ^ 2 * ∑ j, θ j ^ 2))) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; funext j; ring
    _ ≤ Real.exp (-(1 / 4)) := Real.exp_le_exp.mpr (by linarith)

/-! ### Helpers -/

section Discrete

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]

/-- The uniform distribution on a finite type is invariant under permutations. -/
theorem uniformOn_univ_map_equiv (e : Ω ≃ Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).map e =
      ProbabilityTheory.uniformOn (Set.univ : Set Ω) := by
  have := Fintype.ofFinite Ω
  ext s hs
  rw [Measure.map_apply (Measurable.of_discrete) hs, ProbabilityTheory.uniformOn_univ,
    ProbabilityTheory.uniformOn_univ, Measure.count_apply (Measurable.of_discrete hs),
    Measure.count_apply hs, ← e.symm_symm, ← Equiv.image_eq_preimage_symm,
    e.symm.injective.encard_image]

/-- A push-forward of a measure on a finite type along a map with values in `A` is
concentrated on `A` (no measurability of `A` is needed). -/
theorem ae_mem_map_of_finite_of_forall {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) (f : Ω → β) {A : Set β} (h : ∀ ω, f ω ∈ A) :
    ∀ᵐ y ∂(μ.map f), y ∈ A := by
  have hfin : (Set.range f).Finite := Set.finite_range f
  have h0 : (μ.map f) (Set.range f)ᶜ = 0 := by
    rw [Measure.map_apply (Measurable.of_discrete) hfin.measurableSet.compl]
    convert measure_empty (μ := μ)
    ext ω
    simp
  refine measure_mono_null (fun y hy => ?_) h0
  rintro ⟨ω, rfl⟩
  exact hy (h ω)

end Discrete

/-- `‖ξ‖ ≤ |x|` for a real representative `x` of `ξ`. -/
theorem norm_coe_unitAddCircle_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

/-- `|∑_{l<k} (B_l - B'_l)| ≤ k`. -/
theorem abs_sum_toNat_sub_le {k : ℕ} (c : Fin k → Bool × Bool) :
    |∑ l, (((c l).1.toNat : ℤ) - (c l).2.toNat)| ≤ k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l, |(((c l).1.toNat : ℤ) - (c l).2.toNat)| ≤ 1 := by
    intro l
    rcases (c l).1 with _ | _ <;> rcases (c l).2 with _ | _ <;> simp
  calc ∑ l, |(((c l).1.toNat : ℤ) - (c l).2.toNat)| ≤ ∑ _l : Fin k, (1 : ℤ) :=
        Finset.sum_le_sum fun l _ => this l
    _ = k := by simp

/-- `|thetaFamily m k B j| ≤ k m`. -/
theorem abs_thetaFamily_le {G : Type*} (m k : ℕ) (B : Fin k → G → Bool × Bool) (j : G) :
    |thetaFamily m k B j| ≤ (k * m : ℤ) := by
  unfold thetaFamily
  rw [abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_sum_toNat_sub_le _) (Nat.cast_nonneg m)

/-- The row shift `B ↦ ((l, j) ↦ B l (j + a))` as a permutation. -/
def rowShiftEquiv {G : Type*} [AddCommGroup G] (k : ℕ) (a : G) :
    (Fin k → G → Bool × Bool) ≃ (Fin k → G → Bool × Bool) where
  toFun B l j := B l (j + a)
  invFun B l j := B l (j - a)
  left_inv B := by funext l j; simp
  right_inv B := by funext l j; simp

/-- Shifting the family `m ∑_l (B_l - B'_l)` is shifting the rows of `B`. -/
theorem shift_thetaFamily {G : Type*} [AddCommGroup G] (m k : ℕ) (a : G)
    (B : Fin k → G → Bool × Bool) :
    shift a (thetaFamily m k B) = thetaFamily m k (rowShiftEquiv k a B) := rfl

section OneDatum

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- On `H`, `F` commutes with integer multiples. -/
theorem isGraphHom_map_zsmul {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {F : (G → UnitAddCircle) → (G → UnitAddCircle)} (hF : IsGraphHom p σ U F)
    {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) (n : ℤ) : F (n • x) = n • F x := by
  let Φ : configurations p σ →+ (G → UnitAddCircle) :=
    AddMonoidHom.mk' (fun y => F y) (fun y z => hF.map_add y y.2 z z.2)
  exact map_zsmul Φ n ⟨x, hx⟩

omit [Fintype G] in
/-- On `H`, `F` maps integer combinations to integer combinations. -/
theorem isGraphHom_map_sum_zsmul {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {F : (G → UnitAddCircle) → (G → UnitAddCircle)} (hF : IsGraphHom p σ U F) {ι : Type*}
    (s : Finset ι) (a : ι → ℤ) (x : ι → G → UnitAddCircle)
    (hx : ∀ i, x i ∈ configurations p σ) :
    F (∑ i ∈ s, a i • x i) = ∑ i ∈ s, a i • F (x i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h := hF.map_add 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    calc F 0 = F 0 + F 0 - F 0 := by abel
      _ = 0 := by rw [← h, sub_self]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      hF.map_add _ (zsmul_mem (hx i) _) _ (sum_mem fun j _ => zsmul_mem (hx j) _),
      isGraphHom_map_zsmul hF (hx i), ih]

/-- The coercion `ℝ → ℝ/ℤ` commutes with finite sums. -/
theorem coe_finset_sum_unitAddCircle {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : UnitAddCircle) = ∑ i ∈ s, (f i : UnitAddCircle) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, AddCircle.coe_add, ih]

/-- `F(Λ(a))_0` is represented by `∑_j a_j θ_j` (write-up: proof of `lem:thetabound`, "As `F`
is a homomorphism, `F(ζ)_0` is represented by `∑_j m(B_j - B'_j)θ_j`"). -/
theorem graphFun_value_zero_eq {p : ℕ} (hp : 2 ≤ p) {σ : G} {U : AddSubgroup (FamilyPair G)}
    (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G)))) (a : G → ℤ) :
    graphFun (U : Set (FamilyPair G)) (value p σ a) 0 =
      ((∑ j, (a j : ℝ) * liftingTheta p σ U j : ℝ) : UnitAddCircle) := by
  classical
  have hu : ∀ j, elementaryConfig p σ j ∈ configurations p σ := fun j =>
    value_mem_configurations hp ⟨1, fun g => by split_ifs <;> simp⟩
  rw [value_eq_sum_elementaryConfig hp a, isGraphHom_map_sum_zsmul hF _ a _ hu, Finset.sum_apply,
    coe_finset_sum_unitAddCircle]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, ← zsmul_eq_mul, AddCircle.coe_zsmul, liftingTheta,
    (centredRep_spec _).2.2.1]

omit [AddCommGroup G] in
/-- A sum over `B : Fin k → G → X` of a product of functions of the entries. -/
theorem sum_prod_prod_eq_pow [DecidableEq G] {X R : Type*} [Fintype X] [CommSemiring R] (k : ℕ)
    (f : G → X → R) :
    ∑ B : Fin k → G → X, ∏ l, ∏ j, f j (B l j) = (∏ j, ∑ x, f j x) ^ k := by
  calc ∑ B : Fin k → G → X, ∏ l, ∏ j, f j (B l j)
      = ∏ _l : Fin k, ∑ C : G → X, ∏ j, f j (C j) :=
        (Fintype.prod_sum (fun (_ : Fin k) (C : G → X) => ∏ j, f j (C j))).symm
    _ = ∏ _l : Fin k, ∏ j, ∑ x, f j x := by
        congr 1; funext l; exact (Fintype.prod_sum (fun j x => f j x)).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `∑_{s, t ∈ {0,1}} e(c (s - t)) = 4 cos²(π c)`. -/
theorem sum_bool_exp_eq (c : ℝ) :
    ∑ st : Bool × Bool, Complex.exp (2 * Real.pi * Complex.I *
      ((c * ((st.1.toNat : ℝ) - st.2.toNat) : ℝ) : ℂ)) =
      4 * ((Real.cos (Real.pi * c) ^ 2 : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, sub_self,
    mul_zero, Complex.ofReal_zero, Complex.exp_zero, sub_zero, zero_sub, mul_one, mul_neg,
    Complex.ofReal_neg]
  have h2 := Complex.two_cos (2 * Real.pi * c)
  have hsq := Complex.cos_sq (Real.pi * c)
  have e1 : Complex.exp (2 * Real.pi * Complex.I * c) =
      Complex.exp ((2 * Real.pi * c : ℂ) * Complex.I) := by ring_nf
  have e2 : Complex.exp (-(2 * Real.pi * Complex.I * c)) =
      Complex.exp (-(2 * Real.pi * c : ℂ) * Complex.I) := by ring_nf
  rw [show (2 : ℂ) * (Real.pi * c) = 2 * Real.pi * c by ring] at hsq
  push_cast
  rw [e1, e2]
  linear_combination (-1 : ℂ) * h2 - 4 * hsq

omit [AddCommGroup G] in
/-- `e(b ∑_j a_j θ_j)` for the family `a = m ∑_l (B_l - B'_l)` as a product over the
entries of `B`. -/
theorem fourier_sum_thetaFamily (θ : G → ℝ) (b : ℤ) (m k : ℕ) (B : Fin k → G → Bool × Bool) :
    fourier b ((∑ j, (thetaFamily m k B j : ℝ) * θ j : ℝ) : UnitAddCircle) =
      ∏ l, ∏ j, Complex.exp (2 * Real.pi * Complex.I *
        ((((b : ℝ) * m * θ j) * (((B l j).1.toNat : ℝ) - (B l j).2.toNat) : ℝ) : ℂ)) := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  have hx : (∑ j, (thetaFamily m k B j : ℝ) * θ j) = ∑ l, ∑ j,
      (m : ℝ) * θ j * (((B l j).1.toNat : ℝ) - (B l j).2.toNat) := by
    simp only [thetaFamily, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_sub,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hx]
  simp_rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The random element has properties (i), (ii)** (write-up: proof of `lem:thetabound`,
`eq:zetasmall` and the shift invariance of `ζ`; step "Sums of independent copies").  If `U`
is the graph of the shift-equivariant homomorphism `graphFun U` on `H`, then
`(z^{[k]}, F(z^{[k]}))` is a random element of `U` with properties (i) and (ii) of
`lem:main`, with `κ = k m/(p-1)` (by `lem:reading`(a)(b), `lem:units`(a)(b)). -/
theorem isShiftInvariantRandomElement_thetaRandomElement {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G)))) (m k : ℕ) :
    IsShiftInvariantRandomElement (U : Set (FamilyPair G)) ((k * m : ℝ) / (p - 1))
      (thetaRandomElement p σ U m k) := by
  have hp : 2 ≤ p := hD.prime.two_le
  set F := graphFun (U : Set (FamilyPair G)) with hFdef
  set φ : (Fin k → G → Bool × Bool) → FamilyPair G :=
    fun B => (value p σ (thetaFamily m k B), F (value p σ (thetaFamily m k B))) with hφ
  have hmemH : ∀ B, value p σ (thetaFamily m k B) ∈ configurations p σ := fun B =>
    value_mem_configurations hp ⟨_, abs_thetaFamily_le m k B⟩
  have hthe : (thetaRandomElement p σ U m k : Measure (FamilyPair G)) =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → G → Bool × Bool))).map φ := rfl
  refine ⟨?_, fun a => ?_, ?_⟩
  · rw [hthe]
    refine ae_mem_map_of_finite_of_forall _ φ fun B => ?_
    have : (U : Set (FamilyPair G)) = _ := hF.graph_eq
    rw [this]
    exact ⟨hmemH B, rfl⟩
  · apply Subtype.ext
    change ((thetaRandomElement p σ U m k : Measure (FamilyPair G))).map (diagShift a) =
      (thetaRandomElement p σ U m k : Measure (FamilyPair G))
    rw [hthe, Measure.map_map (measurable_diagShift a) (Measurable.of_discrete)]
    have hcomm : diagShift a ∘ φ = φ ∘ rowShiftEquiv k a := by
      funext B
      simp only [Function.comp_apply, hφ, diagShift]
      rw [shift_value, ← hF.shift_comm _ (hmemH B), shift_value, shift_thetaFamily]
    rw [hcomm, ← Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete),
      uniformOn_univ_map_equiv]
  · rw [hthe]
    refine ae_mem_map_of_finite_of_forall
      (A := {xy : FamilyPair G | ∀ g, ‖xy.1 g‖ ≤ (k * m : ℝ) / (p - 1)}) _ φ fun B g => ?_
    refine (norm_coe_unitAddCircle_le_abs _).trans ?_
    have := abs_valueAt_le (σ := σ) hp (abs_thetaFamily_le m k B) g
    simpa using this

/-- **Fourier coefficients of `F(z^{[k]})_0`** (write-up: proof of `lem:thetabound`,
`eq:fourierprod` and `eq:convolution`).  `F(ζ)_0` is represented by
`∑_j m (B_j - B'_j) θ_j`, so the distribution of `F(z^{[k]})_0` has the Fourier coefficients
`(∏_j cos²(π b m θ_j))^k`. -/
theorem circleFourierCoeff_thetaRandomElement {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G)))) (m k : ℕ) (b : ℤ) :
    circleFourierCoeff (secondCoordLaw (thetaRandomElement p σ U m k) 0) b =
      (((∏ j, Real.cos (Real.pi * b * m * liftingTheta p σ U j) ^ 2) ^ k : ℝ) : ℂ) := by
  classical
  have hp : 2 ≤ p := hD.prime.two_le
  set φ : (Fin k → G → Bool × Bool) → FamilyPair G :=
    fun B => (value p σ (thetaFamily m k B),
      graphFun (U : Set (FamilyPair G)) (value p σ (thetaFamily m k B))) with hφ
  have h1 : circleFourierCoeff (secondCoordLaw (thetaRandomElement p σ U m k) 0) b =
      ∫ B, fourier b (graphFun (U : Set (FamilyPair G)) (value p σ (thetaFamily m k B)) 0)
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → G → Bool × Bool))) := by
    unfold circleFourierCoeff secondCoordLaw
    rw [ProbabilityMeasure.toMeasure_map]
    change ∫ u, fourier b u ∂((Measure.map φ (ProbabilityTheory.uniformOn
      (Set.univ : Set (Fin k → G → Bool × Bool)))).map (fun xy => xy.2 0)) = _
    rw [Measure.map_map (by fun_prop) Measurable.of_discrete,
      integral_map Measurable.of_discrete.aemeasurable (fourier b).continuous.aestronglyMeasurable]
    rfl
  rw [h1, integral_uniformOn_univ]
  simp_rw [graphFun_value_zero_eq hp hF, fourier_sum_thetaFamily]
  rw [sum_prod_prod_eq_pow k (fun j (st : Bool × Bool) => Complex.exp (2 * Real.pi * Complex.I *
    ((((b : ℝ) * m * liftingTheta p σ U j) * ((st.1.toNat : ℝ) - st.2.toNat) : ℝ) : ℂ)))]
  simp_rw [sum_bool_exp_eq]
  have hcard : (Fintype.card (Fin k → G → Bool × Bool) : ℝ) = ((4 : ℝ) ^ Fintype.card G) ^ k := by
    simp [Fintype.card_prod, Fintype.card_bool]
  rw [hcard, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow,
    Complex.real_smul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
  congr 2
  funext j
  ring_nf

end OneDatum
end DembowskiOstrom
