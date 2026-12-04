module

public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Configurations.Smoothed

@[expose] public section

/-!
# The main lemma: the deterministic construction

Write-up: `lifting.tex`, Section "The main lemma", proof of `lem:main`, steps
"A construction", "The coordinates of `x`", "The coordinates of `y`" and "The height
inequality" (equations `eq:nularge`, `eq:digitbounds`, `eq:inputbound`, `eq:ybar`,
`eq:outputbound`, `eq:pointwise`).

Fix a lifting datum `(p, G, σ, U)` of index `r` and defect `ε`, elements `i₀, j₀` as in
(L4), and `K = {b | r b = 0}`.  For `w ∈ (ℝ/ℤ)^G`:
* `mainV α w g = v_g = {w_g + 2α}`;
* `g' ∈ K_g = (g - i₀ + K) ∪ (g - j₀ + K)` is `IsInCosetPair r i₀ j₀ g g'`;
* `mainT r i₀ j₀ α w g = t_g = ¼ min_{g' ∈ K_g} (1 - v_{g'})`;
* `mainChi α δ w g = χ_g = [v_g > 1 - 2δ]`;
* `mainDigits p r i₀ j₀ α w g = a_g = ⌊p (α + t_g)⌋ - 1`, and
  `mainTestConfig p r σ i₀ j₀ α w = x̃ = Λ(a)`.
For `(z, w) ∈ U` the test pair is `(x, y) = (z + x̃, w + S^{i₀} x̃ + S^{j₀} x̃) ∈ U`.

The digits-chapter results used here: `lem:reading`(a)(b)(c), `lem:smoothed`(a)(c),
`lem:Hgroup`(a).
-/

namespace DembowskiOstrom


variable {G : Type*} [AddCommGroup G]

/-- `g' ∈ K_g = (g - i₀ + K) ∪ (g - j₀ + K)` where `K = {b | r b = 0}` is the subgroup of
order `r` (write-up: proof of `lem:main`, step "A construction"). -/
def IsInCosetPair (r : ℕ) (i₀ j₀ g g' : G) : Prop :=
  r • (g' - g + i₀) = 0 ∨ r • (g' - g + j₀) = 0

/-- `v_g = {w_g + 2α}` (write-up: proof of `lem:main`). -/
noncomputable def mainV (α : ℝ) (w : G → UnitAddCircle) (g : G) : ℝ :=
  frac (w g + ((2 * α : ℝ) : UnitAddCircle))

/-- `t_g = ¼ min_{g' ∈ K_g} (1 - v_{g'})` (write-up: proof of `lem:main`).  The minimum
over the finite nonempty set `K_g` is written as an infimum over a subtype. -/
noncomputable def mainT (r : ℕ) (i₀ j₀ : G) (α : ℝ) (w : G → UnitAddCircle) (g : G) : ℝ :=
  (1 / 4) * ⨅ g' : {g' : G // IsInCosetPair r i₀ j₀ g g'}, (1 - mainV α w g')

/-- `χ_g = 1` if `v_g > 1 - 2δ` and `χ_g = 0` otherwise (write-up: proof of `lem:main`). -/
noncomputable def mainChi (α δ : ℝ) (w : G → UnitAddCircle) (g : G) : ℝ :=
  if 1 - 2 * δ < mainV α w g then 1 else 0

/-- The digits `a_g = ⌊p (α + t_g)⌋ - 1` (write-up: proof of `lem:main`). -/
noncomputable def mainDigits (p r : ℕ) (i₀ j₀ : G) (α : ℝ) (w : G → UnitAddCircle)
    (g : G) : ℤ :=
  ⌊(p : ℝ) * (α + mainT r i₀ j₀ α w g)⌋ - 1

/-- The test configuration `x̃ = Λ(a)` (write-up: proof of `lem:main`). -/
noncomputable def mainTestConfig (p r : ℕ) (σ : G) (i₀ j₀ : G) (α : ℝ)
    (w : G → UnitAddCircle) : G → UnitAddCircle :=
  value p σ (mainDigits p r i₀ j₀ α w)

omit [AddCommGroup G] in
/-- `v_g ∈ [0, 1)`. -/

theorem mainV_mem_Ico (α : ℝ) (w : G → UnitAddCircle) (g : G) :
    0 ≤ mainV α w g ∧ mainV α w g < 1 :=
  ⟨frac_nonneg _, frac_lt_one _⟩

/-- `K_{g+b} = K_g` for `r b = 0` (write-up: proof of `lem:main`). -/
theorem isInCosetPair_add_iff {r : ℕ} {i₀ j₀ g b : G} (hb : r • b = 0) (g' : G) :
    IsInCosetPair r i₀ j₀ (g + b) g' ↔ IsInCosetPair r i₀ j₀ g g' := by
  unfold IsInCosetPair
  have e1 : g' - (g + b) + i₀ = (g' - g + i₀) - b := by abel
  have e2 : g' - (g + b) + j₀ = (g' - g + j₀) - b := by abel
  rw [e1, e2, smul_sub, smul_sub, hb, sub_zero, sub_zero]

/-- `t_{g+b} = t_g` for `r b = 0` (write-up: proof of `lem:main`). -/
theorem mainT_add_of_nsmul_eq_zero {r : ℕ} {i₀ j₀ : G} {α : ℝ} {w : G → UnitAddCircle}
    {b : G} (hb : r • b = 0) (g : G) :
    mainT r i₀ j₀ α w (g + b) = mainT r i₀ j₀ α w g := by
  have hP : (fun g' => IsInCosetPair r i₀ j₀ (g + b) g') =
      (fun g' => IsInCosetPair r i₀ j₀ g g') :=
    funext fun g' => propext (isInCosetPair_add_iff hb g')
  unfold mainT
  rw [hP]

/-- `g ∈ K_{g+i₀}` (write-up: proof of `lem:main`, step "The coordinates of `y`"). -/
theorem isInCosetPair_add_left (r : ℕ) (i₀ j₀ g : G) : IsInCosetPair r i₀ j₀ (g + i₀) g :=
  Or.inl (by simp)

/-- `g ∈ K_{g+j₀}` (write-up: proof of `lem:main`, step "The coordinates of `y`"). -/
theorem isInCosetPair_add_right (r : ℕ) (i₀ j₀ g : G) : IsInCosetPair r i₀ j₀ (g + j₀) g :=
  Or.inr (by simp)

variable [Fintype G]

/-- The standing assumptions of the step "A construction" in the proof of `lem:main`:
a lifting datum of index `r` and defect `ε`, elements `i₀, j₀` with the property (L4),
`0 < α < 1/2`, `0 < δ ≤ α/2`, and `eq:nularge`: `2/p + κ ≤ α/2`, `κ ≤ 1/4`.  (In the
write-up `κ = 2κ_ν`.) -/
structure MainConstructionHyp (r : ℕ) (ε : ℝ) (p : ℕ) (σ : G)
    (U : AddSubgroup (FamilyPair G)) (i₀ j₀ : G) (α δ κ : ℝ) : Prop where
  datum : IsLiftingDatum r ε p σ U
  twoShift : ∀ x ∈ configurations p σ,
    (∀ g b : G, r • b = 0 → x (g + b) = x g) → (x, shift i₀ x + shift j₀ x) ∈ U
  α_pos : 0 < α
  α_lt : α < 1 / 2
  δ_pos : 0 < δ
  δ_le : δ ≤ α / 2
  nularge : 2 / (p : ℝ) + κ ≤ α / 2
  κ_le : κ ≤ 1 / 4

/-- `0 < t_g ≤ (1 - v_{g'})/4` for every `g' ∈ K_g` (write-up: proof of `lem:main`). -/
theorem mainT_pos_and_le {r : ℕ} {i₀ j₀ : G} {α : ℝ} {w : G → UnitAddCircle} (g : G) :
    0 < mainT r i₀ j₀ α w g ∧
      ∀ g', IsInCosetPair r i₀ j₀ g g' → mainT r i₀ j₀ α w g ≤ (1 / 4) * (1 - mainV α w g') := by
  have hne : Nonempty {g' : G // IsInCosetPair r i₀ j₀ g g'} :=
    ⟨⟨g - i₀, Or.inl (by simp)⟩⟩
  have hbdd : BddBelow (Set.range fun g' : {g' : G // IsInCosetPair r i₀ j₀ g g'} =>
      (1 - mainV α w g')) := (Set.finite_range _).bddBelow
  refine ⟨?_, fun g' hg' => ?_⟩
  · obtain ⟨g'', hg''⟩ := exists_eq_ciInf_of_finite (f := fun g' :
      {g' : G // IsInCosetPair r i₀ j₀ g g'} => (1 - mainV α w g'))
    unfold mainT
    rw [← hg'']
    have := (mainV_mem_Ico α w g'').2
    linarith
  · unfold mainT
    have := ciInf_le hbdd ⟨g', hg'⟩
    simp only at this
    linarith

/-- The digits `a_g` are bounded integers (by `∑_g |a_g|`). -/
theorem exists_bound_mainDigits (p r : ℕ) (i₀ j₀ : G) (α : ℝ) (w : G → UnitAddCircle) :
    ∃ B : ℤ, ∀ g, |mainDigits p r i₀ j₀ α w g| ≤ B :=
  ⟨∑ g, |mainDigits p r i₀ j₀ α w g|, fun g =>
    Finset.single_le_sum (f := fun g => |mainDigits p r i₀ j₀ α w g|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ g)⟩

/-- `0 ≤ a_g ≤ p - 1` (write-up: proof of `lem:main`, step "A construction"). -/
theorem mainDigits_mem {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {i₀ j₀ : G} {α δ κ : ℝ} (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ)
    (hκ : 0 ≤ κ) (w : G → UnitAddCircle) (g : G) :
    0 ≤ mainDigits p r i₀ j₀ α w g ∧ mainDigits p r i₀ j₀ α w g ≤ p - 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hyp.datum.prime.pos
  have hT := mainT_pos_and_le (r := r) (i₀ := i₀) (j₀ := j₀) (α := α) (w := w) g
  have hT1 : mainT r i₀ j₀ α w g ≤ 1 / 4 := by
    have := hT.2 (g - i₀) (Or.inl (by simp))
    have := (mainV_mem_Ico α w (g - i₀)).1
    linarith
  have h4 : 4 ≤ (p : ℝ) * α := by
    have h1 := hyp.nularge
    have h2 : 2 / (p : ℝ) ≤ α / 2 := by linarith
    rw [div_le_iff₀ hp0] at h2
    linarith
  have hα := hyp.α_lt
  unfold mainDigits
  constructor
  · have : (4 : ℤ) ≤ ⌊(p : ℝ) * (α + mainT r i₀ j₀ α w g)⌋ := by
      rw [Int.le_floor]; push_cast; nlinarith [hT.1]
    omega
  · have : ⌊(p : ℝ) * (α + mainT r i₀ j₀ α w g)⌋ < p := by
      rw [Int.floor_lt]; push_cast; nlinarith [hT.1]
    omega

/-- **The test pair lies in `U`** (write-up: proof of `lem:main`, step "A construction").
`a` is constant on the cosets of `K` (since `t_{g+b} = t_g`), so `x̃ = Λ(a) ∈ H` is
constant on these cosets, and (L4) gives `(x̃, S^{i₀} x̃ + S^{j₀} x̃) ∈ U`; hence
`(z + x̃, w + S^{i₀} x̃ + S^{j₀} x̃) ∈ U` for `(z, w) ∈ U`. -/
theorem main_testPair_mem {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {i₀ j₀ : G} {α δ κ : ℝ} (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ)
    {z w : G → UnitAddCircle} (hzw : (z, w) ∈ U) :
    (z + mainTestConfig p r σ i₀ j₀ α w,
      w + shift i₀ (mainTestConfig p r σ i₀ j₀ α w) +
        shift j₀ (mainTestConfig p r σ i₀ j₀ α w)) ∈ U := by
  have hp2 := hyp.datum.prime.two_le
  have hx : mainTestConfig p r σ i₀ j₀ α w ∈ configurations p σ :=
    value_mem_configurations hp2 (exists_bound_mainDigits p r i₀ j₀ α w)
  have hconst : ∀ g b : G, r • b = 0 →
      mainTestConfig p r σ i₀ j₀ α w (g + b) = mainTestConfig p r σ i₀ j₀ α w g := by
    intro g b hb
    unfold mainTestConfig value valueAt
    congr 2
    funext k
    rw [add_right_comm]
    unfold mainDigits
    rw [mainT_add_of_nsmul_eq_zero hb]
  have h := U.add_mem hzw (hyp.twoShift _ hx hconst)
  simpa [add_assoc] using h

/-- **Digit bounds** (write-up: proof of `lem:main`, `0 < t_g ≤ 1/4`, `0 ≤ a_g ≤ p-1` and
`eq:digitbounds`): `α + t_g - 2/p ≤ λ_g(a) ≤ α + t_g`.  (Needs `κ ≥ 0`, which the write-up has
since `κ = 2κ_ν`; without it `eq:nularge` does not give `p α ≥ 4`.) -/
theorem main_digit_bounds {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {i₀ j₀ : G} {α δ κ : ℝ} (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ) (hκ : 0 ≤ κ)
    (w : G → UnitAddCircle) (g : G) :
    (0 < mainT r i₀ j₀ α w g ∧ mainT r i₀ j₀ α w g ≤ 1 / 4) ∧
      (0 ≤ mainDigits p r i₀ j₀ α w g ∧ mainDigits p r i₀ j₀ α w g ≤ p - 1) ∧
      α + mainT r i₀ j₀ α w g - 2 / p ≤ valueAt p σ (mainDigits p r i₀ j₀ α w) g ∧
      valueAt p σ (mainDigits p r i₀ j₀ α w) g ≤ α + mainT r i₀ j₀ α w g := by
  have hp2 := hyp.datum.prime.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hyp.datum.prime.pos
  have hT := mainT_pos_and_le (r := r) (i₀ := i₀) (j₀ := j₀) (α := α) (w := w) g
  have hT1 : mainT r i₀ j₀ α w g ≤ 1 / 4 := by
    have := hT.2 (g - i₀) (Or.inl (by simp))
    have := (mainV_mem_Ico α w (g - i₀)).1
    linarith
  have hI := valueAt_mem_Icc (σ := σ) hp2 (fun g => (mainDigits_mem hyp hκ w g).1)
    (fun g => (mainDigits_mem hyp hκ w g).2) g
  refine ⟨⟨hT.1, hT1⟩, mainDigits_mem hyp hκ w g, ?_, ?_⟩
  · refine le_trans ?_ hI.1
    rw [le_div_iff₀ hp0]
    unfold mainDigits
    have := Int.lt_floor_add_one ((p : ℝ) * (α + mainT r i₀ j₀ α w g))
    push_cast
    have e : (α + mainT r i₀ j₀ α w g - 2 / p) * p = p * (α + mainT r i₀ j₀ α w g) - 2 := by
      field_simp
    rw [e]
    linarith
  · refine le_trans hI.2 ?_
    rw [div_le_iff₀ hp0]
    unfold mainDigits
    have := Int.floor_le ((p : ℝ) * (α + mainT r i₀ j₀ α w g))
    push_cast
    linarith

/-- A point of `ℝ/ℤ` has a real representative of absolute value `‖ξ‖`. -/
theorem exists_rep_abs_eq_norm (ξ : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = ξ ∧ |t| = ‖ξ‖ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  refine ⟨s - round s, ?_, ?_⟩
  · rw [AddCircle.coe_sub, coe_intCast_unitAddCircle, sub_zero]
  · have := UnitAddCircle.norm_eq (x := s)
    exact this.symm

/-- **The coordinates of `x`** (write-up: proof of `lem:main`, `eq:inputbound`).  If
`‖z_g‖ ≤ κ`, then `{x_g}⁺_δ = {x_g} ≤ α + t_g + κ` for `x = z + x̃`. -/
theorem main_input_bound {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {i₀ j₀ : G} {α δ κ : ℝ} (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ)
    {z w : G → UnitAddCircle} (hz : ∀ g, ‖z g‖ ≤ κ) (g : G) :
    fracUpper δ ((z + mainTestConfig p r σ i₀ j₀ α w) g) ≤ α + mainT r i₀ j₀ α w g + κ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (hz g)
  obtain ⟨⟨hT0, hT1⟩, -, hl, hu⟩ := main_digit_bounds hyp hκ w g
  obtain ⟨t, ht, htn⟩ := exists_rep_abs_eq_norm (z g)
  have htk : |t| ≤ κ := htn ▸ hz g
  obtain ⟨htk1, htk2⟩ := abs_le.1 htk
  have hnl := hyp.nularge
  have hδ := hyp.δ_le
  have hα := hyp.α_lt
  have hκ4 := hyp.κ_le
  have hrep : ((valueAt p σ (mainDigits p r i₀ j₀ α w) g + t : ℝ) : UnitAddCircle) =
      (z + mainTestConfig p r σ i₀ j₀ α w) g := by
    rw [AddCircle.coe_add, ht, add_comm]; rfl
  have hfr := frac_eq_of_mem_Ico (by linarith) (by linarith) hrep
  rw [fracUpper_eq_frac hyp.δ_pos (by rw [hfr]; linarith), hfr]
  linarith

/-- **The coordinates of `y`** (write-up: proof of `lem:main`, `eq:ybar` and
`eq:outputbound`).  For `y = w + S^{i₀} x̃ + S^{j₀} x̃`:
`{y_g}⁻_δ ≥ v_g + t_{g+i₀} + t_{g+j₀} - 4/p - χ_g`.  (Needs `κ ≥ 0`, see
`main_digit_bounds`.) -/
theorem main_output_bound {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {i₀ j₀ : G} {α δ κ : ℝ} (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ) (hκ : 0 ≤ κ)
    (w : G → UnitAddCircle) (g : G) :
    mainV α w g + mainT r i₀ j₀ α w (g + i₀) + mainT r i₀ j₀ α w (g + j₀) - 4 / p -
        mainChi α δ w g ≤
      fracLower δ ((w + shift i₀ (mainTestConfig p r σ i₀ j₀ α w) +
        shift j₀ (mainTestConfig p r σ i₀ j₀ α w)) g) := by
  have hδ0 := hyp.δ_pos
  have hδ1 : δ < 1 / 2 := by linarith [hyp.δ_le, hyp.α_lt]
  obtain ⟨⟨hTi0, -⟩, -, hli, hui⟩ := main_digit_bounds hyp hκ w (g + i₀)
  obtain ⟨⟨hTj0, -⟩, -, hlj, huj⟩ := main_digit_bounds hyp hκ w (g + j₀)
  have hTi := (mainT_pos_and_le (r := r) (i₀ := i₀) (j₀ := j₀) (α := α) (w := w) (g + i₀)).2 g
    (isInCosetPair_add_left r i₀ j₀ g)
  have hTj := (mainT_pos_and_le (r := r) (i₀ := i₀) (j₀ := j₀) (α := α) (w := w) (g + j₀)).2 g
    (isInCosetPair_add_right r i₀ j₀ g)
  have hV := mainV_mem_Ico α w g
  set V := mainV α w g with hVdef
  set Ti := mainT r i₀ j₀ α w (g + i₀)
  set Tj := mainT r i₀ j₀ α w (g + j₀)
  set li := valueAt p σ (mainDigits p r i₀ j₀ α w) (g + i₀)
  set lj := valueAt p σ (mainDigits p r i₀ j₀ α w) (g + j₀)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hyp.datum.prime.pos
  have h4p : 0 < 4 / (p : ℝ) := by positivity
  have h42 : 4 / (p : ℝ) = 2 / p + 2 / p := by ring
  -- the representative `ȳ - ρ` of `y_g`
  have hrep : ((V - 2 * α + li + lj : ℝ) : UnitAddCircle) =
      (w + shift i₀ (mainTestConfig p r σ i₀ j₀ α w) +
        shift j₀ (mainTestConfig p r σ i₀ j₀ α w)) g := by
    have hw : ((V : ℝ) : UnitAddCircle) = w g + ((2 * α : ℝ) : UnitAddCircle) := coe_frac _
    rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_sub, hw]
    simp only [Pi.add_apply, shift, mainTestConfig, value]
    abel
  have hfl0 := fracLower_nonneg hδ0 hδ1
    ((w + shift i₀ (mainTestConfig p r σ i₀ j₀ α w) +
        shift j₀ (mainTestConfig p r σ i₀ j₀ α w)) g)
  unfold mainChi
  split_ifs with hχ
  · linarith
  · push Not at hχ
    by_cases hneg : V - 2 * α + li + lj < 0
    · linarith
    · push Not at hneg
      have hlt : V - 2 * α + li + lj < 1 := by linarith
      have hfr := frac_eq_of_mem_Ico hneg hlt hrep
      rw [fracLower_eq_frac (by rw [hfr]; linarith), hfr]
      linarith

/-- **The pointwise inequality** (write-up: proof of `lem:main`, step "The height
inequality", `eq:pointwise`).  For `(z, w) ∈ U` with `‖z_g‖ ≤ κ` for all `g`:
`|G|⁻¹ ∑_g (v_g + t_g - χ_g) ≤ 1/2 + α + κ + 4/p + ε/δ`.  (From (L3) applied to the test
pair, `eq:inputbound`, `eq:outputbound` and `∑_g t_{g+i₀} = ∑_g t_g`.) -/
theorem main_pointwise_ineq {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {i₀ j₀ : G} {α δ κ : ℝ} (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ)
    {z w : G → UnitAddCircle} (hzw : (z, w) ∈ U) (hz : ∀ g, ‖z g‖ ≤ κ) :
    (∑ g, (mainV α w g + mainT r i₀ j₀ α w g - mainChi α δ w g)) / (Fintype.card G : ℝ) ≤
      1 / 2 + α + κ + 4 / p + ε / δ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (hz 0)
  have hδ0 := hyp.δ_pos
  have hδ1 : δ < 1 / 2 := by linarith [hyp.δ_le, hyp.α_lt]
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h3 := hyp.datum.heightIneq _ _ (main_testPair_mem hyp hzw) δ hδ0 hδ1
  unfold heightLower heightUpper at h3
  rw [← sub_div, div_le_iff₀ hn] at h3
  have hL := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => main_output_bound hyp hκ w g
  have hU := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    main_input_bound hyp (w := w) hz g
  have hsi : ∑ g, mainT r i₀ j₀ α w (g + i₀) = ∑ g, mainT r i₀ j₀ α w g :=
    Fintype.sum_equiv (Equiv.addRight i₀) _ _ (fun _ => rfl)
  have hsj : ∑ g, mainT r i₀ j₀ α w (g + j₀) = ∑ g, mainT r i₀ j₀ α w g :=
    Fintype.sum_equiv (Equiv.addRight j₀) _ _ (fun _ => rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hL hU
  rw [hsi, hsj] at hL
  rw [div_le_iff₀ hn]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e : (4 : ℝ) / p * Fintype.card G = Fintype.card G * (4 / p) := mul_comm _ _
  nlinarith

end DembowskiOstrom
