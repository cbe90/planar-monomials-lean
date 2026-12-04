module

public import DembowskiOstrom.Lifting.MainLemma

@[expose] public section

/-!
# The graph property

Write-up: `lifting.tex`, Section "The graph property", `prop:graphprop`.

For a subgroup `U` of `H × H`, `graphFun U x` is some `y` with `(x, y) ∈ U` (and `0` if
there is none).  When `U` is the graph of a map `F : H → H`, `graphFun U` agrees with `F`
on `H`; this gives a canonical name to the homomorphism `F` of `prop:graphprop`, which is
used to define `θ_j` and the circulant in Section "The integral circulant".

Proof structure of `prop:graphprop`: `isGraphHom_graphFun_of_kernel_trivial` (if
`Y = {y | (0, y) ∈ U}` is trivial, `U` is a graph), `exists_kernel_randomElement` (a uniform
random element of `{0} × Y`), `kernel_trivial_of_large` (by contradiction with
`main_lemma` and `lem:haar`(a)).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- The uniform distribution on a finite type is invariant under permutations. -/
theorem map_uniformOn_univ_of_equiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (e : Ω ≃ Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).map e =
      ProbabilityTheory.uniformOn Set.univ := by
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton a),
    ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ]
  have : e ⁻¹' {a} = {e.symm a} := by ext x; simp [Equiv.eq_symm_apply]
  rw [this, Measure.count_singleton, Measure.count_singleton]

/-- `e(b (u + v)) = e(b u) e(b v)`. -/
theorem fourier_add_arg (b : ℤ) (u v : UnitAddCircle) :
    fourier b (u + v) = fourier b u * fourier b v := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- `e(b u) = 1` iff `b u = 0` in `ℝ/ℤ`. -/
theorem fourier_eq_one_iff (b : ℤ) (u : UnitAddCircle) : fourier b u = 1 ↔ b • u = 0 := by
  rw [fourier_apply]
  exact toCircle_eq_one_iff _

/-- A finite subgroup `L` of `ℝ/ℤ` with `h` elements is `{u | h u = 0}`; hence `b u = 0` for
all `u ∈ L` iff `h ∣ b`. -/
theorem forall_zsmul_eq_zero_iff_dvd (L : AddSubgroup UnitAddCircle)
    (hpos : 0 < Nat.card L) (b : ℤ) :
    (∀ u ∈ L, b • u = 0) ↔ ((Nat.card L : ℕ) : ℤ) ∣ b := by
  set h := Nat.card L with hh
  have hsub : (L : Set UnitAddCircle) ⊆ {u | h • u = 0} := by
    intro u hu
    have h1 := congrArg Subtype.val (card_nsmul_eq_zero' (G := L) (x := ⟨u, hu⟩))
    exact h1
  constructor
  · intro H
    -- `L = {u | h u = 0}` contains `1/h`
    have hfinT : ({u : UnitAddCircle | h • u = 0}).Finite := by
      have : Finite {ξ : UnitAddCircle // h • ξ = 0} :=
        Nat.finite_of_card_ne_zero (by rw [card_torsion_unitAddCircle hpos]; omega)
      exact Set.toFinite _
    have heq : (L : Set UnitAddCircle) = {u | h • u = 0} := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ hfinT
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      have := card_torsion_unitAddCircle hpos
      simp only [Set.coe_ofPred] at this ⊢
      rw [this]
      rfl
    have hmem : (((1 : ℝ) / h : ℝ) : UnitAddCircle) ∈ L := by
      have : (((1 : ℝ) / h : ℝ) : UnitAddCircle) ∈ (L : Set UnitAddCircle) := by
        rw [heq]
        show h • (((1 : ℝ) / h : ℝ) : UnitAddCircle) = 0
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
          mul_one_div_cancel (by exact_mod_cast hpos.ne' : (h : ℝ) ≠ 0)]
        exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨1, by simp⟩
      exact this
    have h0 := H _ hmem
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    refine ⟨m, ?_⟩
    have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have : (b : ℝ) = h * m := by
      rw [zsmul_eq_mul, mul_one] at hm
      rw [hm]
      field_simp
    exact_mod_cast this
  · rintro ⟨m, rfl⟩ u hu
    have := hsub hu
    simp only [Set.mem_ofPred_eq] at this
    rw [mul_comm, mul_zsmul, natCast_zsmul, this, zsmul_zero]

variable {G : Type*} [AddCommGroup G]

open Classical in
/-- Some `y` with `(x, y) ∈ U`, and `0` if there is none.  If `U` is the graph of a map
`F` on `H_{G,σ}`, then `graphFun U x = F x` for `x ∈ H_{G,σ}` (write-up: the homomorphism `F`
of `prop:graphprop`). -/
noncomputable def graphFun (U : Set (FamilyPair G)) (x : G → UnitAddCircle) :
    G → UnitAddCircle :=
  if h : ∃ y, (x, y) ∈ U then h.choose else 0

/-- `F`, restricted to `H = H_{G,σ}`, is a homomorphism `H → H` commuting with the shifts
whose graph `{(x, F x) : x ∈ H}` is `U` (write-up: conclusion of `prop:graphprop`).  The
values of `F` outside `H` are irrelevant. -/
structure IsGraphHom (p : ℕ) (σ : G) (U : AddSubgroup (FamilyPair G))
    (F : (G → UnitAddCircle) → (G → UnitAddCircle)) : Prop where
  /-- `U = {(x, F x) : x ∈ H}`. -/
  graph_eq : (U : Set (FamilyPair G)) = {xy | xy.1 ∈ configurations p σ ∧ xy.2 = F xy.1}
  /-- `F` is additive on `H`. -/
  map_add : ∀ x ∈ configurations p σ, ∀ y ∈ configurations p σ, F (x + y) = F x + F y
  /-- `F (S^a x) = S^a F(x)` for `x ∈ H`. -/
  shift_comm : ∀ x ∈ configurations p σ, ∀ a : G, F (shift a x) = shift a (F x)

omit [AddCommGroup G] in
/-- **Uniqueness of the second coordinate** (write-up: proof of `prop:graphprop`, first
paragraph).  If `Y = {y | (0, y) ∈ U}` is trivial, then `(x, y), (x, y') ∈ U` imply `y = y'`. -/
theorem eq_of_mem_of_kernel_trivial {U : AddSubgroup (FamilyPair G)}
    (hY : ∀ y, ((0 : G → UnitAddCircle), y) ∈ U → y = 0) {x y y' : G → UnitAddCircle}
    (h : (x, y) ∈ U) (h' : (x, y') ∈ U) : y = y' := by
  have := hY (y - y') (by simpa using U.sub_mem h h')
  exact sub_eq_zero.1 this

/-- The kernel `Y = {y | (0, y) ∈ U}` of a subgroup `U` of pairs (write-up: proof of
`prop:graphprop`). -/
def kernelSubgroup (U : AddSubgroup (FamilyPair G)) : AddSubgroup (G → UnitAddCircle) :=
  U.comap (AddMonoidHom.inr (G → UnitAddCircle) (G → UnitAddCircle))

omit [AddCommGroup G] in
/-- `y ∈ Y` iff `(0, y) ∈ U`. -/
theorem mem_kernelSubgroup {U : AddSubgroup (FamilyPair G)} {y : G → UnitAddCircle} :
    y ∈ kernelSubgroup U ↔ ((0 : G → UnitAddCircle), y) ∈ U := by
  simp [kernelSubgroup]

variable [Fintype G]

/-- **Existence of the second coordinate** (write-up: proof of `prop:graphprop`, first
paragraph).  If `Y` is trivial, the projection `U → H` is injective, hence bijective by (L2)
and the finiteness of `H`; so every `x ∈ H` has some `y` with `(x, y) ∈ U`. -/
theorem exists_mem_of_kernel_trivial {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hY : ∀ y, ((0 : G → UnitAddCircle), y) ∈ U → y = 0) {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) : ∃ y, (x, y) ∈ U := by
  have hfin : Finite (configurations p σ) := finite_configurations hD.prime.two_le σ
  let π : U → configurations p σ := fun xy => ⟨xy.1.1, (hD.le_prod xy.2).1⟩
  have hinj : Function.Injective π := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ h
    simp only [π, Subtype.mk.injEq] at h
    subst h
    have := eq_of_mem_of_kernel_trivial hY h₁ h₂
    subst this
    rfl
  obtain ⟨⟨⟨x', y⟩, hxy⟩, hπ⟩ := (hinj.bijective_of_nat_card_le hD.card_le).2 ⟨x, hx⟩
  simp only [π, Subtype.mk.injEq] at hπ
  subst hπ
  exact ⟨y, hxy⟩

/-- `(x, F x) ∈ U` for `x ∈ H` when `Y` is trivial, where `F = graphFun U`. -/
theorem graphFun_mem_of_kernel_trivial {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hY : ∀ y, ((0 : G → UnitAddCircle), y) ∈ U → y = 0) {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) : (x, graphFun (U : Set (FamilyPair G)) x) ∈ U := by
  have hex : ∃ y, (x, y) ∈ (U : Set (FamilyPair G)) := exists_mem_of_kernel_trivial hD hY hx
  unfold graphFun
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **A trivial kernel gives a graph** (write-up: proof of `prop:graphprop`, first
paragraph).  If `Y = {y | (0, y) ∈ U}` is trivial, then the projection `U → H` is injective,
hence bijective by (L2) (and finiteness of `H`, `lem:Hgroup`(b)); so `U` is the graph of a
homomorphism commuting with the shifts by (L1). -/
theorem isGraphHom_graphFun_of_kernel_trivial {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hY : ∀ y, ((0 : G → UnitAddCircle), y) ∈ U → y = 0) :
    IsGraphHom p σ U (graphFun (U : Set (FamilyPair G))) := by
  have hmem := fun {x} (hx : x ∈ configurations p σ) => graphFun_mem_of_kernel_trivial hD hY hx
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hx := (hD.le_prod h).1
      exact ⟨hx, eq_of_mem_of_kernel_trivial hY h (hmem hx)⟩
    · rintro ⟨hx, rfl⟩
      exact hmem hx
  · intro x hx y hy
    have h1 := U.add_mem (hmem hx) (hmem hy)
    exact (eq_of_mem_of_kernel_trivial hY (hmem (add_mem hx hy)) h1)
  · intro x hx a
    have h1 := hD.shift_mem _ _ (hmem hx) a
    exact eq_of_mem_of_kernel_trivial hY (hmem (shift_mem_configurations hx a)) h1

/-- **The case `r = 1`** (write-up: proof of `prop:graphprop`, first paragraph).  If `r = 1`,
`Y` is trivial and `i₀, j₀` are as in (L4), then `U` is the graph of `S^{i₀} + S^{j₀}`. -/
theorem coe_eq_twoShiftGraph_of_kernel_trivial {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum 1 ε p σ U)
    (hY : ∀ y, ((0 : G → UnitAddCircle), y) ∈ U → y = 0) (i₀ j₀ : G)
    (hL4 : ∀ x ∈ configurations p σ, (∀ g b : G, 1 • b = 0 → x (g + b) = x g) →
      (x, shift i₀ x + shift j₀ x) ∈ U) :
    (U : Set (FamilyPair G)) = twoShiftGraph p σ i₀ j₀ := by
  have hF := isGraphHom_graphFun_of_kernel_trivial hD hY
  rw [hF.graph_eq]
  ext ⟨x, y⟩
  simp only [twoShiftGraph, Set.mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have h2 := hL4 x hx (fun g b hb => by rw [one_smul] at hb; rw [hb, add_zero])
  have h1 := graphFun_mem_of_kernel_trivial hD hY hx
  rw [eq_of_mem_of_kernel_trivial hY h1 h2]

/-- **A uniform random element of the kernel** (write-up: proof of `prop:graphprop`,
second paragraph).  If `Y = {y | (0, y) ∈ U} ≠ {0}`, let `w` be uniformly distributed on
`Y` and `z = 0`.  Then `(z, w)` has the properties (i), (ii) of `lem:main` with `κ = 0`, and
`w_0` is uniformly distributed on the finite subgroup `L_h` (the image of `y ↦ y_0`), where
`h ≥ 2`. -/
theorem exists_kernel_randomElement {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hY : ∃ y, ((0 : G → UnitAddCircle), y) ∈ U ∧ y ≠ 0) :
    ∃ (h : ℕ) (μ : ProbabilityMeasure (FamilyPair G)), 2 ≤ h ∧
      IsShiftInvariantRandomElement (U : Set (FamilyPair G)) 0 μ ∧
      secondCoordLaw μ 0 = circleHaar h := by
  classical
  set Y := kernelSubgroup U with hYdef
  -- `Y` is finite
  have hHfin : Finite (configurations p σ) := finite_configurations hD.prime.two_le σ
  have hYfin : (Y : Set (G → UnitAddCircle)).Finite :=
    (Set.toFinite (configurations p σ : Set (G → UnitAddCircle))).subset
      fun y hy => (hD.le_prod (mem_kernelSubgroup.1 hy)).2
  have : Finite Y := hYfin.to_subtype
  have : Fintype Y := Fintype.ofFinite Y
  -- `Y` is shift invariant
  have hshift : ∀ a : G, ∀ y ∈ Y, shift a y ∈ Y := by
    intro a y hy
    have := hD.shift_mem _ _ (mem_kernelSubgroup.1 hy) a
    exact mem_kernelSubgroup.2 this
  -- the image `L` of `y ↦ y_0`
  set ev : Y →+ UnitAddCircle := (Pi.evalAddMonoidHom (fun _ : G => UnitAddCircle) 0).comp
    Y.subtype with hev
  set L := ev.range with hL
  have hLfin : (L : Set UnitAddCircle).Finite := by
    rw [hL, AddMonoidHom.coe_range]; exact Set.finite_range _
  have : Finite L := hLfin.to_subtype
  -- `L ≠ {0}`
  obtain ⟨y₁, hy₁, hy₁ne⟩ := hY
  obtain ⟨g₁, hg₁⟩ : ∃ g, y₁ g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy₁ne (funext hall)
  have hy₂ : shift g₁ y₁ ∈ Y := hshift g₁ y₁ (mem_kernelSubgroup.2 hy₁)
  have hL2 : 2 ≤ Nat.card L := by
    have : Nontrivial L := ⟨⟨0, ⟨ev ⟨shift g₁ y₁, hy₂⟩, ⟨_, rfl⟩⟩, by
      intro h0
      have := congrArg Subtype.val h0
      simp only [ZeroMemClass.coe_zero] at this
      apply hg₁
      have e : ev ⟨shift g₁ y₁, hy₂⟩ = y₁ g₁ := by simp [hev, shift]
      rw [← e, ← this]⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.2 this
  refine ⟨Nat.card L, ?_⟩
  -- the uniform distribution on `{0} × Y`
  set ν : Measure Y := ProbabilityTheory.uniformOn (Set.univ : Set Y) with hν
  set f : Y → FamilyPair G := fun y => (0, y.1) with hf
  have hfm : Measurable f := measurable_of_countable f
  have hrange : MeasurableSet (Set.range f) := (Set.finite_range f).measurableSet
  set μ : ProbabilityMeasure (FamilyPair G) := ⟨ν.map f, inferInstance⟩ with hμ
  refine ⟨μ, hL2, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- concentrated on `U`
    filter_upwards [ae_map_mem_range hrange hfm.aemeasurable] with xy hxy
    obtain ⟨y, rfl⟩ := hxy
    exact mem_kernelSubgroup.1 y.2
  · -- shift invariance
    intro a
    let τ : Y ≃ Y :=
      { toFun := fun y => ⟨shift a y.1, hshift a y.1 y.2⟩
        invFun := fun y => ⟨shift (-a) y.1, hshift (-a) y.1 y.2⟩
        left_inv := fun y => by ext g; simp [shift]
        right_inv := fun y => by ext g; simp [shift] }
    apply Subtype.ext
    change (ν.map f).map (diagShift a) = ν.map f
    rw [Measure.map_map (measurable_diagShift a) hfm]
    have hcomp : diagShift a ∘ f = f ∘ τ := by
      funext y
      simp only [Function.comp_apply, diagShift, hf, τ, Equiv.coe_fn_mk]
      rfl
    rw [hcomp, ← Measure.map_map hfm (measurable_of_countable τ), hν,
      map_uniformOn_univ_of_equiv τ]
  · -- `z = 0`
    filter_upwards [ae_map_mem_range hrange hfm.aemeasurable] with xy hxy
    obtain ⟨y, rfl⟩ := hxy
    intro g
    simp [hf]
  · -- the law of `w_0`
    apply eq_of_forall_circleFourierCoeff_eq
    intro b
    rw [circleFourierCoeff_circleHaar]
    have hπ : Measurable fun xy : FamilyPair G => xy.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    unfold circleFourierCoeff secondCoordLaw
    rw [ProbabilityMeasure.toMeasure_map]
    change ∫ u, fourier b u ∂((ν.map f).map fun xy => xy.2 0) = _
    rw [Measure.map_map hπ hfm, integral_map (hπ.comp hfm).aemeasurable
      (fourier b).continuous.aestronglyMeasurable, hν, integral_uniformOn_univ]
    -- the character `y ↦ e(b y_0)` of `Y`
    let χ : AddChar Y ℂ :=
      { toFun := fun y => fourier b (y.1 0)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun y y' => by
          simp only [AddSubgroup.coe_add, Pi.add_apply]
          exact fourier_add_arg b _ _ }
    have hsum : ∑ y : Y, fourier b ((f y).2 0) = ∑ y, χ y := rfl
    simp only [Function.comp_apply]
    rw [hsum, AddChar.sum_eq_ite]
    have hχ : χ = 0 ↔ ((Nat.card L : ℕ) : ℤ) ∣ b := by
      rw [AddChar.eq_zero_iff, ← forall_zsmul_eq_zero_iff_dvd L (by omega) b]
      constructor
      · rintro H u ⟨y, rfl⟩
        exact (fourier_eq_one_iff b _).1 (H y)
      · intro H y
        exact (fourier_eq_one_iff b _).2 (H _ ⟨y, rfl⟩)
    have hcard : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases hb : ((Nat.card L : ℕ) : ℤ) ∣ b
    · rw [ite_eq_left (hχ.2 hb), ite_eq_left hb, Complex.real_smul]
      push_cast
      exact inv_mul_cancel₀ hcard
    · rw [ite_eq_right (fun h => hb (hχ.1 h)), ite_eq_right hb, smul_zero]

/-- **The kernel is trivial for large `p` and small defect** (write-up: proof of
`prop:graphprop`, second paragraph).  For every `r ≥ 1` there are `p₁(r)` and
`ε₁(r) > 0` such that `Y = {y | (0, y) ∈ U} = {0}` for every lifting datum of index `r` and
defect `ε₁(r)` with `p ≥ p₁(r)`.  (By contradiction: a sequence of counterexamples, the
random elements of `exists_kernel_randomElement`, a subsequence along which `h_ν` is
constant or tends to `∞` (`lem:haar`(a)), and `main_lemma`.) -/
theorem kernel_trivial_of_large (r : ℕ) (hr : 1 ≤ r) :
    ∃ (p₁ : ℕ) (ε₁ : ℝ), 0 < ε₁ ∧
      ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G)
        (U : AddSubgroup (FamilyPair G)), p₁ ≤ p → IsLiftingDatum r ε₁ p σ U →
          ∀ y, ((0 : G → UnitAddCircle), y) ∈ U → y = 0 := by
  suffices hseq : ∀ D : ℕ → BundledLiftingDatum r, Tendsto (fun ν => (D ν).p) atTop atTop →
      Tendsto (fun ν => (D ν).ε) atTop (𝓝 0) →
        ∃ ν, ∀ y, ((0 : (D ν).G → UnitAddCircle), y) ∈ (D ν).U → y = 0 by
    obtain ⟨p₀, ε₀, hε₀, H⟩ := exists_bounds_of_forall_seq r
      (fun D => ∀ y, ((0 : D.G → UnitAddCircle), y) ∈ D.U → y = 0) hseq
    exact ⟨p₀, ε₀, hε₀, fun p G _ _ σ U hp hD => H ⟨G, p, σ, U, ε₀, hD⟩ hp le_rfl⟩
  intro D hp hε
  by_contra hall
  push Not at hall
  -- for every `ν` a nonzero `y` with `(0, y) ∈ U_ν`
  have hY : ∀ ν, ∃ y, ((0 : (D ν).G → UnitAddCircle), y) ∈ (D ν).U ∧ y ≠ 0 := by
    intro ν
    obtain ⟨y, hy, hne⟩ := hall ν
    exact ⟨y, hy, hne⟩
  choose h μ hh2 hμ hlaw using fun ν => exists_kernel_randomElement (D ν).isLiftingDatum (hY ν)
  -- apply the main lemma along a subsequence
  have key : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ h' : ℕ,
      Tendsto (fun ν => circleHaar (h (φ ν))) atTop (𝓝 (circleHaar h')) → h' = 1 := by
    intro φ hφ h' hlim
    refine main_lemma r hr (D ∘ φ) (fun _ => 0) (fun ν => μ (φ ν)) (fun ν => hμ (φ ν))
      (hp.comp hφ.tendsto_atTop) (hε.comp hφ.tendsto_atTop) tendsto_const_nhds h' ?_
    simpa [hlaw] using hlim
  by_cases htend : Tendsto h atTop atTop
  · have := key id strictMono_id 0 (tendsto_circleHaar_of_tendsto_atTop htend)
    omega
  · -- `h` is bounded along a subsequence, hence constant along a further one
    rw [tendsto_atTop] at htend
    push Not at htend
    obtain ⟨b, hb⟩ := htend
    have hfreq : ∃ᶠ ν in atTop, h ν < b := by
      refine hb.mono fun ν hν => ?_
      simpa using hν
    obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun ν => (⟨h (φ ν), hφb ν⟩ : Fin b))
    have hfreq' : ∃ᶠ ν in atTop, h (φ ν) = c := by
      rw [Nat.frequently_atTop_iff_infinite]
      have := Set.infinite_coe_iff.1 hc
      refine this.mono fun ν hν => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hν
      simp only [Set.mem_ofPred_eq]
      rw [← hν]
    obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hfreq'
    have := key (φ ∘ ψ) (hφ.comp hψ) c (by
      simp only [Function.comp_apply, hψc]
      exact tendsto_const_nhds)
    have h2 := hh2 (φ (ψ 0))
    rw [hψc 0] at h2
    omega

/-- **Graph property** (write-up: `prop:graphprop`).  For every `r ≥ 1` there are `p₁(r)`
and `ε₁(r) > 0` such that for every lifting datum `(p, G, σ, U)` of index `r` and defect
`ε₁(r)` with `p ≥ p₁(r)`, `U` is the graph of a homomorphism `F : H → H` commuting with all
shifts (namely `F = graphFun U` on `H`); and if `r = 1` and `i₀, j₀` are as in (L4), then
`F = S^{i₀} + S^{j₀}`, i.e. `U` is the graph of `S^{i₀} + S^{j₀}`. -/
theorem graph_property (r : ℕ) (hr : 1 ≤ r) :
    ∃ (p₁ : ℕ) (ε₁ : ℝ), 0 < ε₁ ∧
      ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G)
        (U : AddSubgroup (FamilyPair G)), p₁ ≤ p → IsLiftingDatum r ε₁ p σ U →
          IsGraphHom p σ U (graphFun (U : Set (FamilyPair G))) ∧
          (r = 1 → ∀ i₀ j₀ : G, (∀ x ∈ configurations p σ,
              (∀ g b : G, r • b = 0 → x (g + b) = x g) → (x, shift i₀ x + shift j₀ x) ∈ U) →
            (U : Set (FamilyPair G)) = twoShiftGraph p σ i₀ j₀) := by
  obtain ⟨p₁, ε₁, hε₁, hK⟩ := kernel_trivial_of_large r hr
  refine ⟨p₁, ε₁, hε₁, fun p G _ _ σ U hp hD => ⟨?_, ?_⟩⟩
  · exact isGraphHom_graphFun_of_kernel_trivial hD (hK p G σ U hp hD)
  · rintro rfl i₀ j₀ hL4
    exact coe_eq_twoShiftGraph_of_kernel_trivial hD (hK p G σ U hp hD) i₀ j₀ hL4

end DembowskiOstrom
