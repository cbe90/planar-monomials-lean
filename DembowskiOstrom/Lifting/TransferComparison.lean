module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Configurations.Smoothed

@[expose] public section

/-!
# The inequality for the circulant: comparison of two primes

Write-up: `lifting.tex`, Section "The inequality for the circulant", proof of
`prop:transfer`, steps "A map from `ℤ/t_νℤ` to `ℤ/t_*ℤ`", "A configuration" and
"Conclusion" (equations `eq:goodprob`, `eq:deltachoice`, `eq:nojump`, `eq:firstdigit`,
`eq:transferineq`).

Notation.
* `shapeCoeff cs hs` is the coefficient family of `∑_{i<s} c_i S^{h_i}`
  (`eq:commonshape`); the `h_i` need not be distinct.
* `transferPhase t t' q V g = ℓ_g = ⌊t' {V + q g/t}⌋ ∈ ℤ/t'ℤ` (here `t' = t_*`).
* `IsGoodPhase … V g`: `ℓ_{g+h_i} = ℓ_g + h_{i,*}` for all `i`.
* `transferDigits p t t' q x V g = a_g = ⌊p {x_{ℓ_g}}⌋`; `ζ = Λ(a)`.
* The approximation hypothesis `eq:approx` reads
  `‖q h_i/t - h_{i,*}/t'‖ < η/t'` in `ℝ/ℤ`.
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- The coefficient family `c` of the circulant `∑_{i<s} c_i S^{h_i}`, i.e.
`c_a = ∑_{i : h_i = a} c_i` (write-up: `eq:commonshape`). -/
def shapeCoeff {G : Type*} [DecidableEq G] {s : ℕ} (cs : Fin s → ℤ) (hs : Fin s → G) :
    G → ℤ :=
  fun a => ∑ i, if hs i = a then cs i else 0

/-- `ℓ_g = ⌊t' {V + q g/t}⌋`, regarded as an element of `ℤ/t'ℤ` (write-up: proof of
`prop:transfer`, step "A map from `ℤ/t_νℤ` to `ℤ/t_*ℤ`"; `g/t` uses the representative
`g.val`). -/
noncomputable def transferPhase (t t' : ℕ) (q : ℤ) (V : ℝ) (g : ZMod t) : ZMod t' :=
  ((⌊(t' : ℝ) * Int.fract (V + q * (g.val : ℝ) / t)⌋ : ℤ) : ZMod t')

/-- `g` is good for `V`: `ℓ_{g+h_i} = ℓ_g + h_{i,*}` for `1 ≤ i ≤ s` (write-up: proof of
`prop:transfer`). -/
def IsGoodPhase (t t' : ℕ) {s : ℕ} (q : ℤ) (hs : Fin s → ZMod t) (hs' : Fin s → ZMod t')
    (V : ℝ) (g : ZMod t) : Prop :=
  ∀ i, transferPhase t t' q V (g + hs i) = transferPhase t t' q V g + hs' i

/-- The digits `a_g = ⌊p {x_{ℓ_g}}⌋` (write-up: proof of `prop:transfer`, step "A
configuration"). -/
noncomputable def transferDigits (p t t' : ℕ) (q : ℤ) (x : ZMod t' → ℝ) (V : ℝ) (g : ZMod t) :
    ℤ :=
  ⌊(p : ℝ) * Int.fract (x (transferPhase t t' q V g))⌋

/-- `‖t‖ ≤ |t|` for the class of a real number `t` in `ℝ/ℤ`. -/
theorem norm_coe_real_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  have := round_le t 0
  simpa using this

/-- If `δ ≤ ‖y‖` in `ℝ/ℤ`, then `δ ≤ {y} ≤ 1 - δ` (write-up: proof of `prop:transfer`,
`eq:deltachoice`). -/
theorem le_fract_of_le_norm {y δ : ℝ} (h : δ ≤ ‖(y : UnitAddCircle)‖) :
    δ ≤ Int.fract y ∧ Int.fract y ≤ 1 - δ := by
  rw [UnitAddCircle.norm_eq] at h
  have h1 := round_le y ⌊y⌋
  have h2 := round_le y (⌊y⌋ + 1)
  have hf := Int.self_sub_floor y
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  constructor
  · rw [← hf]
    have : |y - (⌊y⌋ : ℝ)| = y - ⌊y⌋ := abs_of_nonneg (by linarith)
    linarith
  · have : |y - ((⌊y⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract y := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith

/-- The projection `ℝ → ℝ/ℤ` commutes with integer linear combinations. -/
theorem coe_sum_zsmul_unitAddCircle {ι : Type*} [Fintype ι] (c : ι → ℤ) (y : ι → ℝ) :
    ((∑ i, c i • y i : ℝ) : UnitAddCircle) = ∑ i, c i • ((y i : ℝ) : UnitAddCircle) := by
  have := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (fun i => c i • y i)
    Finset.univ
  simp only [map_zsmul] at this
  exact this

/-- The circulant `∑_i c_i S^{h_i}`: `(Γ y)_g = ∑_i c_i y_{g + h_i}`. -/
theorem circulant_shapeCoeff_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (cs : Fin s → ℤ) (hs : Fin s → G) {M : Type*} [AddCommGroup M] (y : G → M)
    (g : G) : circulant (shapeCoeff cs hs) y g = ∑ i, cs i • y (g + hs i) := by
  unfold circulant shapeCoeff
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (hs i)]
  · simp
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha), zero_smul]
  · simp

/-- `⌊t' {x}⌋ = k` for `x ∈ (k/t', (k+1)/t')`, `k < t'`. -/
theorem floor_mul_fract_eq {t' k : ℕ} (hk : k < t') {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) / t') (((k : ℝ) + 1) / t')) :
    ⌊(t' : ℝ) * Int.fract x⌋ = k := by
  have ht : (0 : ℝ) < t' := by exact_mod_cast (show 0 < t' by omega)
  obtain ⟨h1, h2⟩ := hx
  rw [div_lt_iff₀ ht] at h1
  rw [lt_div_iff₀ ht] at h2
  have hk1 : ((k : ℝ) + 1) ≤ t' := by exact_mod_cast hk
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ k * 1 := by positivity
    nlinarith
  have hx1 : x < 1 := by nlinarith
  rw [Int.fract_eq_self.2 ⟨hx0, hx1⟩, Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith

/-- **Averages of `l ↦ f(⌊t' {y}⌋)` over a period** (write-up: proof of `prop:transfer`,
`eq:goodprob`: `ℓ_g` is uniformly distributed).  For every `a ∈ ℝ`,
`∫_0^1 f(⌊t' {V + a}⌋) dV = t'⁻¹ ∑_l f(l)`. -/
theorem integral_floor_mul_fract_add (t' : ℕ) [NeZero t'] (f : ZMod t' → ℝ) (a : ℝ) :
    ∫ V in Set.Ico (0 : ℝ) 1, f (((⌊(t' : ℝ) * Int.fract (V + a)⌋ : ℤ) : ZMod t')) =
      (∑ l, f l) / t' := by
  have ht : (0 : ℝ) < t' := by exact_mod_cast NeZero.pos t'
  set F : ℝ → ℝ := fun y => f (((⌊(t' : ℝ) * Int.fract y⌋ : ℤ) : ZMod t')) with hF
  have hper : Function.Periodic F 1 := by
    intro y
    simp only [hF, Int.fract_add_one]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ V in (0 : ℝ)..1, F (V + a) = _
  rw [intervalIntegral.integral_comp_add_right F a,
    show (1 : ℝ) + a = 0 + a + 1 by ring, hper.intervalIntegral_add_eq (0 + a) 0, zero_add]
  -- the pieces `(k/t', (k+1)/t')`
  have hpiece : ∀ k < t', ∫ x in ((k : ℕ) : ℝ) / t'..(((k + 1 : ℕ) : ℝ)) / t', F x =
      f ((k : ℕ) : ZMod t') / t' := by
    intro k hk
    have hle : ((k : ℕ) : ℝ) / t' ≤ (((k + 1 : ℕ) : ℝ)) / t' := by
      apply div_le_div_of_nonneg_right _ ht.le; push_cast; linarith
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => f ((k : ℕ) : ZMod t'))]
    · rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      push_cast
      rw [max_eq_left (by rw [← sub_div]; exact div_nonneg (by linarith) ht.le)]
      field_simp
      ring
    · intro x hx
      simp only [hF]
      push_cast at hx
      rw [floor_mul_fract_eq hk hx, Int.cast_natCast]
  have hint : ∀ k < t', IntervalIntegrable F volume (((k : ℕ) : ℝ) / t')
      ((((k + 1 : ℕ) : ℕ) : ℝ) / t') := by
    intro k hk
    have hle : ((k : ℕ) : ℝ) / t' ≤ (((k + 1 : ℕ) : ℝ)) / t' := by
      apply div_le_div_of_nonneg_right _ ht.le; push_cast; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (integrableOn_const (C := f ((k : ℕ) : ZMod t'))
      (hs := measure_Ioo_lt_top.ne)).congr_fun ?_ measurableSet_Ioo
    intro x hx
    simp only [hF]
    push_cast at hx
    rw [floor_mul_fract_eq hk hx, Int.cast_natCast]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := F) (μ := volume) (a := fun k : ℕ => (k : ℝ) / t') (n := t') hint
  simp only [Nat.cast_zero, zero_div, div_self ht.ne'] at hsum
  rw [← hsum, Finset.sum_congr rfl fun k hk => hpiece k (Finset.mem_range.1 hk), ← Finset.sum_div]
  congr 1
  -- reindex `range t'` by `ZMod t'`
  refine Finset.sum_nbij' (fun k => (k : ZMod t')) (fun l => l.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro l _; exact Finset.mem_range.2 (ZMod.val_lt l)
  · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
  · intro l _; exact ZMod.natCast_zmod_val l
  · intro k _; rfl

/-- `V ↦ ⌊t' {V + q g/t}⌋` is measurable. -/
theorem measurable_floor_transferPhase (t t' : ℕ) (q : ℤ) (g : ZMod t) :
    Measurable fun V : ℝ => ⌊(t' : ℝ) * Int.fract (V + q * (g.val : ℝ) / t)⌋ :=
  Measurable.floor ((Measurable.fract (measurable_id.add_const _)).const_mul _)

/-- `V ↦ f(ℓ_g(V))` is measurable. -/
theorem measurable_comp_transferPhase (t t' : ℕ) (q : ℤ) (g : ZMod t) (f : ZMod t' → ℝ) :
    Measurable fun V => f (transferPhase t t' q V g) :=
  (measurable_of_countable (fun z : ℤ => f (z : ZMod t'))).comp
    (measurable_floor_transferPhase t t' q g)

/-- `{V | ℓ_g(V) = l}` is measurable. -/
theorem measurableSet_transferPhase_eq (t t' : ℕ) (q : ℤ) (g : ZMod t) (l : ZMod t') :
    MeasurableSet {V | transferPhase t t' q V g = l} :=
  measurable_floor_transferPhase t t' q g (Set.to_countable {z : ℤ | (z : ZMod t') = l}).measurableSet

/-- `{V | g is good for V}` is measurable. -/
theorem measurableSet_isGoodPhase (t t' : ℕ) [NeZero t'] {s : ℕ} (q : ℤ) (hs : Fin s → ZMod t)
    (hs' : Fin s → ZMod t') (g : ZMod t) : MeasurableSet {V | IsGoodPhase t t' q hs hs' V g} := by
  have : {V | IsGoodPhase t t' q hs hs' V g} = ⋂ i, ⋃ l : ZMod t',
      ({V | transferPhase t t' q V g = l} ∩
        {V | transferPhase t t' q V (g + hs i) = l + hs' i}) := by
    ext V
    simp only [IsGoodPhase, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    exact forall_congr' fun i => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨l, hl, h⟩ => hl ▸ h⟩
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun l =>
    (measurableSet_transferPhase_eq t t' q g l).inter
      (measurableSet_transferPhase_eq t t' q (g + hs i) (l + hs' i))

/-- **Averages of `1`-periodic functions over `[0,1)` are translation invariant.** -/
theorem setIntegral_Ico_comp_add_of_periodic {F : ℝ → ℝ} (hF : Function.Periodic F 1)
    (a : ℝ) : ∫ V in Set.Ico (0 : ℝ) 1, F (V + a) = ∫ y in Set.Ico (0 : ℝ) 1, F y := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right F a,
    show (1 : ℝ) + a = 0 + a + 1 by ring, hF.intervalIntegral_add_eq (0 + a) 0, zero_add,
    intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

/-- **`∫_0^1 G(n y) dy = ∫_0^1 G`** for a bounded measurable `1`-periodic `G` and `n ≥ 1`. -/
theorem setIntegral_Ico_comp_mul_of_periodic {G : ℝ → ℝ} (hG : Function.Periodic G 1)
    (hGm : Measurable G) {C : ℝ} (hGb : ∀ y, |G y| ≤ C) (n : ℕ) [NeZero n] :
    ∫ y in Set.Ico (0 : ℝ) 1, G (n * y) = ∫ u in Set.Ico (0 : ℝ) 1, G u := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hint : ∀ t₁ t₂, IntervalIntegrable G volume t₁ t₂ := by
    intro t₁ t₂
    rw [intervalIntegrable_iff, Set.uIoc]
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hGm.aestronglyMeasurable
      (M := C) (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGb y)
  have h1 := hG.intervalIntegral_add_zsmul_eq (n : ℤ) 0 hint
  rw [zero_add, zero_add, zsmul_eq_mul, mul_one, Int.cast_natCast, zsmul_eq_mul,
    Int.cast_natCast] at h1
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (hc := hn.ne'), mul_zero, mul_one, h1, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ico_eq_integral_Ioc]

/-- `⌊n {y}⌋ ≡ ⌊n y⌋ (mod n)`. -/
theorem floor_mul_fract_cast_eq (n : ℕ) (y : ℝ) :
    ((⌊(n : ℝ) * Int.fract y⌋ : ℤ) : ZMod n) = ((⌊(n : ℝ) * y⌋ : ℤ) : ZMod n) := by
  have : (n : ℝ) * Int.fract y = (n : ℝ) * y + ((-(n * ⌊y⌋) : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor]; push_cast; ring
  rw [this, Int.floor_add_intCast]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- **The key step of `eq:goodprob`**: if `q h/t = h_*/t' + β` modulo `1` and
`0 ≤ {t' (V + q g/t)} + t' β < 1`, then `ℓ_{g+h} = ℓ_g + h_*`. -/
theorem transferPhase_add_eq {t t' : ℕ} [NeZero t] [NeZero t'] (q : ℤ) (g h : ZMod t)
    (h' : ZMod t') (V : ℝ) (m : ℤ)
    (hf : 0 ≤ Int.fract ((t' : ℝ) * (V + q * (g.val : ℝ) / t)) +
        t' * ((q * h.val : ℝ) / t - (h'.val : ℝ) / t' - m))
    (hf' : Int.fract ((t' : ℝ) * (V + q * (g.val : ℝ) / t)) +
        t' * ((q * h.val : ℝ) / t - (h'.val : ℝ) / t' - m) < 1) :
    transferPhase t t' q V (g + h) = transferPhase t t' q V g + h' := by
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  have ht' : (0 : ℝ) < t' := by exact_mod_cast NeZero.pos t'
  unfold transferPhase
  rw [floor_mul_fract_cast_eq, floor_mul_fract_cast_eq]
  set y : ℝ := V + q * (g.val : ℝ) / t with hy
  set β : ℝ := (q * h.val : ℝ) / t - (h'.val : ℝ) / t' - m with hβ
  set k : ℕ := (g.val + h.val) / t with hk
  have hval : ((g + h).val : ℝ) = g.val + h.val - t * k := by
    have h1 := Nat.mod_add_div (g.val + h.val) t
    rw [ZMod.val_add]
    have h2 : (((g.val + h.val) % t : ℕ) : ℝ) + t * k = g.val + h.val := by
      rw [hk]; exact_mod_cast h1
    linarith
  -- `t' y' = t' y + t' β + (h_* + t'(m - q k))`
  have hy' : (t' : ℝ) * (V + q * ((g + h).val : ℝ) / t) =
      (t' * y + t' * β) + ((h'.val + t' * (m - q * k) : ℤ) : ℝ) := by
    rw [hval, hy, hβ]
    push_cast
    field_simp
    ring
  have hfl : ⌊(t' : ℝ) * y + t' * β⌋ = ⌊(t' : ℝ) * y⌋ := by
    have : (t' : ℝ) * y + t' * β = (Int.fract ((t' : ℝ) * y) + t' * β) + ⌊(t' : ℝ) * y⌋ := by
      rw [← Int.self_sub_floor]; ring
    rw [this, Int.floor_add_intCast, Int.floor_eq_zero_iff.2 ⟨hf, hf'⟩, zero_add]
  rw [hy', Int.floor_add_intCast, hfl]
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

/-- **The measure of `{V ∈ [0,1) : {t'(V + a)} ∈ J}` is `|J ∩ [0,1)|`** (write-up: proof of
`prop:transfer`, `eq:goodprob`: `f_g = {t' φ_g}` is uniformly distributed). -/
theorem measureReal_Ico_inter_fract_mem (t' : ℕ) [NeZero t'] (a : ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    volume.real (Set.Ico (0 : ℝ) 1 ∩ {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J}) =
      volume.real (J ∩ Set.Ico (0 : ℝ) 1) := by
  have hS : MeasurableSet {V : ℝ | Int.fract ((t' : ℝ) * (V + a)) ∈ J} :=
    (Measurable.fract ((measurable_id.add_const a).const_mul _)) hJ
  set G : ℝ → ℝ := fun u => J.indicator 1 (Int.fract u) with hGdef
  have hGper : Function.Periodic G 1 := fun u => by simp only [hGdef, Int.fract_add_one]
  have hGm : Measurable G := (measurable_one.indicator hJ).comp measurable_fract
  have hGb : ∀ u, |G u| ≤ 1 := by
    intro u
    simp only [hGdef]
    by_cases h : Int.fract u ∈ J
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  set F : ℝ → ℝ := fun y => G (t' * y) with hFdef
  have hFper : Function.Periodic F 1 := by
    intro y
    simp only [hFdef, hGdef, mul_add, mul_one]
    rw [Int.fract_add_natCast]
  calc volume.real (Set.Ico (0 : ℝ) 1 ∩ {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J})
      = ∫ V in Set.Ico (0 : ℝ) 1, F (V + a) := by
        rw [Set.inter_comm, ← measureReal_restrict_apply hS, ← integral_indicator_one hS]
        refine integral_congr_ae (Eventually.of_forall fun V => ?_)
        simp only [hFdef, hGdef]
        by_cases h : Int.fract ((t' : ℝ) * (V + a)) ∈ J
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show V ∈
            {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J} from h)]
          rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show V ∉
            {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J} from h)]
    _ = ∫ y in Set.Ico (0 : ℝ) 1, F y := setIntegral_Ico_comp_add_of_periodic hFper a
    _ = ∫ u in Set.Ico (0 : ℝ) 1, G u := setIntegral_Ico_comp_mul_of_periodic hGper hGm hGb t'
    _ = ∫ u in Set.Ico (0 : ℝ) 1, J.indicator 1 u := by
        refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
        simp only [hGdef, Int.fract_eq_self.2 hu]
    _ = volume.real (J ∩ Set.Ico (0 : ℝ) 1) := by
        rw [integral_indicator_one hJ, measureReal_restrict_apply hJ]

variable {t t' : ℕ} [NeZero t] [NeZero t']

omit [NeZero t] in
/-- **`ℓ_g` is uniformly distributed** (write-up: proof of `prop:transfer`, first part of
`eq:goodprob`).  For `V` uniform on `[0,1)` and every `g`, `ℓ_g` is uniform on `ℤ/t'ℤ`:
`∫_{[0,1)} f(ℓ_g(V)) dV = t'⁻¹ ∑_l f(l)`. -/
theorem integral_comp_transferPhase (q : ℤ) (g : ZMod t) (f : ZMod t' → ℝ) :
    ∫ V in Set.Ico (0 : ℝ) 1, f (transferPhase t t' q V g) = (∑ l, f l) / t' := by
  exact integral_floor_mul_fract_add t' f _

/-- **Most `V` are good** (write-up: proof of `prop:transfer`, second part of
`eq:goodprob`).  Under `eq:approx`, `ℙ(g is not good for V) ≤ s η`. -/
theorem volume_not_isGoodPhase_le {s : ℕ} (q : ℤ) (hs : Fin s → ZMod t)
    (hs' : Fin s → ZMod t') {η : ℝ} (_hη : 0 < η)
    (happrox : ∀ i, ‖(((q * (hs i).val : ℝ) / t - ((hs' i).val : ℝ) / t' : ℝ) : UnitAddCircle)‖ <
      η / t') (g : ZMod t) :
    volume (Set.Ico (0 : ℝ) 1 ∩ {V | ¬ IsGoodPhase t t' q hs hs' V g}) ≤
      ENNReal.ofReal (s * η) := by
  have ht' : (0 : ℝ) < t' := by exact_mod_cast NeZero.pos t'
  set a : ℝ := q * (g.val : ℝ) / t with ha
  have hi : ∀ i, volume (Set.Ico (0 : ℝ) 1 ∩
      {V | transferPhase t t' q V (g + hs i) ≠ transferPhase t t' q V g + hs' i}) ≤
        ENNReal.ofReal η := by
    intro i
    set A : ℝ := (q * (hs i).val : ℝ) / t - ((hs' i).val : ℝ) / t' with hA
    set β : ℝ := A - round A with hβ
    have hβη : |(t' : ℝ) * β| < η := by
      have := happrox i
      rw [UnitAddCircle.norm_eq] at this
      rw [abs_mul, abs_of_pos ht']
      rw [lt_div_iff₀ ht'] at this
      linarith
    set J : Set ℝ := Set.Ico 0 (-((t' : ℝ) * β)) ∪ Set.Ico (1 - t' * β) 1 with hJ
    have hJm : MeasurableSet J := measurableSet_Ico.union measurableSet_Ico
    have hsub : Set.Ico (0 : ℝ) 1 ∩
        {V | transferPhase t t' q V (g + hs i) ≠ transferPhase t t' q V g + hs' i} ⊆
        Set.Ico (0 : ℝ) 1 ∩ {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J} := by
      rintro V ⟨hV, hbad⟩
      refine ⟨hV, ?_⟩
      by_contra hJV
      apply hbad
      have h0 := Int.fract_nonneg ((t' : ℝ) * (V + a))
      have h1 := Int.fract_lt_one ((t' : ℝ) * (V + a))
      have e1 : -((t' : ℝ) * β) ≤ Int.fract ((t' : ℝ) * (V + a)) := by
        by_contra hc
        push Not at hc
        exact hJV (Or.inl ⟨h0, hc⟩)
      have e2 : Int.fract ((t' : ℝ) * (V + a)) < 1 - t' * β := by
        by_contra hc
        push Not at hc
        exact hJV (Or.inr ⟨hc, h1⟩)
      exact transferPhase_add_eq q g (hs i) (hs' i) V (round A) (by linarith) (by linarith)
    have hmeas : volume.real (Set.Ico (0 : ℝ) 1 ∩ {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J}) ≤
        η := by
      rw [measureReal_Ico_inter_fract_mem t' a hJm]
      have hJfin : volume J ≠ ⊤ :=
        ((measure_union_le _ _).trans_lt
          (ENNReal.add_lt_top.2 ⟨measure_Ico_lt_top, measure_Ico_lt_top⟩)).ne
      calc volume.real (J ∩ Set.Ico (0 : ℝ) 1) ≤ volume.real J :=
            measureReal_mono Set.inter_subset_left hJfin
        _ ≤ volume.real (Set.Ico 0 (-((t' : ℝ) * β))) + volume.real (Set.Ico (1 - t' * β) 1) :=
            measureReal_union_le _ _
        _ = |(t' : ℝ) * β| := by
            rw [Real.volume_real_Ico, Real.volume_real_Ico]
            rcases le_or_gt 0 ((t' : ℝ) * β) with hb | hb
            · rw [abs_of_nonneg hb, max_eq_right (by linarith), max_eq_left (by linarith)]
              ring
            · rw [abs_of_neg hb, max_eq_left (by linarith), max_eq_right (by linarith)]
              ring
        _ ≤ η := hβη.le
    calc volume (Set.Ico (0 : ℝ) 1 ∩
          {V | transferPhase t t' q V (g + hs i) ≠ transferPhase t t' q V g + hs' i})
        ≤ volume (Set.Ico (0 : ℝ) 1 ∩ {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J}) :=
          measure_mono hsub
      _ = ENNReal.ofReal (volume.real
            (Set.Ico (0 : ℝ) 1 ∩ {V | Int.fract ((t' : ℝ) * (V + a)) ∈ J})) :=
          (ENNReal.ofReal_toReal (measure_ne_top_of_subset Set.inter_subset_left
            measure_Ico_lt_top.ne)).symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hmeas
  have hunion : Set.Ico (0 : ℝ) 1 ∩ {V | ¬ IsGoodPhase t t' q hs hs' V g} =
      ⋃ i, (Set.Ico (0 : ℝ) 1 ∩
        {V | transferPhase t t' q V (g + hs i) ≠ transferPhase t t' q V g + hs' i}) := by
    ext V
    simp [IsGoodPhase, Set.mem_iUnion]
  rw [hunion]
  calc volume (⋃ i, (Set.Ico (0 : ℝ) 1 ∩
        {V | transferPhase t t' q V (g + hs i) ≠ transferPhase t t' q V g + hs' i}))
      ≤ ∑ i, volume (Set.Ico (0 : ℝ) 1 ∩
        {V | transferPhase t t' q V (g + hs i) ≠ transferPhase t t' q V g + hs' i}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin s, ENNReal.ofReal η := Finset.sum_le_sum fun i _ => hi i
    _ = ENNReal.ofReal (s * η) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg s), ENNReal.ofReal_natCast]

/-- **The inequality for one `V`** (write-up: proof of `prop:transfer`, step "A
configuration", `eq:transferineq`).  Let `Γ = ∑ c_i S^{h_i}` on `ℤ/tℤ` with
`{(ζ, Γ ζ) : ζ ∈ H}` satisfying the height inequality with defect `ε`, let `x ∈ ℝ^{ℤ/t'ℤ}`
and `δ ∈ (0, 1/2)` with `δ ≤ ‖x_l‖`, `δ ≤ ‖(Γ_* x)_l‖` (`eq:deltachoice`), where
`Γ_* = ∑ c_i S^{h_{i,*}}`.  With `ζ = Λ(a)`, `a_g = ⌊p {x_{ℓ_g}}⌋`, and `b(V)` the number of
`g` that are not good for `V`:
`t⁻¹ ∑_g ({(Γ_* x)_{ℓ_g}} - {x_{ℓ_g}}) ≤ 1/2 + ε/δ + (∑|c_i| + 1)/(p δ) + 2 b(V)/t`. -/
theorem transfer_pointwise_ineq {s : ℕ} (cs : Fin s → ℤ) (hs : Fin s → ZMod t)
    (hs' : Fin s → ZMod t') {p : ℕ} (hp : p.Prime) (σ : ZMod t) {ε : ℝ}
    (hU : HeightIneqWithDefect ε (circulantGraph p σ (shapeCoeff cs hs)))
    (x : ZMod t' → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hδx : ∀ l, δ ≤ ‖((x l : ℝ) : UnitAddCircle)‖ ∧
      δ ≤ ‖((circulant (shapeCoeff cs hs') x l : ℝ) : UnitAddCircle)‖)
    (q : ℤ) (V : ℝ) :
    (∑ g : ZMod t, (Int.fract (circulant (shapeCoeff cs hs') x (transferPhase t t' q V g)) -
        Int.fract (x (transferPhase t t' q V g)))) / t ≤
      1 / 2 + ε / δ + ((∑ i, (cs i).natAbs : ℕ) + 1 : ℝ) / (p * δ) +
        2 * (Nat.card {g : ZMod t // ¬ IsGoodPhase t t' q hs hs' V g} : ℝ) / t := by
  classical
  have hp2 := hp.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht0 : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  set ℓ := transferPhase t t' q V with hℓ
  set a : ZMod t → ℤ := transferDigits p t t' q x V with ha
  set ζ : ZMod t → UnitAddCircle := value p σ a with hζ
  set M : ℝ := ((∑ i, (cs i).natAbs : ℕ) : ℝ) with hM
  -- the digits
  have ha0 : ∀ g, 0 ≤ a g := fun g => Int.floor_nonneg.2
    (mul_nonneg hp0.le (Int.fract_nonneg _))
  have ha1 : ∀ g, a g ≤ (p : ℤ) - 1 := by
    intro g
    have : a g < p := by
      rw [ha]; unfold transferDigits
      rw [Int.floor_lt]; push_cast
      have := Int.fract_lt_one (x (ℓ g))
      nlinarith
    omega
  have hB : ∃ B : ℤ, ∀ g, |a g| ≤ B :=
    ⟨p, fun g => abs_le.2 ⟨by linarith [ha0 g], by linarith [ha1 g]⟩⟩
  -- `eq:firstdigit`
  have hfirst : ∀ g, ‖ζ g - ((x (ℓ g) : ℝ) : UnitAddCircle)‖ ≤ 1 / p := by
    intro g
    have hI := valueAt_mem_Icc (σ := σ) hp2 ha0 ha1 g
    have hv1 : (a g : ℝ) ≤ p * valueAt p σ a g := by
      have := hI.1; rwa [div_le_iff₀ hp0, mul_comm] at this
    have hv2 : p * valueAt p σ a g ≤ a g + 1 := by
      have := hI.2; rwa [le_div_iff₀ hp0, mul_comm] at this
    have hf1 : (a g : ℝ) ≤ p * Int.fract (x (ℓ g)) := Int.floor_le _
    have hf2 : p * Int.fract (x (ℓ g)) < a g + 1 := Int.lt_floor_add_one _
    have hx : ((x (ℓ g) : ℝ) : UnitAddCircle) = ((Int.fract (x (ℓ g)) : ℝ) : UnitAddCircle) := by
      rw [← Int.self_sub_floor, AddCircle.coe_sub, coe_intCast_unitAddCircle, sub_zero]
    rw [hx, hζ]
    change ‖((valueAt p σ a g : ℝ) : UnitAddCircle) -
      ((Int.fract (x (ℓ g)) : ℝ) : UnitAddCircle)‖ ≤ _
    rw [← AddCircle.coe_sub]
    refine (norm_coe_real_le_abs _).trans (abs_sub_le_iff.2 ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hp0]; linarith
    · rw [le_div_iff₀ hp0]; linarith
  -- `ζ ∈ H` and the height inequality for `(ζ, Γ ζ)`
  have hζH : ζ ∈ configurations p σ := value_mem_configurations hp2 hB
  have hineq := hU ζ (circulant (shapeCoeff cs hs) ζ) ⟨hζH, rfl⟩ δ hδ hδ'
  unfold heightLower heightUpper at hineq
  rw [ZMod.card, ← sub_div, div_le_iff₀ ht0] at hineq
  -- the coordinatewise estimate
  set D : ZMod t → ℝ := fun g => Int.fract (circulant (shapeCoeff cs hs') x (ℓ g)) -
    Int.fract (x (ℓ g)) with hD
  have hMabs : M = ∑ i, |(cs i : ℝ)| := by
    rw [hM, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hcoord : ∀ g, D g - (M + 1) / (p * δ) -
      2 * (if IsGoodPhase t t' q hs hs' V g then 0 else 1) ≤
      fracLower δ (circulant (shapeCoeff cs hs) ζ g) - fracUpper δ (ζ g) := by
    intro g
    have hpos : 0 ≤ (M + 1) / (p * δ) := by positivity
    by_cases hgood : IsGoodPhase t t' q hs hs' V g
    · rw [ite_eq_left hgood, mul_zero, sub_zero]
      have hΓ : ‖circulant (shapeCoeff cs hs) ζ g -
          ((circulant (shapeCoeff cs hs') x (ℓ g) : ℝ) : UnitAddCircle)‖ ≤ M / p := by
        rw [circulant_shapeCoeff_apply, circulant_shapeCoeff_apply, coe_sum_zsmul_unitAddCircle,
          ← Finset.sum_sub_distrib]
        calc ‖∑ i, (cs i • ζ (g + hs i) - cs i • ((x (ℓ g + hs' i) : ℝ) : UnitAddCircle))‖
            ≤ ∑ i, ‖cs i • ζ (g + hs i) - cs i • ((x (ℓ g + hs' i) : ℝ) : UnitAddCircle)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i, |(cs i : ℝ)| * (1 / p) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← smul_sub, ← hgood i]
              refine (norm_zsmul_le _ _).trans ?_
              rw [Int.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hfirst _) (abs_nonneg _)
          _ = M / p := by rw [hMabs, ← Finset.sum_mul]; ring
      have h1 := abs_fracLower_sub_le hδ hδ' (circulant (shapeCoeff cs hs) ζ g)
        ((circulant (shapeCoeff cs hs') x (ℓ g) : ℝ) : UnitAddCircle)
      have h2 := abs_fracUpper_sub_le hδ hδ' (ζ g) ((x (ℓ g) : ℝ) : UnitAddCircle)
      rw [fracLower_eq_frac (ξ := ((circulant (shapeCoeff cs hs') x (ℓ g) : ℝ) : UnitAddCircle))
        (by rw [frac_coe]; exact (le_fract_of_le_norm (hδx (ℓ g)).2).2), frac_coe] at h1
      rw [fracUpper_eq_frac (ξ := ((x (ℓ g) : ℝ) : UnitAddCircle)) hδ
        (by rw [frac_coe]; exact (le_fract_of_le_norm (hδx (ℓ g)).1).1), frac_coe] at h2
      have e1 := (abs_le.1 h1).1
      have e2 := (abs_le.1 h2).2
      have e3 : ‖circulant (shapeCoeff cs hs) ζ g -
          ((circulant (shapeCoeff cs hs') x (ℓ g) : ℝ) : UnitAddCircle)‖ / δ ≤ M / p / δ :=
        div_le_div_of_nonneg_right hΓ hδ.le
      have e4 : ‖ζ g - ((x (ℓ g) : ℝ) : UnitAddCircle)‖ / δ ≤ 1 / p / δ :=
        div_le_div_of_nonneg_right (hfirst g) hδ.le
      have e5 : M / p / δ + 1 / p / δ = (M + 1) / (p * δ) := by field_simp
      simp only [hD]
      linarith
    · rw [ite_eq_right hgood, mul_one]
      have h1 := fracLower_nonneg hδ hδ' (circulant (shapeCoeff cs hs) ζ g)
      have h2 := fracUpper_le_one hδ hδ' (ζ g)
      have h3 := Int.fract_lt_one (circulant (shapeCoeff cs hs') x (ℓ g))
      have h4 := Int.fract_nonneg (x (ℓ g))
      simp only [hD]
      linarith
  -- summation
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hcoord g
  have hb : (Nat.card {g : ZMod t // ¬ IsGoodPhase t t' q hs hs' V g} : ℝ) =
      ∑ g, (if IsGoodPhase t t' q hs hs' V g then (0 : ℝ) else 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : IsGoodPhase t t' q hs hs' V g <;> simp [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [div_le_iff₀ ht0, hb]
  have e : (1 / 2 + ε / δ + (M + 1) / (p * δ) +
      2 * (∑ g, (if IsGoodPhase t t' q hs hs' V g then (0 : ℝ) else 1)) / t) * t =
      (1 / 2 + ε / δ) * t + t * ((M + 1) / (p * δ)) +
        2 * ∑ g, (if IsGoodPhase t t' q hs hs' V g then (0 : ℝ) else 1) := by
    field_simp
  rw [e]
  simp only [hD] at hsum
  linarith

/-- **Comparison of two circulants of the same shape** (write-up: proof of
`prop:transfer`, step "Conclusion", before the limits).  Averaging `eq:transferineq` over
`V ∈ [0,1)` with `integral_comp_transferPhase` and `volume_not_isGoodPhase_le`:
`ht(Γ_* x) - ht(x) ≤ 1/2 + ε/δ + (∑|c_i| + 1)/(p δ) + 2 s η`. -/
theorem transfer_comparison {s : ℕ} (cs : Fin s → ℤ) (hs : Fin s → ZMod t)
    (hs' : Fin s → ZMod t') {p : ℕ} (hp : p.Prime) (σ : ZMod t) {ε : ℝ}
    (hU : HeightIneqWithDefect ε (circulantGraph p σ (shapeCoeff cs hs)))
    (x : ZMod t' → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hδx : ∀ l, δ ≤ ‖((x l : ℝ) : UnitAddCircle)‖ ∧
      δ ≤ ‖((circulant (shapeCoeff cs hs') x l : ℝ) : UnitAddCircle)‖)
    (q : ℤ) {η : ℝ} (hη : 0 < η)
    (happrox : ∀ i, ‖(((q * (hs i).val : ℝ) / t - ((hs' i).val : ℝ) / t' : ℝ) : UnitAddCircle)‖ <
      η / t') :
    realHeight (circulant (shapeCoeff cs hs') x) - realHeight x ≤
      1 / 2 + ε / δ + ((∑ i, (cs i).natAbs : ℕ) + 1 : ℝ) / (p * δ) + 2 * s * η := by
  classical
  have ht0 : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  have ht0' : (0 : ℝ) < t' := by exact_mod_cast NeZero.pos t'
  set K : ℝ := 1 / 2 + ε / δ + ((∑ i, (cs i).natAbs : ℕ) + 1 : ℝ) / (p * δ) with hK
  set f : ZMod t' → ℝ := fun l =>
    Int.fract (circulant (shapeCoeff cs hs') x l) - Int.fract (x l) with hf
  set Φ : ℝ → ℝ := fun V => (∑ g : ZMod t, f (transferPhase t t' q V g)) / t with hΦdef
  set bad : ZMod t → Set ℝ := fun g => {V | ¬ IsGoodPhase t t' q hs hs' V g} with hbad
  have hbadm : ∀ g, MeasurableSet (bad g) :=
    fun g => (measurableSet_isGoodPhase t t' q hs hs' g).compl
  set B : ℝ → ℝ := fun V => ∑ g : ZMod t, (bad g).indicator 1 V with hBdef
  have hB : ∀ V, (Nat.card {g : ZMod t // ¬ IsGoodPhase t t' q hs hs' V g} : ℝ) = B V := by
    intro V
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : IsGoodPhase t t' q hs hs' V g
    · rw [ite_eq_right (not_not.2 h), Set.indicator_of_notMem (show V ∉ bad g from not_not.2 h)]
    · rw [ite_eq_left h, Set.indicator_of_mem (show V ∈ bad g from h)]
      rfl
  have hpt : ∀ V, Φ V ≤ K + 2 * B V / t := by
    intro V
    rw [← hB]
    exact transfer_pointwise_ineq cs hs hs' hp σ hU x hδ hδ' hδx q V
  -- integrability
  have hfb : ∀ l, |f l| ≤ 1 := by
    intro l
    have h1 := Int.fract_nonneg (circulant (shapeCoeff cs hs') x l)
    have h2 := Int.fract_lt_one (circulant (shapeCoeff cs hs') x l)
    have h3 := Int.fract_nonneg (x l)
    have h4 := Int.fract_lt_one (x l)
    rw [abs_le]; constructor <;> simp only [hf] <;> linarith
  have hIco : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := measure_Ico_lt_top.ne
  have hfint : ∀ g : ZMod t, IntegrableOn (fun V => f (transferPhase t t' q V g))
      (Set.Ico (0 : ℝ) 1) := fun g =>
    Measure.integrableOn_of_bounded hIco
      (measurable_comp_transferPhase t t' q g f).aestronglyMeasurable (M := 1)
      (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hfb _)
  have hΦint : IntegrableOn Φ (Set.Ico (0 : ℝ) 1) :=
    (integrable_finsetSum Finset.univ fun g _ => hfint g).div_const _
  have hindint : ∀ g : ZMod t, IntegrableOn ((bad g).indicator (1 : ℝ → ℝ))
      (Set.Ico (0 : ℝ) 1) := fun g =>
    ((integrableOn_const (C := (1 : ℝ)) (hs := hIco)).indicator (hbadm g))
  have hBint : IntegrableOn B (Set.Ico (0 : ℝ) 1) :=
    integrable_finsetSum Finset.univ fun g _ => hindint g
  -- the two integrals
  have hΦ : ∫ V in Set.Ico (0 : ℝ) 1, Φ V =
      realHeight (circulant (shapeCoeff cs hs') x) - realHeight x := by
    simp only [hΦdef]
    rw [integral_div, integral_finsetSum Finset.univ (fun g _ => hfint g)]
    simp only [integral_comp_transferPhase, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    unfold realHeight
    rw [ZMod.card, ← sub_div]
    simp only [hf, Finset.sum_sub_distrib]
    field_simp
  have hBle : ∫ V in Set.Ico (0 : ℝ) 1, B V ≤ t * (s * η) := by
    simp only [hBdef]
    rw [integral_finsetSum Finset.univ (fun g _ => hindint g)]
    have : ∀ g : ZMod t, ∫ V in Set.Ico (0 : ℝ) 1, (bad g).indicator 1 V ≤ s * η := by
      intro g
      rw [integral_indicator_one (hbadm g), measureReal_restrict_apply (hbadm g),
        Set.inter_comm]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        (volume_not_isGoodPhase_le q hs hs' hη happrox g)
    calc ∑ g : ZMod t, ∫ V in Set.Ico (0 : ℝ) 1, (bad g).indicator 1 V
        ≤ ∑ _g : ZMod t, (s * η) := Finset.sum_le_sum fun g _ => this g
      _ = t * (s * η) := by simp
  have hvol : volume.real (Set.Ico (0 : ℝ) 1) = 1 := by simp
  calc realHeight (circulant (shapeCoeff cs hs') x) - realHeight x
      = ∫ V in Set.Ico (0 : ℝ) 1, Φ V := hΦ.symm
    _ ≤ ∫ V in Set.Ico (0 : ℝ) 1, (K + 2 * B V / t) :=
        setIntegral_mono hΦint ((integrableOn_const (hs := hIco)).add
          ((hBint.const_mul 2).div_const _)) hpt
    _ = K + 2 / t * ∫ V in Set.Ico (0 : ℝ) 1, B V := by
        rw [integral_add (integrableOn_const (hs := hIco)) ((hBint.const_mul 2).div_const _),
          setIntegral_const, hvol, one_smul, integral_div, integral_const_mul]
        ring
    _ ≤ K + 2 / t * (t * (s * η)) := by
        gcongr
    _ = K + 2 * s * η := by field_simp

end DembowskiOstrom
