module

public import DembowskiOstrom.Lifting.TransferComparison
public import DembowskiOstrom.Lifting.TransferApprox

@[expose] public section

/-!
# The inequality for the circulant

Write-up: `lifting.tex`, Section "The inequality for the circulant", `prop:transfer`
(with `eq:commonshape`, `eq:char`, `eq:eventually`, `eq:annihilate`, `eq:approx`).

Proof structure of `prop:transfer`:
1. `exists_subseq_commonShape`: after passing to a subsequence all `Γ_ν` have the same
   shape `∑_{i<s} c_i S^{h_{i,ν}}` (`eq:commonshape`).
2. `exists_subseq_approx`: along a further subsequence there is `ν₀` such that for every
   `ν_* ≥ ν₀` and `η > 0`, for all large `ν` some `q` satisfies `eq:approx`.  Assembled
   from `exists_subseq_tendsto_probabilityMeasure` and the three steps in
   `TransferApprox.lean`.
3. `transfer_comparison` (`TransferComparison.lean`).
4. `realHeight_neg_eq_one_sub` and the assembly `transfer`.
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

section CommonShape

/-- The support `{a | c_a ≠ 0}` of an integer family (write-up: proof of `prop:transfer`). -/
noncomputable def coeffSupport {G : Type*} [Fintype G] (c : G → ℤ) : Finset G :=
  Finset.univ.filter fun a => c a ≠ 0

/-- The `i`-th element of the support of `c` (in the order of `Finset.equivFin`), and `0` for
`i ≥ |supp c|`. -/
noncomputable def supportEnum {G : Type*} [Fintype G] [Zero G] (c : G → ℤ) (i : ℕ) : G :=
  if h : i < (coeffSupport c).card then ((coeffSupport c).equivFin.symm ⟨i, h⟩ : G) else 0

/-- The enumerated elements lie in the support. -/
theorem supportEnum_ne_zero {G : Type*} [Fintype G] [Zero G] {c : G → ℤ} {i : ℕ}
    (hi : i < (coeffSupport c).card) : c (supportEnum c i) ≠ 0 := by
  have h1 : supportEnum c i = ((coeffSupport c).equivFin.symm ⟨i, hi⟩ : G) := by
    simp only [supportEnum, hi, dite_true]
  have := ((coeffSupport c).equivFin.symm ⟨i, hi⟩).2
  rw [h1]
  exact (Finset.mem_filter.1 this).2

/-- The enumeration of the support is injective. -/
theorem supportEnum_injOn {G : Type*} [Fintype G] [Zero G] {c : G → ℤ} {i j : ℕ}
    (hi : i < (coeffSupport c).card) (hj : j < (coeffSupport c).card)
    (h : supportEnum c i = supportEnum c j) : i = j := by
  simp only [supportEnum, hi, hj, dite_true] at h
  have := (coeffSupport c).equivFin.symm.injective (Subtype.ext h)
  simpa using this

/-- Every element of the support is enumerated. -/
theorem exists_supportEnum_eq {G : Type*} [Fintype G] [Zero G] {c : G → ℤ} {a : G}
    (ha : c a ≠ 0) : ∃ i, ∃ _ : i < (coeffSupport c).card, supportEnum c i = a := by
  have hmem : a ∈ coeffSupport c := Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
  set k := (coeffSupport c).equivFin ⟨a, hmem⟩
  refine ⟨k, k.2, ?_⟩
  simp only [supportEnum, k.2, dite_true]
  simp [k]

/-- `|c_a| ≤ ∑_b |c_b|`. -/
theorem natAbs_le_sum_natAbs {G : Type*} [Fintype G] (c : G → ℤ) (a : G) :
    (c a).natAbs ≤ ∑ b, (c b).natAbs :=
  Finset.single_le_sum (f := fun b => (c b).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)

/-- The support has at most `∑_b |c_b|` elements. -/
theorem card_coeffSupport_le {G : Type*} [Fintype G] (c : G → ℤ) :
    (coeffSupport c).card ≤ ∑ b, (c b).natAbs := by
  calc (coeffSupport c).card = ∑ b ∈ coeffSupport c, 1 := by simp
    _ ≤ ∑ b ∈ coeffSupport c, (c b).natAbs :=
        Finset.sum_le_sum fun b hb => Int.natAbs_pos.2 (Finset.mem_filter.1 hb).2
    _ ≤ ∑ b, (c b).natAbs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)

/-- If `c_{hs_i} = cs_i` and `i ↦ hs_i` enumerates the support of `c` bijectively, then
`c = shapeCoeff cs hs`. -/
theorem eq_shapeCoeff_of_enum {G : Type*} [Fintype G] [DecidableEq G] [Zero G] {s : ℕ}
    (c : G → ℤ) (cs : Fin s → ℤ) (hcard : (coeffSupport c).card = s)
    (hcs : ∀ i : Fin s, cs i = c (supportEnum c i)) :
    c = shapeCoeff cs (fun i => supportEnum c i) := by
  funext a
  unfold shapeCoeff
  by_cases ha : c a = 0
  · rw [ha]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases h : supportEnum c i = a
    · simp only [h, ite_true, hcs, ha]
    · simp only [h, ite_false]
  · obtain ⟨k, hk, hka⟩ := exists_supportEnum_eq ha
    have hks : k < s := hcard ▸ hk
    rw [Finset.sum_eq_single (⟨k, hks⟩ : Fin s)]
    · simp only [hka, ite_true, hcs]
    · intro j _ hj
      have hja : supportEnum c j ≠ a := by
        intro hja
        apply hj
        apply Fin.ext
        exact supportEnum_injOn (hcard ▸ j.2) hk (hja.trans hka.symm)
      simp only [hja, ite_false]
    · simp

end CommonShape

/-- **Common shape** (write-up: proof of `prop:transfer`, `eq:commonshape`).  If
`∑_a |c_{ν,a}| ≤ M` for all `ν`, then along a subsequence all `c_ν` have the form
`shapeCoeff cs (hs ν)` for one family `cs` of nonzero integers with `∑ |c_i| ≤ M`. -/
theorem exists_subseq_commonShape (M : ℕ) (t : ℕ → ℕ) [∀ ν, NeZero (t ν)]
    (c : ∀ ν, ZMod (t ν) → ℤ) (hM : ∀ ν, ∑ a, (c ν a).natAbs ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s : ℕ) (cs : Fin s → ℤ) (hs : ∀ ν, Fin s → ZMod (t (φ ν))),
      (∀ i, cs i ≠ 0) ∧ ∑ i, (cs i).natAbs ≤ M ∧ ∀ ν, c (φ ν) = shapeCoeff cs (hs ν) := by
  classical
  have hcard : ∀ ν, (coeffSupport (c ν)).card ≤ M :=
    fun ν => (card_coeffSupport_le (c ν)).trans (hM ν)
  have habs : ∀ ν a, |c ν a| ≤ M := fun ν a => by
    have h := (natAbs_le_sum_natAbs (c ν) a).trans (hM ν)
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  -- the finite key: the size of the support and the coefficients along the enumeration
  let key : ℕ → Fin (M + 1) × (Fin M → Fin (2 * M + 1)) := fun ν =>
    (⟨(coeffSupport (c ν)).card, Nat.lt_succ_of_le (hcard ν)⟩,
      fun i => ⟨(c ν (supportEnum (c ν) i) + M).toNat, by
        have := abs_le.1 (habs ν (supportEnum (c ν) i)); omega⟩)
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber key
  have hfreq : ∃ᶠ ν in atTop, key ν = y := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 hy
  obtain ⟨φ, hφ, hφy⟩ := extraction_of_frequently_atTop hfreq
  set s := (y.1 : ℕ) with hsdef
  have hsM : s ≤ M := Nat.lt_succ_iff.1 y.1.2
  have hcardφ : ∀ ν, (coeffSupport (c (φ ν))).card = s := fun ν => by
    have := congrArg (fun k => (k.1 : ℕ)) (hφy ν)
    simpa [key] using this
  let cs : Fin s → ℤ := fun i => ((y.2 ⟨i, lt_of_lt_of_le i.2 hsM⟩ : ℕ) : ℤ) - M
  have hcs : ∀ ν (i : Fin s), cs i = c (φ ν) (supportEnum (c (φ ν)) i) := by
    intro ν i
    have h1 := congrArg (fun k => ((k.2 ⟨i, lt_of_lt_of_le i.2 hsM⟩ : ℕ) : ℤ)) (hφy ν)
    simp only [key] at h1
    have h2 := abs_le.1 (habs (φ ν) (supportEnum (c (φ ν)) i))
    simp only [cs, ← h1]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  refine ⟨φ, hφ, s, cs, fun ν i => supportEnum (c (φ ν)) i, ?_, ?_, ?_⟩
  · intro i
    rw [hcs 0 i]
    exact supportEnum_ne_zero ((hcardφ 0).symm ▸ i.2)
  · -- `∑ |c_i| = ∑_{a ∈ supp} |c_a| ≤ M`
    have hinj : Function.Injective fun i : Fin s => supportEnum (c (φ 0)) i := by
      intro i j h
      exact Fin.ext (supportEnum_injOn ((hcardφ 0).symm ▸ i.2) ((hcardφ 0).symm ▸ j.2) h)
    calc ∑ i, (cs i).natAbs = ∑ i : Fin s, (c (φ 0) (supportEnum (c (φ 0)) i)).natAbs := by
          simp only [hcs 0]
      _ = ∑ a ∈ Finset.univ.image (fun i : Fin s => supportEnum (c (φ 0)) i),
            (c (φ 0) a).natAbs := by
          rw [Finset.sum_image fun i _ j _ h => hinj h]
      _ ≤ ∑ a, (c (φ 0) a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ M := hM (φ 0)
  · intro ν
    exact eq_shapeCoeff_of_enum (c (φ ν)) cs (hcardφ ν) (hcs ν)

/-- **Approximation of `ϑ_*`** (write-up: proof of `prop:transfer`, steps "A limit
measure", "Invariance of `μ`" and "Approximation of `ϑ_*`", `eq:approx`).  For any
`h_{·,ν} ∈ (ℤ/t_νℤ)^s` there are a subsequence `φ` and `ν₀` such that for every `ν_* ≥ ν₀`
and every `η > 0`, for all sufficiently large `ν` there is `q ∈ ℤ` with
`‖q h_{i,φ ν}/t_{φ ν} - h_{i,φ ν_*}/t_{φ ν_*}‖ < η/t_{φ ν_*}` for all `i`.  (Weak limit `μ` of
the `μ_ν` (`lem:weak`(a)), then `exists_annihilate_of_tendsto_transferOrbitLaw`,
`map_add_eq_self_of_torusFourierCoeff` with `ϑ = ϑ_*`, and
`eventually_exists_approx_of_tendsto_transferOrbitLaw` with `ε' = η/t_*`.) -/
theorem exists_subseq_approx {s : ℕ} (t : ℕ → ℕ) [∀ ν, NeZero (t ν)]
    (hs : ∀ ν, Fin s → ZMod (t ν)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν₀ : ℕ, ∀ ν' ≥ ν₀, ∀ η : ℝ, 0 < η →
      ∀ᶠ ν in atTop, ∃ q : ℤ, ∀ i,
        ‖(((q * (hs (φ ν) i).val : ℝ) / t (φ ν) -
            ((hs (φ ν') i).val : ℝ) / t (φ ν') : ℝ) : UnitAddCircle)‖ < η / t (φ ν') := by
  obtain ⟨μ, φ, hφ, hμ⟩ :=
    exists_subseq_tendsto_probabilityMeasure (fun ν => transferOrbitLaw (hs ν))
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨h01, ν₀, hann⟩ :=
    exists_annihilate_of_tendsto_transferOrbitLaw (fun ν => t (φ ν)) (fun ν => hs (φ ν)) hμ
  refine ⟨ν₀, fun ν' hν' η hη => ?_⟩
  set ϑ : Fin s → UnitAddCircle :=
    fun i => ((((hs (φ ν') i).val : ℝ) / t (φ ν') : ℝ) : UnitAddCircle) with hϑ
  have hinv := map_add_eq_self_of_torusFourierCoeff μ h01 ϑ (fun m hm => hann ν' hν' m hm)
  have htpos : (0 : ℝ) < t (φ ν') := by exact_mod_cast NeZero.pos _
  have hev := eventually_exists_approx_of_tendsto_transferOrbitLaw (fun ν => t (φ ν))
    (fun ν => hs (φ ν)) hμ ϑ hinv (ε' := η / t (φ ν')) (div_pos hη htpos)
  filter_upwards [hev] with ν hν
  obtain ⟨q, hq⟩ := hν
  refine ⟨q, fun i => ?_⟩
  rw [AddCircle.coe_sub]
  exact hq i

/-- **Height of the negative** (write-up: proof of `prop:transfer`, last paragraph).  If no
coordinate of `y` is an integer, then `ht(-y) = 1 - ht(y)`. -/
theorem realHeight_neg_eq_one_sub {G : Type*} [Fintype G] [Nonempty G] (y : G → ℝ)
    (hy : ∀ g, ∀ k : ℤ, y g ≠ k) : realHeight (-y) = 1 - realHeight y := by
  unfold realHeight
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ g, Int.fract ((-y) g) = 1 - Int.fract (y g) := by
    intro g
    rw [Pi.neg_apply, Int.fract_neg]
    intro h0
    apply hy g ⌊y g⌋
    have := Int.self_sub_floor (y g)
    rw [h0] at this
    linarith
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  field_simp

/-- A real number whose class in `ℝ/ℤ` has norm `0` is an integer. -/
theorem exists_int_eq_of_norm_coe_eq_zero {t : ℝ} (ht : ‖(t : UnitAddCircle)‖ = 0) :
    ∃ m : ℤ, (m : ℝ) = t := by
  rw [norm_eq_zero] at ht
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 ht
  exact ⟨m, by simpa using hm⟩

/-- **The choice of `δ`** (write-up: proof of `prop:transfer`, `eq:deltachoice`).  For a
`Γ`-generic `x` there is `δ ∈ (0, 1/2)` with `δ ≤ ‖x_l‖` and `δ ≤ ‖(Γ x)_l‖` for all `l`. -/
theorem exists_delta_of_isGeneric {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {c : G → ℤ} {x : G → ℝ} (hx : IsGeneric c x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ l, δ ≤ ‖((x l : ℝ) : UnitAddCircle)‖ ∧
      δ ≤ ‖((circulant c x l : ℝ) : UnitAddCircle)‖ := by
  classical
  set f : G → ℝ := fun l => min ‖((x l : ℝ) : UnitAddCircle)‖ ‖((circulant c x l : ℝ) : UnitAddCircle)‖
  have hf : ∀ l, 0 < f l := by
    intro l
    apply lt_min
    · rcases (norm_nonneg ((x l : ℝ) : UnitAddCircle)).eq_or_lt with h | h
      · obtain ⟨m, hm⟩ := exists_int_eq_of_norm_coe_eq_zero h.symm
        exact absurd hm.symm ((hx l).1 m)
      · exact h
    · rcases (norm_nonneg ((circulant c x l : ℝ) : UnitAddCircle)).eq_or_lt with h | h
      · obtain ⟨m, hm⟩ := exists_int_eq_of_norm_coe_eq_zero h.symm
        exact absurd hm.symm ((hx l).2 m)
      · exact h
  set δ₀ := Finset.univ.inf' Finset.univ_nonempty f with hδ₀
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun l _ => hf l
  refine ⟨min (1 / 4) δ₀, lt_min (by norm_num) hδ₀pos, by
    have := min_le_left (1 / 4 : ℝ) δ₀; linarith, fun l => ?_⟩
  have h1 : δ₀ ≤ f l := Finset.inf'_le _ (Finset.mem_univ l)
  have h2 := min_le_right (1 / 4 : ℝ) δ₀
  exact ⟨by have := min_le_left ‖((x l : ℝ) : UnitAddCircle)‖
              ‖((circulant c x l : ℝ) : UnitAddCircle)‖; linarith,
    by have := min_le_right ‖((x l : ℝ) : UnitAddCircle)‖
              ‖((circulant c x l : ℝ) : UnitAddCircle)‖; linarith⟩

/-- **Transfer of the height inequality to the circulant** (write-up: `prop:transfer`).
Let `M ≥ 1`, and for every `ν` let `p_ν` be an odd prime, `t_ν ≥ 1`, `σ_ν ∈ ℤ/t_νℤ`,
`ε_ν ≥ 0`, and `Γ_ν = ∑_a c_{ν,a} S^a` an integral circulant of size `t_ν` with
`∑_a |c_{ν,a}| ≤ M`, such that `{(x, Γ_ν x) : x ∈ H_ν}` satisfies the height inequality
with defect `ε_ν`.  If `p_ν → ∞` and `ε_ν → 0`, then for all but finitely many `ν`,
`ht(x) + ht(-Γ_ν x) ≥ 1/2` for every `Γ_ν`-generic `x ∈ ℝ^{ℤ/t_νℤ}` (`eq:transfergoal`).
(`M` is taken in `ℕ`, which is no loss since the `c_{ν,a}` are integers.) -/
theorem transfer (M : ℕ) (p t : ℕ → ℕ) [∀ ν, NeZero (t ν)] (σ : ∀ ν, ZMod (t ν))
    (ε : ℕ → ℝ) (c : ∀ ν, ZMod (t ν) → ℤ) (hprime : ∀ ν, (p ν).Prime) (_hodd : ∀ ν, Odd (p ν))
    (hM : ∀ ν, ∑ a, (c ν a).natAbs ≤ M)
    (hineq : ∀ ν, HeightIneqWithDefect (ε ν) (circulantGraph (p ν) (σ ν) (c ν)))
    (hp : Tendsto p atTop atTop) (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ ν in atTop, ∀ x : ZMod (t ν) → ℝ, IsGeneric (c ν) x →
      1 / 2 ≤ realHeight x + realHeight (-(circulant (c ν) x)) := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ₁, hφ₁, hfail⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨φ₂, hφ₂, s, cs, hs, -, -, hshape⟩ :=
    exists_subseq_commonShape M (fun ν => t (φ₁ ν)) (fun ν => c (φ₁ ν)) (fun ν => hM (φ₁ ν))
  obtain ⟨φ₃, hφ₃, ν₀, happ⟩ := exists_subseq_approx (fun ν => t (φ₁ (φ₂ ν))) hs
  set ψ : ℕ → ℕ := fun ν => φ₁ (φ₂ (φ₃ ν)) with hψdef
  have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  apply hfail (φ₂ (φ₃ ν₀))
  intro x hx
  have hcN : c (φ₁ (φ₂ (φ₃ ν₀))) = shapeCoeff cs (hs (φ₃ ν₀)) := hshape (φ₃ ν₀)
  rw [hcN] at hx ⊢
  obtain ⟨δ, hδ0, hδ1, hδx⟩ := exists_delta_of_isGeneric hx
  set D := realHeight (circulant (shapeCoeff cs (hs (φ₃ ν₀))) x) - realHeight x with hD
  set C : ℝ := ((∑ i, (cs i).natAbs : ℕ) + 1 : ℝ)
  -- for every `η > 0`, `D ≤ 1/2 + 2 s η`
  have hη : ∀ η : ℝ, 0 < η → D ≤ 1 / 2 + 2 * s * η := by
    intro η hη
    have hev := happ ν₀ le_rfl η hη
    have hlim : Tendsto (fun ν => 1 / 2 + ε (ψ ν) / δ + C / (p (ψ ν) * δ) + 2 * s * η) atTop
        (𝓝 (1 / 2 + 0 / δ + 0 + 2 * s * η)) := by
      have hε' : Tendsto (fun ν => ε (ψ ν)) atTop (𝓝 0) := hε.comp hψ.tendsto_atTop
      have hp' : Tendsto (fun ν => ((p (ψ ν) : ℕ) : ℝ) * δ) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (hp.comp hψ.tendsto_atTop)).atTop_mul_const hδ0
      exact ((tendsto_const_nhds.add (hε'.div_const δ)).add
        (tendsto_const_nhds.div_atTop hp')).add tendsto_const_nhds
    rw [show (1 / 2 + 0 / δ + 0 + 2 * s * η : ℝ) = 1 / 2 + 2 * s * η by ring] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev] with ν hν
    obtain ⟨q, hq⟩ := hν
    have hU : HeightIneqWithDefect (ε (ψ ν))
        (circulantGraph (p (ψ ν)) (σ (ψ ν)) (shapeCoeff cs (hs (φ₃ ν)))) := by
      have := hineq (ψ ν)
      rwa [show c (ψ ν) = shapeCoeff cs (hs (φ₃ ν)) from hshape (φ₃ ν)] at this
    exact transfer_comparison cs (hs (φ₃ ν)) (hs (φ₃ ν₀)) (hprime (ψ ν)) (σ (ψ ν)) hU x hδ0 hδ1
      hδx q hη hq
  have hD12 : D ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h := hη (e / (2 * s + 1)) (by positivity)
    have : 2 * (s : ℝ) * (e / (2 * s + 1)) ≤ e := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hneg := realHeight_neg_eq_one_sub (circulant (shapeCoeff cs (hs (φ₃ ν₀))) x)
    (fun g => (hx g).2)
  rw [hneg]
  linarith

end DembowskiOstrom
