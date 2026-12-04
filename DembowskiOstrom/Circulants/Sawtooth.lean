module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Countable

@[expose] public section

/-!
# The centred sawtooth function and multiplicities

Write-up: `circulants.tex`, Section "Circulants and the centred sawtooth function",
labels `def:sawtooth`, `lem:independence`, `lem:multiset`, properties (S1)–(S3); and
the set `Ω(z)` of Section "A sign inequality".

* `sawtooth u = ψ(u) = {u + 1/2} - 1/2`.
* `IsHalfInteger x` means `x ∈ ℤ + 1/2`.
* `coordMult v β = n_β(v)`, the number of coordinates of `v` equal to `β`.
* `halfIntCoords z = Ω(z) = {g : z_g ∈ ℤ + 1/2}`.

Nothing here depends on circulants; the lemmas are stated for vectors indexed by an
arbitrary finite type `X` (the write-up uses `X = ℤ/tℤ`).
-/

namespace DembowskiOstrom

open Filter Topology

/-- The centred sawtooth function `ψ(u) = {u + 1/2} - 1/2` (write-up: `def:sawtooth`,
circulants.tex); `ψ(u)` is the signed distance from `u` to the nearest integer (the
larger one if there are two). -/
noncomputable def sawtooth (u : ℝ) : ℝ :=
  Int.fract (u + 1 / 2) - 1 / 2

/-- `x ∈ ℤ + 1/2` (write-up: circulants.tex, used for the discontinuities of `ψ`, for
`Ω(z)` and in `lem:halfintegral`). -/
def IsHalfInteger (x : ℝ) : Prop :=
  ∃ m : ℤ, x = m + 1 / 2

/-- **(S1), lower bound** (write-up: property (S1) after `def:sawtooth`,
circulants.tex): `-1/2 ≤ ψ(u)`. -/
theorem neg_half_le_sawtooth (u : ℝ) : -(1 / 2 : ℝ) ≤ sawtooth u := by
  unfold sawtooth
  linarith [Int.fract_nonneg (u + 1 / 2)]

/-- **(S1), upper bound** (write-up: property (S1) after `def:sawtooth`,
circulants.tex): `ψ(u) < 1/2`. -/
theorem sawtooth_lt_half (u : ℝ) : sawtooth u < 1 / 2 := by
  unfold sawtooth
  linarith [Int.fract_lt_one (u + 1 / 2)]

/-- **(S1), congruence** (write-up: property (S1) after `def:sawtooth`,
circulants.tex): `ψ(u) - u ∈ ℤ`. -/
theorem exists_int_sawtooth_sub (u : ℝ) : ∃ m : ℤ, sawtooth u - u = m := by
  refine ⟨-⌊u + 1 / 2⌋, ?_⟩
  unfold sawtooth
  rw [← Int.self_sub_floor]
  push_cast
  ring

/-- **(S1), identity on `[-1/2, 1/2)`** (write-up: property (S1) after
`def:sawtooth`, circulants.tex). -/
theorem sawtooth_eq_self {u : ℝ} (h₁ : -(1 / 2) ≤ u) (h₂ : u < 1 / 2) :
    sawtooth u = u := by
  unfold sawtooth
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  ring

/-- **(S2), continuity** (write-up: property (S2) after `def:sawtooth`,
circulants.tex): `ψ` is continuous outside `ℤ + 1/2`. -/
theorem continuousAt_sawtooth {u : ℝ} (hu : ¬ IsHalfInteger u) :
    ContinuousAt sawtooth u := by
  have h : u + 1 / 2 ≠ ⌊u + 1 / 2⌋ := by
    intro h
    exact hu ⟨⌊u + 1 / 2⌋ - 1, by push_cast; linarith⟩
  have h1 : ContinuousAt (fun x : ℝ ↦ x + 1 / 2) u := continuousAt_id.add continuousAt_const
  have hc : ContinuousAt (fun x : ℝ ↦ Int.fract (x + 1 / 2)) u :=
    ContinuousAt.comp (f := fun x : ℝ ↦ x + 1 / 2) (g := Int.fract) (continuousAt_fract h) h1
  exact hc.sub continuousAt_const

/-- **(S2), left limit** (write-up: property (S2) after `def:sawtooth`,
circulants.tex): `ψ(u) → 1/2` as `u → m + 1/2` from the left. -/
theorem tendsto_sawtooth_left (m : ℤ) :
    Tendsto sawtooth (𝓝[<] ((m : ℝ) + 1 / 2)) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun u : ℝ ↦ u + 1 / 2) (𝓝[<] ((m : ℝ) + 1 / 2))
      (𝓝[<] (((m + 1 : ℤ) : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
    · have : Tendsto (fun u : ℝ ↦ u + 1 / 2) (𝓝 ((m : ℝ) + 1 / 2))
          (𝓝 ((m : ℝ) + 1 / 2 + 1 / 2)) := tendsto_id.add tendsto_const_nhds
      refine (this.mono_left nhdsWithin_le_nhds).trans_eq ?_
      push_cast
      ring_nf
    · simp only [Set.mem_Iio] at hu ⊢
      push_cast
      linarith
  have h2 := ((tendsto_fract_left' (m + 1)).comp h1).sub_const (1 / 2 : ℝ)
  convert h2 using 2
  · rfl
  · norm_num

/-- **(S2), right limit** (write-up: property (S2) after `def:sawtooth`,
circulants.tex): `ψ(u) → -1/2` as `u → m + 1/2` from the right. -/
theorem tendsto_sawtooth_right (m : ℤ) :
    Tendsto sawtooth (𝓝[>] ((m : ℝ) + 1 / 2)) (𝓝 (-(1 / 2))) := by
  have h1 : Tendsto (fun u : ℝ ↦ u + 1 / 2) (𝓝[>] ((m : ℝ) + 1 / 2))
      (𝓝[≥] (((m + 1 : ℤ) : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
    · have : Tendsto (fun u : ℝ ↦ u + 1 / 2) (𝓝 ((m : ℝ) + 1 / 2))
          (𝓝 ((m : ℝ) + 1 / 2 + 1 / 2)) := tendsto_id.add tendsto_const_nhds
      refine (this.mono_left nhdsWithin_le_nhds).trans_eq ?_
      push_cast
      ring_nf
    · simp only [Set.mem_Ioi, Set.mem_Ici] at hu ⊢
      push_cast
      linarith
  have h2 := ((tendsto_fract_right' (m + 1)).comp h1).sub_const (1 / 2 : ℝ)
  convert h2 using 2
  · rfl
  · norm_num

/-- **(S3), oddness** (write-up: property (S3) after `def:sawtooth`, circulants.tex):
`ψ(-u) = -ψ(u)` for `u ∉ ℤ + 1/2`. -/
theorem sawtooth_neg {u : ℝ} (hu : ¬ IsHalfInteger u) : sawtooth (-u) = -sawtooth u := by
  obtain ⟨m₁, hm₁⟩ := exists_int_sawtooth_sub u
  obtain ⟨m₂, hm₂⟩ := exists_int_sawtooth_sub (-u)
  have hne : sawtooth u ≠ -(1 / 2) := by
    intro h
    exact hu ⟨-m₁ - 1, by push_cast; linarith⟩
  have hlo : -(1 / 2) < sawtooth u := lt_of_le_of_ne (neg_half_le_sawtooth u) hne.symm
  have h1 := sawtooth_lt_half u
  have h2 := neg_half_le_sawtooth (-u)
  have h3 := sawtooth_lt_half (-u)
  have hk : sawtooth (-u) + sawtooth u = ((m₁ + m₂ : ℤ) : ℝ) := by push_cast; linarith
  have hlt : ((m₁ + m₂ : ℤ) : ℝ) < 1 := by rw [← hk]; linarith
  have hgt : (-1 : ℝ) < ((m₁ + m₂ : ℤ) : ℝ) := by rw [← hk]; linarith
  have hlt' : m₁ + m₂ < 1 := by exact_mod_cast hlt
  have hgt' : -1 < m₁ + m₂ := by exact_mod_cast hgt
  have h0 : m₁ + m₂ = 0 := by omega
  rw [h0, Int.cast_zero] at hk
  linarith

/-- `ℤ + 1/2` is symmetric: `-x ∈ ℤ + 1/2 ↔ x ∈ ℤ + 1/2`. -/
theorem isHalfInteger_neg_iff {x : ℝ} : IsHalfInteger (-x) ↔ IsHalfInteger x := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨-m - 1, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨-m - 1, by push_cast; linarith⟩

/-- `0 ∉ ℤ + 1/2`. -/
theorem not_isHalfInteger_zero : ¬ IsHalfInteger 0 := by
  rintro ⟨m, hm⟩
  have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- `x ∈ ℤ + 1/2` iff `1/2 + x ∈ ℤ`, i.e. iff `{1/2 + x} = 0`. -/
theorem isHalfInteger_iff_fract_eq_zero {x : ℝ} :
    IsHalfInteger x ↔ Int.fract (1 / 2 + x) = 0 := by
  rw [Int.fract_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m - 1, by push_cast; linarith⟩

/-- `{1/2 + w} = 1/2 + ψ(w)` (write-up: proof of `lem:singular`, circulants.tex; by the
definition of `ψ`). -/
theorem fract_half_add (w : ℝ) : Int.fract (1 / 2 + w) = 1 / 2 + sawtooth w := by
  unfold sawtooth
  rw [add_comm (1 / 2 : ℝ) w]
  ring

/-- **The one-sided limits at `1/(2β₁)` force `b_{β₁} = 0`** (write-up: proof of
`lem:independence`, circulants.tex): the sets `(-∞, u₁) ∖ E` and `(u₁, ∞) ∖ E`
accumulate at `u₁` when `E` is countable. -/
theorem neBot_nhdsWithin_Iio_inter_compl {E : Set ℝ} (hE : E.Countable) (u₁ : ℝ) :
    (𝓝[Set.Iio u₁ ∩ Eᶜ] u₁).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Set.Iio u₁ ⊆ closure (Set.Iio u₁ ∩ Eᶜ) :=
    (hE.dense_compl ℝ).open_subset_closure_inter isOpen_Iio
  have h2 : u₁ ∈ closure (Set.Iio u₁) := by
    rw [closure_Iio]
    exact Set.mem_Iic.mpr le_rfl
  exact closure_minimal h1 isClosed_closure h2

/-- Right-sided version of `neBot_nhdsWithin_Iio_inter_compl`. -/
theorem neBot_nhdsWithin_Ioi_inter_compl {E : Set ℝ} (hE : E.Countable) (u₁ : ℝ) :
    (𝓝[Set.Ioi u₁ ∩ Eᶜ] u₁).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Set.Ioi u₁ ⊆ closure (Set.Ioi u₁ ∩ Eᶜ) :=
    (hE.dense_compl ℝ).open_subset_closure_inter isOpen_Ioi
  have h2 : u₁ ∈ closure (Set.Ioi u₁) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  exact closure_minimal h1 isClosed_closure h2

/-- **Linear independence of dilated sawtooth functions** (write-up:
`lem:independence`, circulants.tex).  If `B` is a finite set of positive reals and
`∑_{β ∈ B} b_β ψ(β u) = 0` for all `u` outside a countable set `E`, then all
`b_β` (`β ∈ B`) vanish.  (The write-up indexes distinct `β_1, …, β_r`; a `Finset` of
reals encodes distinctness.) -/
theorem eq_zero_of_sum_sawtooth_eq_zero (B : Finset ℝ) (hB : ∀ β ∈ B, 0 < β)
    (b : ℝ → ℝ) (E : Set ℝ) (hE : E.Countable)
    (h : ∀ u ∉ E, ∑ β ∈ B, b β * sawtooth (β * u) = 0) :
    ∀ β ∈ B, b β = 0 := by
  classical
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨β₀, hβ₀B, hβ₀⟩ := hne
  set B' := B.filter fun β ↦ b β ≠ 0 with hB'
  have hB'ne : B'.Nonempty := ⟨β₀, Finset.mem_filter.mpr ⟨hβ₀B, hβ₀⟩⟩
  obtain ⟨β₁, hβ₁B', hmax⟩ := B'.exists_max_image id hB'ne
  obtain ⟨hβ₁B, hβ₁ne⟩ := Finset.mem_filter.mp hβ₁B'
  have hβ₁pos : 0 < β₁ := hB β₁ hβ₁B
  set G : ℝ → ℝ := fun u ↦ ∑ β ∈ B'.erase β₁, b β * sawtooth (β * u) with hGdef
  have hsum : ∀ u, ∑ β ∈ B, b β * sawtooth (β * u) = b β₁ * sawtooth (β₁ * u) + G u := by
    intro u
    rw [← Finset.sum_filter_of_ne (p := fun β ↦ b β ≠ 0) (fun β _ h ↦ left_ne_zero_of_mul h),
      ← Finset.add_sum_erase _ _ hβ₁B']
  set u₁ : ℝ := 1 / (2 * β₁) with hu₁def
  have hu₁ : β₁ * u₁ = 1 / 2 := by
    rw [hu₁def]
    field_simp
  have hGcont : Tendsto G (𝓝 u₁) (𝓝 (G u₁)) := by
    refine tendsto_finsetSum _ fun β hβ ↦ ?_
    obtain ⟨hβne, hβB'⟩ := Finset.mem_erase.mp hβ
    have hβB : β ∈ B := (Finset.mem_filter.mp hβB').1
    have hβpos : 0 < β := hB β hβB
    have hβle : β ≤ β₁ := hmax β hβB'
    have hβlt : β < β₁ := lt_of_le_of_ne hβle hβne
    have hpos : 0 < β * u₁ := by rw [hu₁def]; positivity
    have hlt : β * u₁ < 1 / 2 := by
      rw [← hu₁]
      exact mul_lt_mul_of_pos_right hβlt (by rw [hu₁def]; positivity)
    have hnh : ¬ IsHalfInteger (β * u₁) := by
      rintro ⟨m, hm⟩
      have h1 : (-1 : ℝ) < m := by linarith
      have h2 : (m : ℝ) < 0 := by linarith
      have h1' : -1 < m := by exact_mod_cast h1
      have h2' : m < 0 := by exact_mod_cast h2
      omega
    exact ((continuousAt_sawtooth hnh).comp
      (continuousAt_const.mul continuousAt_id)).tendsto.const_mul (b β)
  have hmulL : Tendsto (fun u ↦ β₁ * u) (𝓝[<] u₁) (𝓝[<] (((0 : ℤ) : ℝ) + 1 / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
    · have : Tendsto (fun u ↦ β₁ * u) (𝓝 u₁) (𝓝 (β₁ * u₁)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [hu₁] at this
      simpa using this.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_Iio, Int.cast_zero, zero_add] at hu ⊢
      rw [← hu₁]
      exact mul_lt_mul_of_pos_left hu hβ₁pos
  have hmulR : Tendsto (fun u ↦ β₁ * u) (𝓝[>] u₁) (𝓝[>] (((0 : ℤ) : ℝ) + 1 / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
    · have : Tendsto (fun u ↦ β₁ * u) (𝓝 u₁) (𝓝 (β₁ * u₁)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [hu₁] at this
      simpa using this.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_Ioi, Int.cast_zero, zero_add] at hu ⊢
      rw [← hu₁]
      exact mul_lt_mul_of_pos_left hu hβ₁pos
  have hL : Tendsto (fun u ↦ ∑ β ∈ B, b β * sawtooth (β * u)) (𝓝[<] u₁)
      (𝓝 (b β₁ * (1 / 2) + G u₁)) := by
    simp_rw [hsum]
    exact (((tendsto_sawtooth_left 0).comp hmulL).const_mul (b β₁)).add
      (hGcont.mono_left nhdsWithin_le_nhds)
  have hR : Tendsto (fun u ↦ ∑ β ∈ B, b β * sawtooth (β * u)) (𝓝[>] u₁)
      (𝓝 (b β₁ * (-(1 / 2)) + G u₁)) := by
    simp_rw [hsum]
    exact (((tendsto_sawtooth_right 0).comp hmulR).const_mul (b β₁)).add
      (hGcont.mono_left nhdsWithin_le_nhds)
  have h0L : b β₁ * (1 / 2) + G u₁ = 0 := by
    have := neBot_nhdsWithin_Iio_inter_compl hE u₁
    have hsub : 𝓝[Set.Iio u₁ ∩ Eᶜ] u₁ ≤ 𝓝[<] u₁ := nhdsWithin_mono _ Set.inter_subset_left
    refine tendsto_nhds_unique (hL.mono_left hsub) ?_
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (h u hu.2).symm)
  have h0R : b β₁ * (-(1 / 2)) + G u₁ = 0 := by
    have := neBot_nhdsWithin_Ioi_inter_compl hE u₁
    have hsub : 𝓝[Set.Ioi u₁ ∩ Eᶜ] u₁ ≤ 𝓝[>] u₁ := nhdsWithin_mono _ Set.inter_subset_left
    refine tendsto_nhds_unique (hR.mono_left hsub) ?_
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (h u hu.2).symm)
  exact hβ₁ne (by linarith)

section Multiplicities

variable {X : Type*} [Fintype X]

/-- The multiplicity `n_β(v) = #{g : v_g = β}` of `β` in the vector `v` (write-up:
before `lem:multiset`, circulants.tex). -/
noncomputable def coordMult (v : X → ℝ) (β : ℝ) : ℕ :=
  (Finset.univ.filter fun g => v g = β).card

/-- The finite set `{|v_g| : g} ∩ (0, ∞)` of positive absolute values of coordinates
of `v` (write-up: index set of the sum in the proof of `lem:multiset`,
circulants.tex). -/
noncomputable def posAbsValues (v : X → ℝ) : Finset ℝ :=
  (Finset.univ.image fun g => |v g|).filter fun β => 0 < β

open Classical in
/-- `Ω(z) = {g : z_g ∈ ℤ + 1/2}` (write-up: Section "A sign inequality",
circulants.tex). -/
noncomputable def halfIntCoords (z : X → ℝ) : Finset X :=
  Finset.univ.filter fun g => IsHalfInteger (z g)

/-- Membership in `Ω(z)`. -/
theorem mem_halfIntCoords {z : X → ℝ} {g : X} : g ∈ halfIntCoords z ↔ IsHalfInteger (z g) := by
  simp [halfIntCoords]

/-- **Sums over coordinates via multiplicities** (write-up: proof of `lem:multiset`,
circulants.tex, "the sum on the right extends over the finitely many numbers `β > 0`
…"): `∑_g F(v_g) = n_0 F(0) + ∑_{β > 0} (n_β F(β) + n_{-β} F(-β))`. -/
theorem sum_comp_eq_sum_posAbsValues {M : Type*} [AddCommMonoid M] (v : X → ℝ) (F : ℝ → M) :
    ∑ g, F (v g) = coordMult v 0 • F 0 +
      ∑ β ∈ posAbsValues v, (coordMult v β • F β + coordMult v (-β) • F (-β)) := by
  classical
  have hmaps : ∀ g ∈ (Finset.univ : Finset X), |v g| ∈ insert 0 (posAbsValues v) := by
    intro g _
    rcases (abs_nonneg (v g)).eq_or_lt with h | h
    · rw [← h]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      simp only [posAbsValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨g, rfl⟩, h⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert (by simp [posAbsValues])]
  congr 1
  · rw [Finset.sum_congr rfl fun g hg ↦ by
      rw [abs_eq_zero.mp (Finset.mem_filter.mp hg).2], Finset.sum_const]
    congr 1
    unfold coordMult
    congr 1
    ext g
    simp
  · refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβpos : 0 < β := (Finset.mem_filter.mp hβ).2
    have hsplit : (Finset.univ.filter fun g ↦ |v g| = β) =
        (Finset.univ.filter fun g ↦ v g = β) ∪ (Finset.univ.filter fun g ↦ v g = -β) := by
      ext g
      simp [abs_eq hβpos.le]
    have hdisj : Disjoint (Finset.univ.filter fun g ↦ v g = β)
        (Finset.univ.filter fun g ↦ v g = -β) := by
      rw [Finset.disjoint_filter]
      intro g _ h1 h2
      linarith
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
        Finset.sum_const]
      rfl
    · rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
        Finset.sum_const]
      rfl

/-- **Sums over a vector with the multiplicities of `lem:inversemultiset`** (write-up:
proof of `lem:inversemultiset` and `lem:halves`, circulants.tex).  If
`n_{1/2}(v) = n_{-1/2}(v) + 1` and `n_β(v) = n_{-β}(v)` for `β > 0`, `β ≠ 1/2`, then
`∑_g F(v_g) = n_0 F(0) + ∑_{β > 0} n_{-β} (F(β) + F(-β)) + F(1/2)`. -/
theorem sum_comp_eq_of_coordMult {M : Type*} [AddCommMonoid M] (v : X → ℝ)
    (h₁ : coordMult v (1 / 2) = coordMult v (-(1 / 2)) + 1)
    (h₂ : ∀ β : ℝ, 0 < β → β ≠ 1 / 2 → coordMult v β = coordMult v (-β)) (F : ℝ → M) :
    ∑ g, F (v g) = coordMult v 0 • F 0 +
      (∑ β ∈ posAbsValues v, coordMult v (-β) • (F β + F (-β)) + F (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ posAbsValues v := by
    obtain ⟨k, hk⟩ : ∃ k, v k = 1 / 2 := by
      by_contra hno
      simp only [not_exists] at hno
      have : coordMult v (1 / 2) = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ hno k)
      omega
    simp only [posAbsValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨k, by rw [hk]; norm_num⟩, by norm_num⟩
  rw [sum_comp_eq_sum_posAbsValues]
  congr 1
  rw [← Finset.add_sum_erase _ _ hhalf, ← Finset.add_sum_erase _ _ hhalf, h₁, add_smul, one_smul,
    smul_add]
  have hrest : ∀ β ∈ (posAbsValues v).erase (1 / 2),
      coordMult v β • F β + coordMult v (-β) • F (-β) = coordMult v (-β) • (F β + F (-β)) := by
    intro β hβ
    obtain ⟨hne, hβP⟩ := Finset.mem_erase.mp hβ
    rw [h₂ β (Finset.mem_filter.mp hβP).2 hne, smul_add]
  rw [Finset.sum_congr rfl hrest]
  abel

/-- Multiplicities of `±β` vanish when `β > 0` is not the absolute value of a
coordinate. -/
theorem coordMult_eq_zero_of_notMem_posAbsValues (v : X → ℝ) {β : ℝ} (hβ : 0 < β)
    (h : β ∉ posAbsValues v) : coordMult v β = 0 ∧ coordMult v (-β) = 0 := by
  have hmem : ∀ g, |v g| ≠ β := by
    intro g hg
    apply h
    simp only [posAbsValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨g, hg⟩, hβ⟩
  constructor
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ hg ↦ hmem g ?_)
    rw [hg, abs_of_pos hβ]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ hg ↦ hmem g ?_)
    rw [hg, abs_neg, abs_of_pos hβ]

/-- The set of `u` with `u v_g ∈ ℤ + 1/2` for some `g` is countable (write-up: proof of
`lem:multiset`, circulants.tex: "This set is countable"). -/
theorem countable_setOf_isHalfInteger_mul (v : X → ℝ) :
    {u : ℝ | ∃ g, IsHalfInteger (u * v g)}.Countable := by
  have : {u : ℝ | ∃ g, IsHalfInteger (u * v g)} =
      ⋃ g, ⋃ m : ℤ, {u : ℝ | u * v g = m + 1 / 2} := by
    ext u
    simp [IsHalfInteger]
  rw [this]
  refine Set.countable_iUnion fun g ↦ Set.countable_iUnion fun m ↦ ?_
  apply Set.Subsingleton.countable
  intro u hu u' hu'
  simp only [Set.mem_ofPred_eq] at hu hu'
  by_cases hv : v g = 0
  · exfalso
    rw [hv, mul_zero] at hu
    have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  · exact mul_right_cancel₀ hv (hu.trans hu'.symm)

/-- **Regrouping by multiplicities** (write-up: displayed identity in the proof of
`lem:multiset`, circulants.tex).  If no `u v_g` lies in `ℤ + 1/2`, then
`∑_g ψ(u v_g) = ∑_{β > 0} (n_β(v) - n_{-β}(v)) ψ(β u)`. -/
theorem sum_sawtooth_eq_sum_coordMult (v : X → ℝ) (u : ℝ)
    (hu : ∀ g, ¬ IsHalfInteger (u * v g)) :
    ∑ g, sawtooth (u * v g) =
      ∑ β ∈ posAbsValues v, ((coordMult v β : ℝ) - coordMult v (-β)) * sawtooth (β * u) := by
  rw [sum_comp_eq_sum_posAbsValues v (fun x ↦ sawtooth (u * x)), mul_zero,
    sawtooth_eq_self (by norm_num) (by norm_num), smul_zero, zero_add]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [nsmul_eq_mul]
  by_cases h0 : coordMult v (-β) = 0
  · rw [h0, Nat.cast_zero, zero_mul, add_zero, sub_zero, mul_comm u β]
  · obtain ⟨g, hg⟩ : ∃ g, v g = -β := by
      by_contra hno
      simp only [not_exists] at hno
      exact h0 (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ ↦ hno g))
    have hnh : ¬ IsHalfInteger (β * u) := by
      intro hh
      apply hu g
      rw [hg, mul_neg, mul_comm, ← isHalfInteger_neg_iff, neg_neg]
      exact hh
    rw [mul_neg, mul_comm u β, sawtooth_neg hnh]
    ring

/-- **Multiplicities from a vanishing sawtooth sum** (write-up: `lem:multiset`(a),
circulants.tex).  If `∑_g ψ(u v_g) = 0` for all `u` outside a countable set, then
`n_β(v) = n_{-β}(v)` for all `β > 0`. -/
theorem coordMult_eq_coordMult_neg_of_sum_sawtooth_eq_zero (v : X → ℝ) (E : Set ℝ)
    (hE : E.Countable) (h : ∀ u ∉ E, ∑ g, sawtooth (u * v g) = 0) :
    ∀ β : ℝ, 0 < β → coordMult v β = coordMult v (-β) := by
  intro β hβ
  set E' := E ∪ {u : ℝ | ∃ g, IsHalfInteger (u * v g)}
  have hE' : E'.Countable := hE.union (countable_setOf_isHalfInteger_mul v)
  have hind := eq_zero_of_sum_sawtooth_eq_zero (posAbsValues v)
    (fun β hβ ↦ (Finset.mem_filter.mp hβ).2)
    (fun β ↦ (coordMult v β : ℝ) - coordMult v (-β)) E' hE' fun u hu ↦ by
      rw [← sum_sawtooth_eq_sum_coordMult v u fun g hg ↦ hu (Or.inr ⟨g, hg⟩)]
      exact h u fun hE ↦ hu (Or.inl hE)
  by_cases hβP : β ∈ posAbsValues v
  · exact_mod_cast sub_eq_zero.mp (hind β hβP)
  · obtain ⟨h1, h2⟩ := coordMult_eq_zero_of_notMem_posAbsValues v hβ hβP
    rw [h1, h2]

/-- **The relation of `lem:multiset`(b) for independence** (write-up: proof of
`lem:multiset`(b), circulants.tex): if `∑_g ψ(u v_g) = ψ(u/2)` outside a countable set,
then `n_β(v) - n_{-β}(v) - [β = 1/2] = 0` for every `β` in `{1/2} ∪ {|v_g| > 0}`. -/
theorem coordMult_sub_eq_ite_of_sum_sawtooth_eq (v : X → ℝ) (E : Set ℝ) (hE : E.Countable)
    (h : ∀ u ∉ E, ∑ g, sawtooth (u * v g) = sawtooth (u / 2)) :
    ∀ β ∈ insert (1 / 2 : ℝ) (posAbsValues v),
      (coordMult v β : ℝ) - coordMult v (-β) - (if β = 1 / 2 then 1 else 0) = 0 := by
  set E' := E ∪ {u : ℝ | ∃ g, IsHalfInteger (u * v g)}
  have hE' : E'.Countable := hE.union (countable_setOf_isHalfInteger_mul v)
  have hpos : ∀ β ∈ insert (1 / 2 : ℝ) (posAbsValues v), 0 < β := by
    intro β hβ
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · norm_num
    · exact (Finset.mem_filter.mp hβ).2
  refine eq_zero_of_sum_sawtooth_eq_zero _ hpos _ E' hE' fun u hu ↦ ?_
  have hrel := h u fun hE ↦ hu (Or.inl hE)
  rw [sum_sawtooth_eq_sum_coordMult v u fun g hg ↦ hu (Or.inr ⟨g, hg⟩)] at hrel
  have hins : ∑ β ∈ insert (1 / 2 : ℝ) (posAbsValues v),
      ((coordMult v β : ℝ) - coordMult v (-β)) * sawtooth (β * u) =
      ∑ β ∈ posAbsValues v, ((coordMult v β : ℝ) - coordMult v (-β)) * sawtooth (β * u) := by
    by_cases hmem : (1 / 2 : ℝ) ∈ posAbsValues v
    · rw [Finset.insert_eq_of_mem hmem]
    · rw [Finset.sum_insert hmem]
      obtain ⟨h1, h2⟩ := coordMult_eq_zero_of_notMem_posAbsValues v (by norm_num) hmem
      rw [h1, h2]
      simp
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ (1 / 2 : ℝ), ite_eq_left (Finset.mem_insert_self _ _), ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  rw [hins, hrel]
  ring_nf

/-- **Multiplicity of `1/2`** (write-up: `lem:multiset`(b), first assertion,
circulants.tex).  If `∑_g ψ(u v_g) = ψ(u/2)` for all `u` outside a countable set,
then `n_{1/2}(v) = n_{-1/2}(v) + 1`. -/
theorem coordMult_half_of_sum_sawtooth_eq (v : X → ℝ) (E : Set ℝ) (hE : E.Countable)
    (h : ∀ u ∉ E, ∑ g, sawtooth (u * v g) = sawtooth (u / 2)) :
    coordMult v (1 / 2) = coordMult v (-(1 / 2)) + 1 := by
  have := coordMult_sub_eq_ite_of_sum_sawtooth_eq v E hE h (1 / 2) (Finset.mem_insert_self _ _)
  rw [ite_eq_left rfl] at this
  have h' : (coordMult v (1 / 2) : ℝ) = coordMult v (-(1 / 2)) + 1 := by linarith
  exact_mod_cast h'

/-- **Other multiplicities** (write-up: `lem:multiset`(b), second assertion,
circulants.tex).  If `∑_g ψ(u v_g) = ψ(u/2)` for all `u` outside a countable set,
then `n_β(v) = n_{-β}(v)` for all `β > 0` with `β ≠ 1/2`. -/
theorem coordMult_eq_coordMult_neg_of_sum_sawtooth_eq (v : X → ℝ) (E : Set ℝ)
    (hE : E.Countable) (h : ∀ u ∉ E, ∑ g, sawtooth (u * v g) = sawtooth (u / 2)) :
    ∀ β : ℝ, 0 < β → β ≠ 1 / 2 → coordMult v β = coordMult v (-β) := by
  intro β hβ hβ'
  by_cases hβP : β ∈ posAbsValues v
  · have := coordMult_sub_eq_ite_of_sum_sawtooth_eq v E hE h β (Finset.mem_insert_of_mem hβP)
    rw [ite_eq_right hβ', sub_zero] at this
    exact_mod_cast sub_eq_zero.mp this
  · obtain ⟨h1, h2⟩ := coordMult_eq_zero_of_notMem_posAbsValues v hβ hβP
    rw [h1, h2]

end Multiplicities

end DembowskiOstrom
