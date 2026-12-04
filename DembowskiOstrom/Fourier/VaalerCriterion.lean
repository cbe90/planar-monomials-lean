module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import DembowskiOstrom.Fourier.TrigZeros

@[expose] public section

/-!
# A majorant criterion for trigonometric polynomials interpolating the sawtooth

Tool for Vaaler's approximation theorem (`exists_vaaler_approx`,
quoted in the proof of `lem:majorant`, `fourier.tex`).

`sub_half_le_of_interpolation`: let `N ≥ 1`, `M = N + 1` and let `Q` be a real
trigonometric polynomial of degree `≤ N` with `Q(0) = 1/2`, `Q'(0) < 1` and
`Q(j/M) = j/M - 1/2`, `Q'(j/M) = 1` for `1 ≤ j ≤ N`.  Then `Q(x) ≥ x - 1/2` on `[0, 1]`.

Proof (step 4 of the proof outline in `Fourier/Vaaler.lean`): `g = Q - id + 1/2` vanishes at `j/M` (`1 ≤ j ≤ N + 1`), so
by Rolle `h = g' = Q' - 1` has, besides the zeros `x_j = j/M`, zeros `r_j ∈ (x_j, x_{j+1})`.
These `2N` zeros are all zeros of `h` in `[0, 1)` (zero counting) and are simple
(saturation), so the sign of `h` alternates, starting negative on `[0, x_1)`.  Hence `g`
decreases to `0` on `[0, x_1]` and on `[r_j, x_{j+1}]` and increases from `0` on
`[x_j, r_j]`.
-/

namespace DembowskiOstrom

open Set Filter Topology

/-! ### Signs near a simple zero -/

/-- If `f(b) = 0` and `f'(b) > 0`, then `f > 0` somewhere just to the right of `b`. -/
theorem exists_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {d b c : ℝ} (hd : HasDerivAt f d b)
    (hpos : 0 < d) (hb : f b = 0) (hbc : b < c) : ∃ y ∈ Ioo b c, 0 < f y := by
  have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := f) (x₀ := b)
    (by rw [hd.deriv]; exact hpos) hb
  have h2 : ∀ᶠ x in 𝓝[>] b, SignType.sign (f x) = SignType.sign (x - b) ∧ x ∈ Ioo b c :=
    (h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hbc)
  obtain ⟨y, hy, hyI⟩ := h2.exists
  refine ⟨y, hyI, ?_⟩
  rw [sign_pos (sub_pos.mpr hyI.1)] at hy
  exact sign_eq_one_iff.mp hy

/-- If `f(b) = 0` and `f'(b) < 0`, then `f > 0` somewhere just to the left of `b`. -/
theorem exists_pos_left_of_hasDerivAt_neg {f : ℝ → ℝ} {d a b : ℝ} (hd : HasDerivAt f d b)
    (hneg : d < 0) (hb : f b = 0) (hab : a < b) : ∃ y ∈ Ioo a b, 0 < f y := by
  have h1 := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := f) (x₀ := b)
    (by rw [hd.deriv]; exact hneg) hb
  have h2 : ∀ᶠ x in 𝓝[<] b, SignType.sign (f x) = SignType.sign (b - x) ∧ x ∈ Ioo a b :=
    (h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hab)
  obtain ⟨y, hy, hyI⟩ := h2.exists
  refine ⟨y, hyI, ?_⟩
  rw [sign_pos (sub_pos.mpr hyI.2)] at hy
  exact sign_eq_one_iff.mp hy

/-- A continuous function without zeros on a preconnected set, positive at one point of it,
is positive on all of it (intermediate value theorem). -/
theorem pos_of_ne_zero_of_isPreconnected {f : ℝ → ℝ} (hf : Continuous f) {s : Set ℝ}
    (hs : IsPreconnected s) (h0 : ∀ y ∈ s, f y ≠ 0) {y₀ : ℝ} (hy₀ : y₀ ∈ s) (hpos : 0 < f y₀) :
    ∀ y ∈ s, 0 < f y := by
  intro y hy
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hy₀ hf.continuousOn ⟨hle, hpos.le⟩
  exact h0 z hz hz0

/-- **Sign change at a simple zero**: if `f < 0` on `(a, b)`, `f(b) = 0`, `f'(b) ≠ 0` and `f`
has no zero in `(b, c)`, then `f > 0` on `(b, c)`. -/
theorem pos_right_of_neg_left {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ} (hab : a < b)
    (hbc : b < c) (hd : HasDerivAt f d b) (hd0 : d ≠ 0) (hb : f b = 0)
    (hneg : ∀ y ∈ Ioo a b, f y < 0) (hne : ∀ y ∈ Ioo b c, f y ≠ 0) :
    ∀ y ∈ Ioo b c, 0 < f y := by
  have hdpos : 0 < d := by
    rcases lt_or_gt_of_ne hd0 with hlt | hgt
    · obtain ⟨y, hy, hy0⟩ := exists_pos_left_of_hasDerivAt_neg hd hlt hb hab
      exact absurd (hneg y hy) (not_lt.mpr hy0.le)
    · exact hgt
  obtain ⟨y₀, hy₀, hpos⟩ := exists_pos_right_of_hasDerivAt_pos hd hdpos hb hbc
  exact pos_of_ne_zero_of_isPreconnected hf isPreconnected_Ioo hne hy₀ hpos

/-- **Sign change at a simple zero**, other direction: if `f > 0` on `(a, b)`, `f(b) = 0`,
`f'(b) ≠ 0` and `f` has no zero in `(b, c)`, then `f < 0` on `(b, c)`. -/
theorem neg_right_of_pos_left {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ} (hab : a < b)
    (hbc : b < c) (hd : HasDerivAt f d b) (hd0 : d ≠ 0) (hb : f b = 0)
    (hpos : ∀ y ∈ Ioo a b, 0 < f y) (hne : ∀ y ∈ Ioo b c, f y ≠ 0) :
    ∀ y ∈ Ioo b c, f y < 0 := by
  have := pos_right_of_neg_left (f := fun y => -f y) hf.neg hab hbc hd.neg (neg_ne_zero.mpr hd0)
    (by simp [hb]) (fun y hy => by simpa using hpos y hy) (fun y hy => by simpa using hne y hy)
  intro y hy
  simpa using this y hy

/-- If `g' ≥ 0` on `(a, b)` and `g(a) ≥ 0`, then `g ≥ 0` on `[a, b]`. -/
theorem nonneg_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {a b : ℝ}
    (hder : ∀ y ∈ Ioo a b, 0 ≤ g' y) (ha : 0 ≤ g a) : ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  have hmono : MonotoneOn g (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y _ => (hg y).continuousAt.continuousWithinAt)
      (fun y _ => (hg y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hg y).deriv]
    exact hder y hy
  exact ha.trans (hmono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1)

/-- If `g' ≤ 0` on `(a, b)` and `g(b) ≥ 0`, then `g ≥ 0` on `[a, b]`. -/
theorem nonneg_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {a b : ℝ}
    (hder : ∀ y ∈ Ioo a b, g' y ≤ 0) (hb : 0 ≤ g b) : ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  have hanti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun y _ => (hg y).continuousAt.continuousWithinAt)
      (fun y _ => (hg y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hg y).deriv]
    exact hder y hy
  exact hb.trans (hanti hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2)

/-! ### The criterion -/

/-- **Majorant criterion** (step 4 of the proof outline in `Fourier/Vaaler.lean`; tool for `exists_vaaler_approx`).  Let
`N ≥ 1`, `M = N + 1`, and let `Q` be a real trigonometric polynomial of degree `≤ N` with
derivative `Q'` such that `Q(0) = 1/2`, `Q'(0) < 1`, and `Q(j/M) = j/M - 1/2`,
`Q'(j/M) = 1` for `1 ≤ j ≤ N`.  Then `x - 1/2 ≤ Q(x)` for `0 ≤ x ≤ 1`. -/
theorem sub_half_le_of_interpolation {N : ℕ} (hN : 1 ≤ N) {Q Q' : ℝ → ℝ}
    (hQ : IsTrigPolyLE N Q) (hQ' : ∀ x, HasDerivAt Q (Q' x) x)
    (h0 : Q 0 = 1 / 2) (h0' : Q' 0 < 1)
    (hgrid : ∀ j : ℕ, 1 ≤ j → j ≤ N → Q (j / (N + 1)) = j / (N + 1) - 1 / 2)
    (hgrid' : ∀ j : ℕ, 1 ≤ j → j ≤ N → Q' (j / (N + 1)) = 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x - 1 / 2 ≤ Q x := by
  classical
  set M : ℝ := (N : ℝ) + 1 with hM
  have hMpos : 0 < M := by positivity
  -- the grid `x_j = j / M`
  set xs : ℕ → ℝ := fun j => (j : ℝ) / M with hxs
  have xs_lt : ∀ i j : ℕ, xs i < xs j ↔ i < j := fun i j => by
    simp only [hxs]; rw [div_lt_div_iff_of_pos_right hMpos, Nat.cast_lt]
  have xs_le : ∀ i j : ℕ, xs i ≤ xs j ↔ i ≤ j := fun i j => by
    simp only [hxs]; rw [div_le_div_iff_of_pos_right hMpos, Nat.cast_le]
  have xs_zero : xs 0 = 0 := by simp [hxs]
  have xs_last : xs (N + 1) = 1 := by
    simp only [hxs]; push_cast; exact div_self hMpos.ne'
  -- `g = Q - id + 1/2` and `h = g' = Q' - 1`
  set g : ℝ → ℝ := fun y => Q y - y + 1 / 2 with hg
  set h : ℝ → ℝ := fun y => Q' y - 1 with hh
  have hgh : ∀ y, HasDerivAt g (h y) y := fun y => by
    have := ((hQ' y).sub (hasDerivAt_id y)).add_const (1 / 2)
    simpa [hg, hh] using this
  have htp : IsTrigPolyLE N h := (hQ.of_hasDerivAt hQ').sub_const 1
  obtain ⟨h', -, hhh'⟩ := htp.exists_hasDerivAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hgh y).continuousAt
  have hh_cont : Continuous h := htp.continuous
  have hg_grid : ∀ j : ℕ, 1 ≤ j → j ≤ N + 1 → g (xs j) = 0 := by
    intro j hj1 hjN
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · simp only [hg, hxs, hM]
      rw [hgrid j hj1 (by omega)]
      ring
    · have hj : j = N + 1 := by omega
      subst hj
      rw [xs_last]
      simp only [hg]
      have := hQ.add_one 0
      rw [zero_add] at this
      rw [this, h0]
      ring
  have hh_grid : ∀ j : ℕ, 1 ≤ j → j ≤ N → h (xs j) = 0 := by
    intro j hj1 hjN
    simp only [hh, hxs, hM]
    rw [hgrid' j hj1 hjN]
    ring
  have hh0 : h 0 < 0 := by simp only [hh]; linarith
  -- Rolle: the zeros `r_j ∈ (x_j, x_{j+1})` of `h`
  have hr : ∀ j : ℕ, ∃ ρ : ℝ, 1 ≤ j → j ≤ N → ρ ∈ Ioo (xs j) (xs (j + 1)) ∧ h ρ = 0 := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ N
    · obtain ⟨ρ, hρ, hρ0⟩ := exists_hasDerivAt_eq_zero ((xs_lt j (j + 1)).mpr (Nat.lt_succ_self j))
        hg_cont.continuousOn
        ((hg_grid j hj.1 (by omega)).trans (hg_grid (j + 1) (by omega) (by omega)).symm)
        (fun y _ => hgh y)
      exact ⟨ρ, fun _ _ => ⟨hρ, hρ0⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose r hr using hr
  -- the `2N` zeros
  set Z : Finset ℝ := (Finset.Icc 1 N).image xs ∪ (Finset.Icc 1 N).image r with hZ
  have hZmem : ∀ z, z ∈ Z ↔ ∃ i, 1 ≤ i ∧ i ≤ N ∧ (z = xs i ∨ z = r i) := by
    intro z
    simp only [hZ, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact ⟨i, hi1, hi2, Or.inl rfl⟩
      · exact ⟨i, hi1, hi2, Or.inr rfl⟩
    · rintro ⟨i, hi1, hi2, rfl | rfl⟩
      · exact Or.inl ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨hi1, hi2⟩, rfl⟩
  have hZsub : ∀ z ∈ Z, z ∈ Ico (0 : ℝ) (0 + 1) := by
    intro z hz
    rw [zero_add]
    obtain ⟨i, hi1, hi2, rfl | rfl⟩ := (hZmem z).mp hz
    · refine ⟨?_, ?_⟩
      · rw [← xs_zero]; exact (xs_le 0 i).mpr (Nat.zero_le _)
      · rw [← xs_last]; exact (xs_lt i (N + 1)).mpr (by omega)
    · have := (hr i hi1 hi2).1
      refine ⟨?_, ?_⟩
      · rw [← xs_zero]; exact ((xs_le 0 i).mpr (Nat.zero_le _)).trans this.1.le
      · rw [← xs_last]; exact this.2.trans_le ((xs_le (i + 1) (N + 1)).mpr (by omega))
  have hZzero : ∀ z ∈ Z, h z = 0 := by
    intro z hz
    obtain ⟨i, hi1, hi2, rfl | rfl⟩ := (hZmem z).mp hz
    · exact hh_grid i hi1 hi2
    · exact (hr i hi1 hi2).2
  have hZcard : Z.card = 2 * N := by
    have hdisj : Disjoint ((Finset.Icc 1 N).image xs) ((Finset.Icc 1 N).image r) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hz2
      rw [Finset.mem_Icc] at hi hj
      have h1 := (hr j hj.1 hj.2).1.1
      have h2 := (hr j hj.1 hj.2).1.2
      rw [hji, xs_lt] at h1 h2
      omega
    have hinj1 : Set.InjOn xs (Finset.Icc 1 N) := by
      intro i _ j _ hij
      have h1 := (xs_le i j).mp hij.le
      have h2 := (xs_le j i).mp hij.ge
      omega
    have hinj2 : Set.InjOn r (Finset.Icc 1 N) := by
      intro i hi j hj hij
      rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
      have hri := (hr i hi.1 hi.2).1
      have hrj := (hr j hj.1 hj.2).1
      rw [hij] at hri
      have h1 : xs i < xs (j + 1) := hri.1.trans hrj.2
      have h2 : xs j < xs (i + 1) := hrj.1.trans hri.2
      rw [xs_lt] at h1 h2
      omega
    rw [hZ, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2, Nat.card_Icc]
    omega
  -- all zeros of `h` in `[0, 1)` are in `Z`
  have hall : ∀ y ∈ Ico (0 : ℝ) 1, h y = 0 → y ∈ Z := by
    intro y hy hy0
    by_contra hyZ
    have hcard : 2 * N < (insert y Z).card := by
      rw [Finset.card_insert_of_notMem hyZ, hZcard]; omega
    have := htp.eq_zero_of_card_lt (a := 0) (Z := insert y Z)
      (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rw [zero_add]; exact hy
        · exact hZsub z hz)
      (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy0
        · exact hZzero z hz) hcard 0
    exact hh0.ne this
  -- in the cell `(x_j, x_{j+1})` the only zero of `h` is `r_j` (and there is none for `j = 0`)
  have hcell : ∀ j : ℕ, j ≤ N → ∀ y ∈ Ioo (xs j) (xs (j + 1)), h y = 0 → 1 ≤ j ∧ y = r j := by
    intro j hj y hy hy0
    have hy01 : y ∈ Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← xs_zero]; exact ((xs_le 0 j).mpr (Nat.zero_le _)).trans hy.1.le
      · rw [← xs_last]; exact hy.2.trans_le ((xs_le (j + 1) (N + 1)).mpr (by omega))
    obtain ⟨i, hi1, hi2, rfl | rfl⟩ := (hZmem y).mp (hall y hy01 hy0)
    · have h1 := hy.1
      have h2 := hy.2
      rw [xs_lt] at h1 h2
      omega
    · have hri := (hr i hi1 hi2).1
      have h1 : xs i < xs (j + 1) := hri.1.trans hy.2
      have h2 : xs j < xs (i + 1) := hy.1.trans hri.2
      rw [xs_lt] at h1 h2
      have hij : i = j := by omega
      subst hij
      exact ⟨hi1, rfl⟩
  -- simple zeros (saturation)
  have hsat : ∀ z ∈ Z, h' z ≠ 0 := fun z hz =>
    htp.hasDerivAt_ne_zero_of_card_eq hhh' ⟨0, hh0.ne⟩ hZsub hZzero hZcard hz
  have hxsZ : ∀ j : ℕ, 1 ≤ j → j ≤ N → xs j ∈ Z :=
    fun j hj1 hj2 => (hZmem _).mpr ⟨j, hj1, hj2, Or.inl rfl⟩
  have hrZ : ∀ j : ℕ, 1 ≤ j → j ≤ N → r j ∈ Z :=
    fun j hj1 hj2 => (hZmem _).mpr ⟨j, hj1, hj2, Or.inr rfl⟩
  -- no zeros on the two halves of a cell
  have hne_left : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ y ∈ Ioo (xs j) (r j), h y ≠ 0 := by
    intro j hj1 hj2 y hy hy0
    have := hcell j (by omega) y ⟨hy.1, hy.2.trans (hr j hj1 hj2).1.2⟩ hy0
    exact (ne_of_lt hy.2) this.2
  have hne_right : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ y ∈ Ioo (r j) (xs (j + 1)), h y ≠ 0 := by
    intro j hj1 hj2 y hy hy0
    have := hcell j (by omega) y ⟨(hr j hj1 hj2).1.1.trans hy.1, hy.2⟩ hy0
    exact (ne_of_gt hy.1) this.2
  -- the sign of `h`, cell by cell
  set lo : ℕ → ℝ := fun j => if j = 0 then 0 else r j with hlo
  have hlo_lt : ∀ j : ℕ, j ≤ N → lo j < xs (j + 1) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [hlo, ↓reduceIte]; rw [← xs_zero]; exact (xs_lt 0 1).mpr one_pos
    · simp only [hlo, Nat.pos_iff_ne_zero.mp hjpos, ↓reduceIte]
      exact (hr j hjpos hj).1.2
  have stepD : ∀ j : ℕ, 1 ≤ j → j ≤ N → (∀ y ∈ Ioo (lo (j - 1)) (xs j), h y < 0) →
      ∀ y ∈ Ioo (xs j) (r j), 0 < h y := by
    intro j hj1 hj2 hneg
    have hlt : lo (j - 1) < xs j := by
      have := hlo_lt (j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj1] at this
    exact pos_right_of_neg_left hh_cont hlt (hr j hj1 hj2).1.1 (hhh' (xs j))
      (hsat _ (hxsZ j hj1 hj2)) (hh_grid j hj1 hj2) hneg (hne_left j hj1 hj2)
  have stepC : ∀ j : ℕ, 1 ≤ j → j ≤ N → (∀ y ∈ Ioo (xs j) (r j), 0 < h y) →
      ∀ y ∈ Ioo (r j) (xs (j + 1)), h y < 0 := by
    intro j hj1 hj2 hpos
    exact neg_right_of_pos_left hh_cont (hr j hj1 hj2).1.1 (hr j hj1 hj2).1.2 (hhh' (r j))
      (hsat _ (hrZ j hj1 hj2)) (hr j hj1 hj2).2 hpos (hne_right j hj1 hj2)
  have hC : ∀ j : ℕ, j ≤ N → ∀ y ∈ Ioo (lo j) (xs (j + 1)), h y < 0 := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      have hy' : y ∈ Ico (0 : ℝ) (xs 1) := ⟨by simpa [hlo] using hy.1.le, hy.2⟩
      have hneg := pos_of_ne_zero_of_isPreconnected (f := fun y => -h y) hh_cont.neg
        isPreconnected_Ico (fun z hz => by
          simp only [ne_eq, neg_eq_zero]
          intro hz0
          rcases eq_or_lt_of_le hz.1 with hz0' | hzpos
          · rw [← hz0'] at hz0; exact hh0.ne hz0
          · have := hcell 0 (Nat.zero_le _) z ⟨by rw [xs_zero]; exact hzpos, hz.2⟩ hz0
            omega)
        (y₀ := 0) ⟨le_rfl, by rw [← xs_zero]; exact (xs_lt 0 1).mpr one_pos⟩ (by linarith) y hy'
      linarith
    | succ j ih =>
      intro hj
      have hD := stepD (j + 1) (by omega) hj (by simpa using ih (by omega))
      have := stepC (j + 1) (by omega) hj hD
      simpa [hlo] using this
  have hD : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ y ∈ Ioo (xs j) (r j), 0 < h y :=
    fun j hj1 hj2 => stepD j hj1 hj2 (by
      have := hC (j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj1] at this)
  -- conclusion: `g ≥ 0` on `[0, 1]`
  have hgC : ∀ j : ℕ, j ≤ N → ∀ y ∈ Icc (lo j) (xs (j + 1)), 0 ≤ g y := fun j hj =>
    nonneg_of_hasDerivAt_nonpos hgh (fun y hy => (hC j hj y hy).le)
      (hg_grid (j + 1) (by omega) (by omega)).ge
  have hgD : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ y ∈ Icc (xs j) (r j), 0 ≤ g y := fun j hj1 hj2 =>
    nonneg_of_hasDerivAt_nonneg hgh (fun y hy => (hD j hj1 hj2 y hy).le)
      (hg_grid j hj1 (by omega)).ge
  -- locate `x` in a cell
  have hx : 0 ≤ g x := by
    set j := min ⌊x * M⌋₊ N with hj
    have hjN : j ≤ N := min_le_right _ _
    have hxj : xs j ≤ x := by
      simp only [hxs]
      rw [div_le_iff₀ hMpos]
      calc (j : ℝ) ≤ (⌊x * M⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
        _ ≤ x * M := Nat.floor_le (by positivity)
    have hxj1 : x ≤ xs (j + 1) := by
      rcases le_total ⌊x * M⌋₊ N with hle | hle
      · have : j = ⌊x * M⌋₊ := min_eq_left hle
        simp only [hxs]
        rw [le_div_iff₀ hMpos, this]
        push_cast
        exact (Nat.lt_floor_add_one _).le
      · have : j = N := min_eq_right hle
        rw [this, xs_last]
        exact hx1
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · exact hgC j hjN x ⟨by simp [hlo, hj0, hx0], hxj1⟩
    · rcases le_total x (r j) with hle | hle
      · exact hgD j hjpos hjN x ⟨hxj, hle⟩
      · exact hgC j hjN x ⟨by simp [hlo, Nat.pos_iff_ne_zero.mp hjpos, hle], hxj1⟩
  simp only [hg] at hx
  linarith

end DembowskiOstrom
