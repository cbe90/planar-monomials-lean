module

public import DembowskiOstrom.Localization.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Residues, intervals, components, blocks

Write-up: `localization.tex`, Section "Rows and collected forms" (`sec:rows`): the
elementary facts stated in the running text about residues modulo `n₀`, the absolute
value `|s| = |[s]_{n₀}|`, intervals, components and blocks (after `def:intervals`), and
`supp₀`; also two consequences of the standing assumptions (`R` prime to `6`, `R ≥ 5`).
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### Residues modulo `n₀` and the absolute value on `ℤ/n₀ℤ` -/

/-- `(m mod n) ≡ m (mod n₀)` when `n₀ ∣ n`. -/
theorem natCast_mod_of_dvd (h : n₀ ∣ n) (m : ℕ) : ((m % n : ℕ) : ZMod n₀) = (m : ZMod n₀) := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ h]

/-- `NeZero n₀` from `n₀ ∣ n` and `NeZero n`. -/
theorem neZero_of_dvd [NeZero n] (h : n₀ ∣ n) : NeZero n₀ :=
  ⟨fun h0 ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ h))⟩

/-- `NeZero n` under `SubringSetup`. -/
theorem SubringSetup.neZero (hS : SubringSetup n n₀ R) : NeZero n :=
  ⟨by rw [hS.n_eq]; exact (Nat.mul_pos hS.n₀_pos hS.R_pos).ne'⟩

/-- `n₀ ∣ n` under `SubringSetup`. -/
theorem SubringSetup.dvd (hS : SubringSetup n n₀ R) : n₀ ∣ n :=
  ⟨R, hS.n_eq⟩

/-- The residue map is additive when `n₀ ∣ n` (and `n ≠ 0`). -/
theorem residue_add [NeZero n] (h : n₀ ∣ n) (j j' : ZMod n) :
    residue n₀ (j + j') = residue n₀ j + residue n₀ j' := by
  unfold residue
  rw [ZMod.val_add, natCast_mod_of_dvd h, Nat.cast_add]

/-- The residue of `0`. -/
theorem residue_zero : residue n₀ (0 : ZMod n) = 0 := by
  simp [residue]

/-- The residue map commutes with negation when `n₀ ∣ n` (and `n ≠ 0`). -/
theorem residue_neg [NeZero n] (h : n₀ ∣ n) (j : ZMod n) : residue n₀ (-j) = -residue n₀ j := by
  have := residue_add h (-j) j
  rw [neg_add_cancel, residue_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- The residue map commutes with subtraction when `n₀ ∣ n` (and `n ≠ 0`). -/
theorem residue_sub [NeZero n] (h : n₀ ∣ n) (j j' : ZMod n) :
    residue n₀ (j - j') = residue n₀ j - residue n₀ j' := by
  rw [sub_eq_add_neg, residue_add h, residue_neg h, ← sub_eq_add_neg]

/-- The residue of the class of a natural number. -/
theorem residue_natCast (h : n₀ ∣ n) (m : ℕ) : residue n₀ (m : ZMod n) = (m : ZMod n₀) := by
  unfold residue
  rw [ZMod.val_natCast, natCast_mod_of_dvd h]

/-- The canonical lift has the right residue (for `n ≠ 0`). -/
theorem residue_liftRes [NeZero n] (h : n₀ ∣ n) (s : ZMod n₀) : residue n₀ (liftRes n s) = s := by
  have := neZero_of_dvd h
  unfold liftRes
  rw [residue_natCast h, ZMod.natCast_zmod_val]

/-- Two elements of `ℤ/nℤ` have the same residue modulo `n₀` if and only if they differ
by a multiple of `n₀` (write-up: `sec:rows`). -/
theorem residue_eq_residue_iff (hS : SubringSetup n n₀ R) (j j' : ZMod n) :
    residue n₀ j = residue n₀ j' ↔ ∃ q : ℕ, j' = j + ((n₀ * q : ℕ) : ZMod n) := by
  have := hS.neZero
  have hdvd := hS.dvd
  constructor
  · intro hj
    have h0 : residue n₀ (j' - j) = 0 := by rw [residue_sub hdvd, hj, sub_self]
    have hd : n₀ ∣ (j' - j).val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    refine ⟨(j' - j).val / n₀, ?_⟩
    rw [Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
    abel
  · rintro ⟨q, rfl⟩
    rw [residue_add hdvd, residue_natCast hdvd, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero]

/-- Every element of `ℤ/n₀ℤ` is the residue of exactly `R` elements of `ℤ/nℤ`
(write-up: `sec:rows`). -/
theorem card_filter_residue_eq (hS : SubringSetup n n₀ R) [NeZero n] (s : ZMod n₀) :
    (Finset.univ.filter fun j : ZMod n => residue n₀ j = s).card = R := by
  have hdvd := hS.dvd
  have himg : (Finset.univ.filter fun j : ZMod n => residue n₀ j = s) =
      (Finset.range R).image fun q ↦ liftRes n s + ((n₀ * q : ℕ) : ZMod n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hj
      obtain ⟨q, hq⟩ := (residue_eq_residue_iff hS (liftRes n s) j).mp
        (by rw [residue_liftRes hdvd, hj])
      refine ⟨q % R, Nat.mod_lt _ hS.R_pos, ?_⟩
      rw [hq]
      congr 1
      rw [ZMod.natCast_eq_natCast_iff', hS.n_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_mod]
    · rintro ⟨q, _, rfl⟩
      rw [residue_add hdvd, residue_liftRes hdvd, residue_natCast hdvd, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, add_zero]
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro q hq q' hq' hqq
  simp only [Finset.coe_range, Set.mem_Iio] at hq hq'
  have h1 := add_left_cancel hqq
  have hlt : ∀ q < R, n₀ * q < n := fun q hq ↦ by
    rw [hS.n_eq]
    exact Nat.mul_lt_mul_of_pos_left hq hS.n₀_pos
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_cast_of_lt (hlt q hq), ZMod.val_cast_of_lt (hlt q' hq')] at h2
  exact Nat.eq_of_mul_eq_mul_left hS.n₀_pos h2

/-- `|s + s'| ≤ |s| + |s'|` (write-up: `sec:rows`). -/
theorem cabs_add_le {m : ℕ} (s s' : ZMod m) : cabs (s + s') ≤ cabs s + cabs s' :=
  (ZMod.natAbs_valMinAbs_add_le s s').trans (Int.natAbs_add_le _ _)

/-- `|-s| = |s|` (write-up: `sec:rows`). -/
theorem cabs_neg {m : ℕ} (s : ZMod m) : cabs (-s) = cabs s :=
  ZMod.natAbs_valMinAbs_neg s

/-- `|s|` is the least absolute value of an integer in the class `s` (write-up: `sec:rows`). -/
theorem cabs_intCast_le {m : ℕ} (x : ℤ) : cabs (x : ZMod m) ≤ x.natAbs := by
  unfold cabs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_rfl
  · have : NeZero m := ⟨hm.ne'⟩
    exact ZMod.natAbs_min_of_le_div_two m _ _ (by rw [ZMod.coe_valMinAbs])
      (ZMod.natAbs_valMinAbs_le _)

/-! ### Intervals, components and blocks (text after `def:intervals`) -/

/-- Membership in an interval. -/
theorem mem_cycInterval {m : ℕ} {s x : ZMod m} {k : ℕ} :
    x ∈ cycInterval s k ↔ ∃ l < k, x = s + (l : ZMod m) := by
  simp only [cycInterval, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩

/-- The interval `[s, s+k)` has `k` elements if `k ≤ m` (write-up: after
`def:intervals`). -/
theorem card_cycInterval {m : ℕ} (s : ZMod m) {k : ℕ} (hk : k ≤ m) :
    (cycInterval s k).card = k := by
  unfold cycInterval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro l hl l' hl' h
  simp only [Finset.coe_range, Set.mem_Iio] at hl hl'
  have h1 : (l : ZMod m) = l' := add_left_cancel h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  · have : NeZero m := ⟨hm.ne'⟩
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h2

/-- Two components of `K` that meet are equal (write-up: after `def:intervals`: the
components of `K ≠ ℤ/n₀ℤ` are pairwise disjoint). -/
theorem IsComponent.eq_of_not_disjoint {K : Finset (ZMod n₀)} {s s' : ZMod n₀} {k k' : ℕ}
    (h : IsComponent K s k) (h' : IsComponent K s' k')
    (hmeet : ¬ Disjoint (cycInterval s k) (cycInterval s' k')) : s = s' ∧ k = k' := by
  obtain ⟨_, _, hsub, hl, hr⟩ := h
  obtain ⟨_, _, hsub', hl', hr'⟩ := h'
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨x, hx, hx'⟩ := hmeet
  obtain ⟨l, hl_lt, rfl⟩ := mem_cycInterval.mp hx
  obtain ⟨l', hl'_lt, hxe⟩ := mem_cycInterval.mp hx'
  have hll : l = l' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · apply hl
      apply hsub'
      rw [mem_cycInterval]
      refine ⟨l' - l - 1, by omega, ?_⟩
      have he : ((l' - l - 1 : ℕ) : ZMod n₀) + l + 1 = l' := by
        have : l' - l - 1 + l + 1 = l' := by omega
        rw [← Nat.cast_one (R := ZMod n₀), ← Nat.cast_add, ← Nat.cast_add, this]
      linear_combination hxe - he
    · apply hl'
      apply hsub
      rw [mem_cycInterval]
      refine ⟨l - l' - 1, by omega, ?_⟩
      have he : ((l - l' - 1 : ℕ) : ZMod n₀) + l' + 1 = l := by
        have : l - l' - 1 + l' + 1 = l := by omega
        rw [← Nat.cast_one (R := ZMod n₀), ← Nat.cast_add, ← Nat.cast_add, this]
      linear_combination -hxe - he
  subst hll
  have hss : s = s' := add_right_cancel hxe
  subst hss
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hr (hsub' (mem_cycInterval.mpr ⟨k, hlt, rfl⟩))
  · exact hr' (hsub (mem_cycInterval.mpr ⟨k', hlt, rfl⟩))

/-- Every element of `K ≠ ℤ/n₀ℤ` lies in a component of `K` (write-up: after
`def:intervals`: the union of the components is `K`). -/
theorem exists_isComponent_of_mem [NeZero n₀] {K : Finset (ZMod n₀)} (hK : K ≠ Finset.univ)
    {x : ZMod n₀} (hx : x ∈ K) : ∃ s k, IsComponent K s k ∧ x ∈ cycInterval s k := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hK (Finset.eq_univ_of_forall hall)
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hval_pos : ∀ z : ZMod n₀, z ≠ 0 → 1 ≤ z.val := fun z hz ↦
    Nat.one_le_iff_ne_zero.mpr fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
  have hexL : ∃ a : ℕ, x - ((a + 1 : ℕ) : ZMod n₀) ∉ K := by
    refine ⟨(x - y).val - 1, ?_⟩
    have h1 := hval_pos (x - y) (sub_ne_zero.mpr hxy)
    rw [show (x - y).val - 1 + 1 = (x - y).val by omega, ZMod.natCast_zmod_val, sub_sub_cancel]
    exact hy
  have hexR : ∃ b : ℕ, x + ((b + 1 : ℕ) : ZMod n₀) ∉ K := by
    refine ⟨(y - x).val - 1, ?_⟩
    have h1 := hval_pos (y - x) (sub_ne_zero.mpr hxy.symm)
    rw [show (y - x).val - 1 + 1 = (y - x).val by omega, ZMod.natCast_zmod_val, add_sub_cancel]
    exact hy
  set a := Nat.find hexL with ha
  set b := Nat.find hexR with hb
  have haL : ∀ i ≤ a, x - (i : ZMod n₀) ∈ K := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [Nat.cast_zero, sub_zero]
      exact hx
    · have := Nat.find_min hexL (show i - 1 < a by omega)
      rw [not_not, show i - 1 + 1 = i by omega] at this
      exact this
  have haR : ∀ i ≤ b, x + (i : ZMod n₀) ∈ K := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [Nat.cast_zero, add_zero]
      exact hx
    · have := Nat.find_min hexR (show i - 1 < b by omega)
      rw [not_not, show i - 1 + 1 = i by omega] at this
      exact this
  have hsa : x - ((a + 1 : ℕ) : ZMod n₀) ∉ K := Nat.find_spec hexL
  have hsb : x + ((b + 1 : ℕ) : ZMod n₀) ∉ K := Nat.find_spec hexR
  refine ⟨x - a, a + b + 1, ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_contra hge
    have hge' := not_lt.mp hge
    set m := (y - x).val with hm
    have hmlt : m < n₀ := ZMod.val_lt _
    have hym : y = x + (m : ZMod n₀) := by rw [hm, ZMod.natCast_zmod_val]; abel
    by_cases hmb : m ≤ b
    · exact hy (hym ▸ haR m hmb)
    · apply hy
      have hle : n₀ - m ≤ a := by omega
      have := haL (n₀ - m) hle
      rwa [Nat.cast_sub hmlt.le, ZMod.natCast_self, zero_sub, sub_neg_eq_add, ← hym] at this
  · intro z hz
    obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hz
    by_cases hla : l ≤ a
    · have e : x - (a : ZMod n₀) + l = x - ((a - l : ℕ) : ZMod n₀) := by
        rw [Nat.cast_sub hla]
        ring
      rw [e]
      exact haL (a - l) (by omega)
    · have e : x - (a : ZMod n₀) + l = x + ((l - a : ℕ) : ZMod n₀) := by
        rw [Nat.cast_sub (by omega)]
        ring
      rw [e]
      exact haR (l - a) (by omega)
  · have e : x - (a : ZMod n₀) - 1 = x - ((a + 1 : ℕ) : ZMod n₀) := by
      push_cast
      ring
    rw [e]
    exact hsa
  · have e : x - (a : ZMod n₀) + ((a + b + 1 : ℕ) : ZMod n₀) = x + ((b + 1 : ℕ) : ZMod n₀) := by
      push_cast
      ring
    rw [e]
    exact hsb
  · exact mem_cycInterval.mpr ⟨a, by omega, by abel⟩

/-- Every nonempty interval contained in `K ≠ ℤ/n₀ℤ` is contained in a component of `K`
(unique by `IsComponent.eq_of_not_disjoint`) (write-up: after `def:intervals`). -/
theorem exists_isComponent_superset [NeZero n₀] {K : Finset (ZMod n₀)}
    (hK : K ≠ Finset.univ) {s : ZMod n₀} {k : ℕ} (hk : 1 ≤ k) (hsub : cycInterval s k ⊆ K) :
    ∃ s' k', IsComponent K s' k' ∧ cycInterval s k ⊆ cycInterval s' k' := by
  have hs : s ∈ K := hsub (mem_cycInterval.mpr ⟨0, hk, by rw [Nat.cast_zero, add_zero]⟩)
  obtain ⟨s', k', hc, hsmem⟩ := exists_isComponent_of_mem hK hs
  refine ⟨s', k', hc, fun z hz ↦ ?_⟩
  obtain ⟨l₀, hl₀, hs'⟩ := mem_cycInterval.mp hsmem
  obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hz
  obtain ⟨_, _, _, _, hr⟩ := hc
  have hlt : l₀ + l < k' := by
    by_contra hge
    apply hr
    apply hsub
    refine mem_cycInterval.mpr ⟨k' - l₀, by omega, ?_⟩
    rw [hs', Nat.cast_sub (by omega)]
    ring
  refine mem_cycInterval.mpr ⟨l₀ + l, hlt, ?_⟩
  rw [hs']
  push_cast
  ring

/-- The number of components of `K ≠ ℤ/n₀ℤ` meeting a set `S ⊆ K` with the property that
every component contains an element of `S` is at most `|S|`; in the form used in the
proof of `prop:basic` (Steps 3 and 4): a family of pairwise different components each
containing an element of `S` has at most `|S|` members. -/
theorem card_components_le {K S : Finset (ZMod n₀)} (C : Finset (ZMod n₀ × ℕ))
    (hC : ∀ c ∈ C, IsComponent K c.1 c.2) (hS : ∀ c ∈ C, ∃ y ∈ S, y ∈ cycInterval c.1 c.2) :
    C.card ≤ S.card := by
  classical
  choose! f hfS hfc using hS
  refine Finset.card_le_card_of_injOn f (fun c hc ↦ hfS c hc) ?_
  intro c hc c' hc' h
  have := (hC c hc).eq_of_not_disjoint (hC c' hc')
    (Finset.not_disjoint_iff.mpr ⟨f c, hfc c hc, h ▸ hfc c' hc'⟩)
  exact Prod.ext this.1 this.2

/-- Blocks over the same interval with different starting points are disjoint
(write-up: after `def:intervals`). -/
theorem disjoint_blocks (hS : SubringSetup n n₀ R) {j₀ j₀' : ZMod n} {k : ℕ} (hk : k < n₀)
    (hres : residue n₀ j₀ = residue n₀ j₀') (hne : j₀ ≠ j₀') :
    Disjoint (cycInterval j₀ k) (cycInterval j₀' k) := by
  have := hS.neZero
  have := neZero_of_dvd hS.dvd
  have hdvd := hS.dvd
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hx
  obtain ⟨l', hl', he⟩ := mem_cycInterval.mp hx'
  have hres2 := congrArg (residue n₀) he
  rw [residue_add hdvd, residue_add hdvd, residue_natCast hdvd, residue_natCast hdvd, hres]
    at hres2
  have hll : (l : ZMod n₀) = l' := add_left_cancel hres2
  have h2 := congrArg ZMod.val hll
  rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h2
  subst h2
  exact hne (add_right_cancel he)

/-- The union of the blocks over `[s, s+k)` is the set of all `j` with `j̄ ∈ [s, s+k)`
(write-up: after `def:intervals`). -/
theorem exists_block_iff (hS : SubringSetup n n₀ R) {s : ZMod n₀} {k : ℕ} (_hk : k < n₀)
    (j : ZMod n) :
    (∃ j₀ : ZMod n, residue n₀ j₀ = s ∧ j ∈ cycInterval j₀ k) ↔
      residue n₀ j ∈ cycInterval s k := by
  have := hS.neZero
  have hdvd := hS.dvd
  constructor
  · rintro ⟨j₀, hj₀, hj⟩
    obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hj
    rw [residue_add hdvd, residue_natCast hdvd, hj₀]
    exact mem_cycInterval.mpr ⟨l, hl, rfl⟩
  · intro hj
    obtain ⟨l, hl, hjl⟩ := mem_cycInterval.mp hj
    refine ⟨j - (l : ZMod n), ?_, mem_cycInterval.mpr ⟨l, hl, by abel⟩⟩
    rw [residue_sub hdvd, residue_natCast hdvd, hjl]
    abel

/-! ### `supp₀` -/

/-- `|supp₀ E| ≤ |supp E|`. -/
theorem card_supp0_le_numTerms (E : CyclicPoly n) : (supp0 n₀ E).card ≤ numTerms E :=
  Finset.card_image_le

/-- `supp₀(E + E') ⊆ supp₀ E ∪ supp₀ E'`. -/
theorem supp0_add_subset (E E' : CyclicPoly n) :
    supp0 n₀ (E + E') ⊆ supp0 n₀ E ∪ supp0 n₀ E' := by
  classical
  unfold supp0
  rw [← Finset.image_union]
  exact Finset.image_subset_image (supp_add_subset E E')

/-- Every element of `supp₀(E E')` is the sum of an element of `supp₀ E` and one of
`supp₀ E'` (for `n₀ ∣ n`). -/
theorem exists_add_of_mem_supp0_mul [NeZero n] (h : n₀ ∣ n) {E E' : CyclicPoly n}
    {y : ZMod n₀} (hy : y ∈ supp0 n₀ (E * E')) :
    ∃ y₁ ∈ supp0 n₀ E, ∃ y₂ ∈ supp0 n₀ E', y = y₁ + y₂ := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_supp_mul ha
  exact ⟨residue n₀ b, Finset.mem_image_of_mem _ hb, residue n₀ c, Finset.mem_image_of_mem _ hc,
    residue_add h b c⟩

/-- `supp₀(X^j E) = supp₀ E + j̄` (for `n₀ ∣ n`). -/
theorem supp0_xPow_mul [NeZero n] (h : n₀ ∣ n) (j : ZMod n) (E : CyclicPoly n) :
    supp0 n₀ (xPow j * E) = (supp0 n₀ E).image (· + residue n₀ j) := by
  classical
  unfold supp0
  rw [supp_xPow_mul, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a _ ↦ ?_
  simp only [Function.comp_apply]
  rw [residue_add h, add_comm]

/-! ### Consequences of the standing assumptions -/

/-- `R` is prime to `6` under the standing assumptions (write-up: `sec:rows`: "`R` is
squarefree and prime to `6`, and `R ≥ 5`"). -/
theorem LocHyp.coprime_R_six {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) : Nat.Coprime R 6 := by
  rw [hS.radical_eq]
  exact Nat.Coprime.coprime_dvd_left (Nat.prod_primeFactors_dvd n) hS.coprime_six

/-- `R ≥ 5` under the standing assumptions (write-up: `sec:rows`). -/
theorem LocHyp.five_le_R {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) : 5 ≤ R := by
  have hn5 := hS.five_le_n
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_left hqn hS.coprime_six
    exact absurd this (by decide)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_left hqn hS.coprime_six
    exact absurd this (by decide)
  have hq4 : q ≠ 4 := by
    rintro rfl
    exact absurd hq (by decide)
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩
  have hdvd : q ∣ R := by
    rw [hS.radical_eq]
    exact Finset.dvd_prod_of_mem _ hmem
  have hRpos : 0 < R := hS.R_pos
  exact hq5.trans (Nat.le_of_dvd hRpos hdvd)

end DembowskiOstrom.Localization
