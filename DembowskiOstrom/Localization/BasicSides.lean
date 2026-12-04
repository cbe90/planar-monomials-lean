module

public import DembowskiOstrom.Localization.Periodic
public import DembowskiOstrom.Localization.Subring

@[expose] public section

/-!
# The basic inequality: the two digit-sum estimates

Write-up: `localization.tex`, Section "The basic inequality" (`sec:basic`), proof of
`prop:basic`, Steps 3 and 4 (`eq:inputside`, `eq:outputside`), together with the
notation `𝓔_ν` (`basicInterval`), `𝓔` (`basicUnion`) and `η = η' + ∑_ν X^{j_ν} G_ν`
(`rowSum`) of `prop:basic`.  Both steps apply `lem:blockvalues` to a partition of
`ℤ/nℤ` into blocks over components (`Residues`) and singletons.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-- The intervals `𝓔_ν = [s_ν, s_ν + b_ν)` of `prop:basic`, `s_ν = j̄_ν`. -/
def basicInterval (n₀ : ℕ) {n r : ℕ} (j : Fin r → ZMod n) (b : Fin r → ℕ) (ν : Fin r) :
    Finset (ZMod n₀) :=
  cycInterval (residue n₀ (j ν)) (b ν)

/-- The union `𝓔 = 𝓔_1 ∪ … ∪ 𝓔_r` of `prop:basic`. -/
def basicUnion (n₀ : ℕ) {n r : ℕ} (j : Fin r → ZMod n) (b : Fin r → ℕ) : Finset (ZMod n₀) :=
  Finset.univ.biUnion (basicInterval n₀ j b)

/-- `η = η' + ∑_{ν=1}^r X^{j_ν} G_ν` (write-up: `prop:basic`). -/
noncomputable def rowSum (n n₀ : ℕ) {R r : ℕ} (η' : CyclicPoly n) (j : Fin r → ZMod n)
    (G : Fin r → CyclicPoly R) : CyclicPoly n :=
  η' + ∑ ν, xPow (j ν) * incl n n₀ (G ν)

/-! ### Digit sums of natural numbers -/

/-- `s_p(x) ≤ k (p - 1)` for `x < p^k`. -/
theorem digits_sum_le_of_lt_pow (hp : 2 ≤ p) {k x : ℕ} (hx : x < p ^ k) :
    (Nat.digits p x).sum ≤ k * (p - 1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by omega) hx0, List.sum_cons]
      have h1 : x % p < p := Nat.mod_lt x (by omega)
      have h2 : x / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hx
      have := ih h2
      rw [add_mul, one_mul]
      omega

/-- `s_p(x) ≤ k (p - 1) + 1` for `x < 2 p^k`. -/
theorem digits_sum_le_of_lt_two_mul_pow (hp : 2 ≤ p) {k x : ℕ} (hx : x < 2 * p ^ k) :
    (Nat.digits p x).sum ≤ k * (p - 1) + 1 := by
  induction k generalizing x with
  | zero =>
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · have : x = 1 := by simp at hx; omega
      subst this
      rw [Nat.digits_of_lt p 1 one_ne_zero (by omega)]
      simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by omega) hx0, List.sum_cons]
      have h1 : x % p < p := Nat.mod_lt x (by omega)
      have h2 : x / p < 2 * p ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_assoc, ← pow_succ]
        exact hx
      have := ih h2
      rw [add_mul, one_mul]
      omega

/-- `s_p(p^b + y) ≤ 1 + s_p(y)` for `y < p^b`. -/
theorem digits_sum_pow_add_le (hp : 2 ≤ p) {b y : ℕ} (hy : y < p ^ b) :
    (Nat.digits p (p ^ b + y)).sum ≤ 1 + (Nat.digits p y).sum := by
  induction b generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    subst this
    rw [pow_zero, add_zero, Nat.digits_of_lt p 1 one_ne_zero (by omega)]
    simp
  | succ b ih =>
    have hpos : 0 < p ^ (b + 1) + y := by positivity
    rw [Nat.digits_def' (by omega) hpos, List.sum_cons, pow_succ', Nat.mul_add_mod,
      Nat.mul_add_div (by omega)]
    have h2 : y / p < p ^ b := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hy
    have := ih h2
    have key : y % p + (Nat.digits p (y / p)).sum ≤ (Nat.digits p y).sum := by
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simp
      · rw [Nat.digits_def' (by omega) hy0, List.sum_cons]
    omega

/-! ### Block decompositions of `ℤ/nℤ` -/

/-- The union of a family of intervals of `ℤ/n₀ℤ`. -/
def intervalUnion {m : ℕ} (F : Finset (ZMod m × ℕ)) : Finset (ZMod m) :=
  F.biUnion fun c => cycInterval c.1 c.2

/-- The elements of `ℤ/nℤ` with residue `s`. -/
noncomputable def lifts (n : ℕ) [NeZero n] {n₀ : ℕ} (s : ZMod n₀) : Finset (ZMod n) :=
  Finset.univ.filter fun j => residue n₀ j = s

/-- The blocks over the intervals of `F` and the singletons `{j}` with `j̄` outside their
union (write-up: proof of `prop:basic`, Steps 3 and 4). -/
noncomputable def blocks (n₀ n : ℕ) [NeZero n] (F : Finset (ZMod n₀ × ℕ)) :
    Finset (ZMod n × ℕ) :=
  F.biUnion (fun c ↦ (lifts n c.1).image fun j₀ ↦ (j₀, c.2)) ∪
    (Finset.univ.filter fun j : ZMod n ↦ residue n₀ j ∉ intervalUnion F).image fun j ↦ (j, 1)

/-- Membership in `blocks`. -/
theorem mem_blocks [NeZero n] {F : Finset (ZMod n₀ × ℕ)} {b : ZMod n × ℕ} :
    b ∈ blocks n₀ n F ↔
      (residue n₀ b.1, b.2) ∈ F ∨ (residue n₀ b.1 ∉ intervalUnion F ∧ b.2 = 1) := by
  unfold blocks lifts
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨c, hc, j₀, hj₀, rfl⟩ | ⟨j, hj, rfl⟩)
    · left
      rw [hj₀]
      exact hc
    · exact Or.inr ⟨hj, rfl⟩
  · rintro (h | ⟨h, h1⟩)
    · exact Or.inl ⟨_, h, b.1, rfl, rfl⟩
    · exact Or.inr ⟨b.1, h, by rw [← h1]⟩

/-- The blocks partition `ℤ/nℤ`. -/
theorem blocks_partition (hS : SubringSetup n n₀ R) [NeZero n] {F : Finset (ZMod n₀ × ℕ)}
    (hF : ∀ c ∈ F, 1 ≤ c.2 ∧ c.2 < n₀)
    (hdisj : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' → Disjoint (cycInterval c.1 c.2) (cycInterval c'.1 c'.2))
    (x : ZMod n) :
    ∃! q : (ZMod n × ℕ) × ℕ, q.1 ∈ blocks n₀ n F ∧ q.2 < q.1.2 ∧ q.1.1 + (q.2 : ZMod n) = x := by
  have hdvd := hS.dvd
  have huniq : ∀ c ∈ F, ∀ c' ∈ F, ∀ y, y ∈ cycInterval c.1 c.2 → y ∈ cycInterval c'.1 c'.2 →
      c = c' := by
    intro c hc c' hc' y hy hy'
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj c hc c' hc' hne) hy hy'
  have hl : ∀ (s : ZMod n₀) (k l l' : ℕ), k < n₀ → l < k → l' < k →
      s + (l : ZMod n₀) = s + l' → l = l' := by
    intro s k l l' hk hl hl' h
    have := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  by_cases hx : residue n₀ x ∈ intervalUnion F
  · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨l, hl_lt, hxl⟩ := mem_cycInterval.mp hxc
    refine ⟨((x - (l : ZMod n), c.2), l), ⟨mem_blocks.mpr (Or.inl ?_), hl_lt, sub_add_cancel _ _⟩,
      ?_⟩
    · simp only
      rw [residue_sub hdvd, residue_natCast hdvd, hxl, add_sub_cancel_right]
      exact hc
    · rintro ⟨⟨j₀', k'⟩, l'⟩ ⟨hb, hl', hsum⟩
      simp only at hl' hsum
      rcases mem_blocks.mp hb with hb | ⟨hbU, hk1⟩
      · simp only at hb
        have hres : residue n₀ x = residue n₀ j₀' + (l' : ZMod n₀) := by
          rw [← hsum, residue_add hdvd, residue_natCast hdvd]
        have hc' : (residue n₀ j₀', k') = c :=
          huniq _ hb c hc (residue n₀ x) (mem_cycInterval.mpr ⟨l', hl', hres⟩) hxc
        have h1 : residue n₀ j₀' = c.1 := by rw [← hc']
        have h2 : k' = c.2 := by rw [← hc']
        have hll : l' = l := hl c.1 c.2 l' l (hF c hc).2 (h2 ▸ hl') hl_lt
          (by rw [← h1, ← hres, hxl, h1])
        simp only [Prod.mk.injEq]
        refine ⟨⟨?_, h2⟩, hll⟩
        rw [← hsum, hll, add_sub_cancel_right]
      · simp only at hbU hk1
        exfalso
        have hl0 : l' = 0 := by omega
        rw [hl0, Nat.cast_zero, add_zero] at hsum
        rw [hsum] at hbU
        exact hbU hx
  · refine ⟨((x, 1), 0), ⟨mem_blocks.mpr (Or.inr ⟨hx, rfl⟩), Nat.one_pos, by simp⟩, ?_⟩
    rintro ⟨⟨j₀', k'⟩, l'⟩ ⟨hb, hl', hsum⟩
    simp only at hl' hsum
    rcases mem_blocks.mp hb with hb | ⟨_, hk1⟩
    · exfalso
      apply hx
      refine Finset.mem_biUnion.mpr ⟨_, hb, mem_cycInterval.mpr ⟨l', hl', ?_⟩⟩
      rw [← hsum, residue_add hdvd, residue_natCast hdvd]
    · simp only at hk1
      subst hk1
      have : l' = 0 := by omega
      subst this
      simp only [Nat.cast_zero, add_zero] at hsum
      rw [hsum]

/-- Sums over `blocks`. -/
theorem sum_blocks [NeZero n] {M : Type*} [AddCommMonoid M] (F : Finset (ZMod n₀ × ℕ))
    (hF1 : ∀ c ∈ F, 1 ≤ c.2) (f : ZMod n × ℕ → M) :
    ∑ b ∈ blocks n₀ n F, f b = ∑ c ∈ F, ∑ j₀ ∈ lifts n c.1, f (j₀, c.2) +
      ∑ j ∈ Finset.univ.filter (fun j : ZMod n ↦ residue n₀ j ∉ intervalUnion F), f (j, 1) := by
  have hpd : (F : Set (ZMod n₀ × ℕ)).PairwiseDisjoint
      fun c ↦ (lifts n c.1).image fun j₀ ↦ (j₀, c.2) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j₀', hj₀', heq⟩ := Finset.mem_image.mp hb'
    simp only [Prod.mk.injEq] at heq
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hj₀'
    apply hne
    rw [← heq.1] at hj₀
    exact Prod.ext (hj₀.symm.trans hj₀') heq.2.symm
  have hdisj : Disjoint (F.biUnion fun c ↦ (lifts n c.1).image fun j₀ ↦ (j₀, c.2))
      ((Finset.univ.filter fun j : ZMod n ↦ residue n₀ j ∉ intervalUnion F).image
        fun j ↦ (j, 1)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨c, hc, hbc⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hbc
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hb'
    simp only [Prod.mk.injEq] at heq
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hj
    apply hj
    rw [heq.1, hj₀]
    exact Finset.mem_biUnion.mpr ⟨c, hc, mem_cycInterval.mpr ⟨0, hF1 c hc, by simp⟩⟩
  unfold blocks
  rw [Finset.sum_union hdisj, Finset.sum_biUnion hpd,
    Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1

/-- `|lifts s| = R`. -/
theorem card_lifts (hS : SubringSetup n n₀ R) [NeZero n] (s : ZMod n₀) :
    (lifts n s).card = R :=
  card_filter_residue_eq hS s

/-- `∑_{j̄ ∈ T} g(j̄) = R ∑_{s ∈ T} g(s)`. -/
theorem sum_filter_residue (hS : SubringSetup n n₀ R) [NeZero n] {M : Type*} [AddCommMonoid M]
    (T : Finset (ZMod n₀)) (g : ZMod n₀ → M) :
    ∑ j ∈ Finset.univ.filter (fun j : ZMod n ↦ residue n₀ j ∈ T), g (residue n₀ j) =
      R • ∑ s ∈ T, g s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := residue n₀) (t := T)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2), Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hset : ((Finset.univ.filter fun j : ZMod n ↦ residue n₀ j ∈ T).filter
      fun j ↦ residue n₀ j = s) = lifts n s := by
    ext j
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨h ▸ hs, h⟩
  rw [hset, Finset.sum_congr rfl fun j hj ↦ by
    rw [(Finset.mem_filter.mp hj).2], Finset.sum_const, card_lifts hS]

/-- **Digit sums by blocks over a family of intervals** (`lem:blockvalues` for the
partition by `blocks`). -/
theorem digitSum_powSum_le_blocks (hS : SubringSetup n n₀ R) [NeZero n] (hp : 3 ≤ p)
    (c : ZMod n → ℤ) {F : Finset (ZMod n₀ × ℕ)} (hF : ∀ c ∈ F, 1 ≤ c.2 ∧ c.2 < n₀)
    (hdisj : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' → Disjoint (cycInterval c.1 c.2) (cycInterval c'.1 c'.2))
    (hx : ∀ b ∈ blocks n₀ n F, 0 ≤ ∑ l ∈ Finset.range b.2, c (b.1 + (l : ZMod n)) * (p : ℤ) ^ l) :
    digitSum p n (powSum p n c) ≤ ∑ b ∈ blocks n₀ n F,
      (Nat.digits p (∑ l ∈ Finset.range b.2, c (b.1 + (l : ZMod n)) * (p : ℤ) ^ l).toNat).sum :=
  digitSum_powSum_le_sum_blocks hp hS.n_pos c (blocks n₀ n F) Prod.fst Prod.snd
    (fun b hb ↦ by
      rcases mem_blocks.mp hb with h | ⟨_, h⟩
      · exact (hF _ h).1
      · exact h.ge)
    (blocks_partition hS hF hdisj) hx

/-! ### Components -/

/-- The components of `K`, as pairs `(s, k)` (write-up: `def:intervals`). -/
noncomputable def components [NeZero n₀] (K : Finset (ZMod n₀)) : Finset (ZMod n₀ × ℕ) := by
  classical
  exact (Finset.univ ×ˢ Finset.range n₀).filter fun c ↦ IsComponent K c.1 c.2

/-- Membership in `components`. -/
theorem mem_components [NeZero n₀] {K : Finset (ZMod n₀)} {c : ZMod n₀ × ℕ} :
    c ∈ components K ↔ IsComponent K c.1 c.2 := by
  unfold components
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- The components form a family of pairwise disjoint intervals. -/
theorem components_family [NeZero n₀] (K : Finset (ZMod n₀)) :
    (∀ c ∈ components K, 1 ≤ c.2 ∧ c.2 < n₀) ∧
      ∀ c ∈ components K, ∀ c' ∈ components K, c ≠ c' →
        Disjoint (cycInterval c.1 c.2) (cycInterval c'.1 c'.2) := by
  refine ⟨fun c hc ↦ ?_, fun c hc c' hc' hne ↦ ?_⟩
  · have := mem_components.mp hc
    exact ⟨this.1, this.2.1⟩
  · by_contra h
    obtain ⟨h1, h2⟩ := (mem_components.mp hc).eq_of_not_disjoint (mem_components.mp hc') h
    exact hne (Prod.ext h1 h2)

/-- The union of the components of `K ≠ ℤ/n₀ℤ` is `K`. -/
theorem intervalUnion_components [NeZero n₀] {K : Finset (ZMod n₀)} (hK : K ≠ Finset.univ) :
    intervalUnion (components K) = K := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    exact (mem_components.mp hc).2.2.1 hxc
  · intro hx
    obtain ⟨s, k, hcomp, hxs⟩ := exists_isComponent_of_mem hK hx
    exact Finset.mem_biUnion.mpr ⟨(s, k), mem_components.mpr hcomp, hxs⟩

/-- The lengths of the components of `K ≠ ℤ/n₀ℤ` add up to `|K|`. -/
theorem sum_components_snd [NeZero n₀] {K : Finset (ZMod n₀)} (hK : K ≠ Finset.univ) :
    ∑ c ∈ components K, c.2 = K.card := by
  conv_rhs => rw [← intervalUnion_components hK]
  rw [intervalUnion, Finset.card_biUnion fun c hc c' hc' hne ↦
    (components_family K).2 c hc c' hc' hne]
  exact Finset.sum_congr rfl fun c hc ↦
    (card_cycInterval c.1 (mem_components.mp hc).2.1.le).symm

/-- The start of a component of `⋃_{s ∈ S} [s, s+θ)` belongs to `S`. -/
theorem fst_mem_of_mem_components_thicken [NeZero n₀] {S : Finset (ZMod n₀)} {θ : ℕ}
    {c : ZMod n₀ × ℕ} (hc : c ∈ components (thicken S θ)) : c.1 ∈ S := by
  have hcomp := mem_components.mp hc
  have hc1 : c.1 ∈ thicken S θ := hcomp.2.2.1 (mem_cycInterval.mpr ⟨0, hcomp.1, by simp⟩)
  obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.mp hc1
  obtain ⟨l, hl, hcl⟩ := mem_cycInterval.mp hcy
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [hcl, Nat.cast_zero, add_zero]
    exact hy
  · exfalso
    apply hcomp.2.2.2.1
    refine Finset.mem_biUnion.mpr ⟨y, hy, mem_cycInterval.mpr ⟨l - 1, by omega, ?_⟩⟩
    rw [hcl, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    ring

/-- There are at most `|S|` components of `⋃_{s ∈ S} [s, s+θ)`. -/
theorem card_components_thicken_le [NeZero n₀] (S : Finset (ZMod n₀)) (θ : ℕ) :
    (components (thicken S θ)).card ≤ S.card :=
  card_components_le _ (fun c hc ↦ mem_components.mp hc) fun c hc ↦
    ⟨c.1, fst_mem_of_mem_components_thicken hc,
      mem_cycInterval.mpr ⟨0, (mem_components.mp hc).1, by simp⟩⟩

/-- **The perturbation over a component** (write-up: Steps 3 and 4 of the proof of
`prop:basic`): over a block of a component of `I = ⋃_{s ∈ supp₀ ξ} [s, s+θ)`,
`|∑_l ξ_{j₀+l} p^l| < p^{k-1}` under (B3). -/
theorem abs_sum_coeff_lt (hS : SubringSetup n n₀ R) (hp : 2 ≤ p) {θ m : ℕ} (hθ : 1 ≤ θ)
    {ξ : CyclicPoly n} {s : ZMod n₀} {k : ℕ}
    (hcomp : IsComponent (thicken (supp0 n₀ ξ) θ) s k) {j₀ : ZMod n}
    (hj₀ : residue n₀ j₀ = s) (hm : (supp0 n₀ ξ).card ≤ m)
    (hcoeff : ∀ i, m * (ξ.coeff i).natAbs < p ^ (θ - 1)) :
    |∑ l ∈ Finset.range k, ξ.coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l| < (p : ℤ) ^ (k - 1) := by
  classical
  have hdvd := hS.dvd
  have := hS.neZero
  have hk := hcomp.2.1
  have hmem : ∀ l : ℕ, ξ.coeff (j₀ + (l : ZMod n)) ≠ 0 → s + (l : ZMod n₀) ∈ supp0 n₀ ξ := by
    intro l hl
    refine Finset.mem_image.mpr ⟨j₀ + l, mem_supp_iff.mpr hl, ?_⟩
    rw [residue_add hdvd, residue_natCast hdvd, hj₀]
  set L := (Finset.range k).filter fun l : ℕ ↦ ξ.coeff (j₀ + (l : ZMod n)) ≠ 0 with hL
  have hLθ : ∀ l ∈ L, l + θ ≤ k := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    by_contra hlt
    rw [not_le] at hlt
    apply hcomp.2.2.2.2
    refine Finset.mem_biUnion.mpr ⟨_, hmem l hl.2, mem_cycInterval.mpr ⟨k - l, by omega, ?_⟩⟩
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hl.1.le]
  have hLcard : L.card ≤ m := by
    refine le_trans ?_ hm
    refine Finset.card_le_card_of_injOn (fun l ↦ s + (l : ZMod n₀)) ?_ ?_
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_filter] at hl
      exact hmem l hl.2
    · intro l hl l' hl' h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl hl'
      have := congrArg ZMod.val (add_left_cancel h)
      rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  have hsumL : ∑ l ∈ Finset.range k, ξ.coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l =
      ∑ l ∈ L, ξ.coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l := by
    rw [hL, Finset.sum_filter_of_ne]
    intro l _ h h0
    exact h (by rw [h0, zero_mul])
  rw [hsumL]
  rcases L.eq_empty_or_nonempty with hLe | ⟨l₀, hl₀⟩
  · rw [hLe, Finset.sum_empty, abs_zero]
    positivity
  have hθk : θ ≤ k := by have := hLθ l₀ hl₀; omega
  have hm1 : 1 ≤ m := le_trans (Finset.card_pos.mpr ⟨l₀, hl₀⟩) hLcard
  -- the sum of the absolute values of the coefficients
  have hA : ∑ l ∈ L, (ξ.coeff (j₀ + (l : ZMod n))).natAbs ≤ p ^ (θ - 1) - 1 := by
    have h1 : m * ∑ l ∈ L, (ξ.coeff (j₀ + (l : ZMod n))).natAbs ≤ m * (p ^ (θ - 1) - 1) := by
      rw [Finset.mul_sum]
      calc ∑ l ∈ L, m * (ξ.coeff (j₀ + (l : ZMod n))).natAbs
          ≤ ∑ _l ∈ L, (p ^ (θ - 1) - 1) := Finset.sum_le_sum fun l _ ↦ by
            have := hcoeff (j₀ + (l : ZMod n))
            omega
        _ = L.card * (p ^ (θ - 1) - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * (p ^ (θ - 1) - 1) := Nat.mul_le_mul_right _ hLcard
    exact Nat.le_of_mul_le_mul_left h1 hm1
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpow : (1 : ℤ) ≤ (p : ℤ) ^ (θ - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  calc |∑ l ∈ L, ξ.coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l|
      ≤ ∑ l ∈ L, |ξ.coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ L, ((ξ.coeff (j₀ + (l : ZMod n))).natAbs : ℤ) * (p : ℤ) ^ (k - θ) :=
        Finset.sum_le_sum fun l hl ↦ by
          rw [abs_mul, abs_pow, abs_of_pos hp0, Int.natCast_natAbs]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p))
            ?_) (abs_nonneg _)
          have := hLθ l hl
          omega
    _ = ((∑ l ∈ L, (ξ.coeff (j₀ + (l : ZMod n))).natAbs : ℕ) : ℤ) * (p : ℤ) ^ (k - θ) := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ((p : ℤ) ^ (θ - 1) - 1) * (p : ℤ) ^ (k - θ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : ((∑ l ∈ L, (ξ.coeff (j₀ + (l : ZMod n))).natAbs : ℕ) : ℤ) ≤
            ((p ^ (θ - 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hA
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one] at this
        exact this
    _ < (p : ℤ) ^ (k - 1) := by
        have he : (p : ℤ) ^ (θ - 1) * (p : ℤ) ^ (k - θ) = (p : ℤ) ^ (k - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have : (0 : ℤ) < (p : ℤ) ^ (k - θ) := by positivity
        nlinarith

/-- `p^{k-1} ≤ ∑_{l<k} p^l ≤ p^k - 1` for `k ≥ 1`. -/
theorem geom_bounds (hp : 2 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (p : ℤ) ^ (k - 1) ≤ ∑ l ∈ Finset.range k, (p : ℤ) ^ l ∧
      ∑ l ∈ Finset.range k, (p : ℤ) ^ l ≤ (p : ℤ) ^ k - 1 := by
  constructor
  · exact Finset.single_le_sum (f := fun l ↦ (p : ℤ) ^ l)
      (fun l _ ↦ pow_nonneg (by positivity : (0 : ℤ) ≤ p) l)
      (Finset.mem_range.mpr (by omega))
  · have h := geom_sum_mul (p : ℤ) k
    have h1 : (1 : ℤ) ≤ (p : ℤ) - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp
      linarith
    have h0 : (0 : ℤ) ≤ ∑ l ∈ Finset.range k, (p : ℤ) ^ l :=
      Finset.sum_nonneg fun l _ ↦ pow_nonneg (by positivity) l
    nlinarith

/-- The lifts of `j̄` are the `j + n₀ q`, `q ∈ ℤ/Rℤ`. -/
theorem lifts_eq_image (hS : SubringSetup n n₀ R) [NeZero n] [NeZero R] (j : ZMod n) :
    lifts n (residue n₀ j) =
      (Finset.univ : Finset (ZMod R)).image fun q ↦ j + ((n₀ * q.val : ℕ) : ZMod n) := by
  have hdvd := hS.dvd
  ext i
  simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi
    obtain ⟨q, hq⟩ := (residue_eq_residue_iff hS j i).mp hi.symm
    refine ⟨(q : ZMod R), ?_⟩
    rw [hq]
    congr 1
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', hS.n_eq, Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_left, Nat.mod_mod]
  · rintro ⟨q, rfl⟩
    rw [residue_add hdvd, residue_natCast hdvd, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero]

/-- **Step 3 of the proof of `prop:basic`: the digit sum of `z`** (write-up:
`eq:inputside`).  Let `0 ≤ a'_s ≤ p - 1` for all `s`, `a'_s = 1` on
`I = ⋃_{s ∈ supp₀ ξ} [s, s+θ)`, `I ≠ ℤ/n₀ℤ`, `|supp₀ ξ| ≤ m` and `m |ξ_i| < p^{θ-1}` for
all `i`.  Then
`w(∑_j (a'_{j̄} + ξ_j) p^j) ≤ R ∑_{s ∉ I} a'_s + R (p-1) |I| + R |supp₀ ξ|`. -/
theorem digitSum_inputSide [NeZero n₀] (hS : SubringSetup n n₀ R) (hp : 3 ≤ p) {θ m : ℕ}
    (hθ : 1 ≤ θ) {a' : ZMod n₀ → ℤ} (ha0 : ∀ s, 0 ≤ a' s) (_ha1 : ∀ s, a' s ≤ (p : ℤ) - 1)
    {ξ : CyclicPoly n} (hI : ∀ s ∈ thicken (supp0 n₀ ξ) θ, a' s = 1)
    (hIne : ∃ s₀, s₀ ∉ thicken (supp0 n₀ ξ) θ) (hm : (supp0 n₀ ξ).card ≤ m)
    (hcoeff : ∀ i, m * (ξ.coeff i).natAbs < p ^ (θ - 1)) :
    (digitSum p n (powSum p n fun j => a' (residue n₀ j) + ξ.coeff j) : ℤ) ≤
      R * ∑ s ∈ Finset.univ \ thicken (supp0 n₀ ξ) θ, a' s +
        R * ((p : ℤ) - 1) * (thicken (supp0 n₀ ξ) θ).card + R * (supp0 n₀ ξ).card := by
  classical
  have := hS.neZero
  have hdvd := hS.dvd
  have hp2 : 2 ≤ p := by omega
  set S := supp0 n₀ ξ with hSdef
  set K := thicken S θ with hKdef
  have hKne : K ≠ Finset.univ := by
    obtain ⟨s₀, hs₀⟩ := hIne
    intro h
    exact hs₀ (h ▸ Finset.mem_univ s₀)
  have hSK : ∀ y ∈ S, y ∈ K := fun y hy ↦
    Finset.mem_biUnion.mpr ⟨y, hy, mem_cycInterval.mpr ⟨0, hθ, by simp⟩⟩
  obtain ⟨hF, hdisj⟩ := components_family K
  have hU : intervalUnion (components K) = K := intervalUnion_components hKne
  set c : ZMod n → ℤ := fun j ↦ a' (residue n₀ j) + ξ.coeff j with hcdef
  set X : ZMod n × ℕ → ℤ := fun b ↦
    ∑ l ∈ Finset.range b.2, c (b.1 + (l : ZMod n)) * (p : ℤ) ^ l with hX
  set bnd : ZMod n × ℕ → ℤ := fun b ↦
    if (residue n₀ b.1, b.2) ∈ components K then (b.2 : ℤ) * ((p : ℤ) - 1) + 1
    else a' (residue n₀ b.1) with hbnd
  have hres : ∀ (j : ZMod n) (l : ℕ),
      residue n₀ (j + (l : ZMod n)) = residue n₀ j + (l : ZMod n₀) := fun j l ↦ by
    rw [residue_add hdvd, residue_natCast hdvd]
  have hmemU : ∀ y : ZMod n₀, ∀ k : ℕ, 1 ≤ k → (y, k) ∈ components K → y ∈ K := by
    intro y k hk h
    rw [← hU]
    exact Finset.mem_biUnion.mpr ⟨_, h, mem_cycInterval.mpr ⟨0, hk, by simp⟩⟩
  have hblock : ∀ b ∈ blocks n₀ n (components K),
      0 ≤ X b ∧ ((Nat.digits p (X b).toNat).sum : ℤ) ≤ bnd b := by
    intro b hb
    rcases mem_blocks.mp hb with hbF | ⟨hbU, hb1⟩
    · have hcomp := mem_components.mp hbF
      have hk1 : 1 ≤ b.2 := hcomp.1
      have hX1 : X b = ∑ l ∈ Finset.range b.2, (p : ℤ) ^ l +
          ∑ l ∈ Finset.range b.2, ξ.coeff (b.1 + (l : ZMod n)) * (p : ℤ) ^ l := by
        simp only [hX, hcdef]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [hres, hI _ (hcomp.2.2.1 (mem_cycInterval.mpr ⟨l, Finset.mem_range.mp hl, rfl⟩))]
        ring
      have hpert := abs_lt.mp (abs_sum_coeff_lt hS hp2 hθ hcomp rfl hm hcoeff)
      obtain ⟨g1, g2⟩ := geom_bounds hp2 hk1
      have hpp : (p : ℤ) ^ (b.2 - 1) ≤ (p : ℤ) ^ b.2 :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
      have hXpos : 0 < X b := by rw [hX1]; linarith
      have hXlt : X b < 2 * (p : ℤ) ^ b.2 := by rw [hX1]; linarith
      refine ⟨hXpos.le, ?_⟩
      have hlt : (X b).toNat < 2 * p ^ b.2 := by
        have : ((X b).toNat : ℤ) < ((2 * p ^ b.2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hXpos.le]
          push_cast
          exact hXlt
        exact_mod_cast this
      have hd := digits_sum_le_of_lt_two_mul_pow hp2 hlt
      rw [show bnd b = (b.2 : ℤ) * ((p : ℤ) - 1) + 1 from ite_eq_left hbF]
      calc ((Nat.digits p (X b).toNat).sum : ℤ) ≤ ((b.2 * (p - 1) + 1 : ℕ) : ℤ) := by
            exact_mod_cast hd
        _ = (b.2 : ℤ) * ((p : ℤ) - 1) + 1 := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
            ring
    · rw [hU] at hbU
      have hξ0 : ξ.coeff b.1 = 0 := by
        by_contra h
        exact hbU (hSK _ (Finset.mem_image_of_mem _ (mem_supp_iff.mpr h)))
      have hXb : X b = a' (residue n₀ b.1) := by
        simp only [hX, hcdef, hb1, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
          pow_zero, mul_one, hξ0]
      have hnotF : (residue n₀ b.1, b.2) ∉ components K := fun h ↦
        hbU (hmemU _ _ (by omega) h)
      have hX0 : 0 ≤ X b := hXb ▸ ha0 _
      refine ⟨hX0, ?_⟩
      rw [show bnd b = a' (residue n₀ b.1) from ite_eq_right hnotF]
      have h1 := Nat.digit_sum_le p (X b).toNat
      calc ((Nat.digits p (X b).toNat).sum : ℤ) ≤ ((X b).toNat : ℤ) := by exact_mod_cast h1
        _ = a' (residue n₀ b.1) := by rw [Int.toNat_of_nonneg hX0, hXb]
  have hle := digitSum_powSum_le_blocks hS (by omega) c hF hdisj fun b hb ↦ (hblock b hb).1
  have hle' : (digitSum p n (powSum p n c) : ℤ) ≤ ∑ b ∈ blocks n₀ n (components K), bnd b := by
    calc (digitSum p n (powSum p n c) : ℤ)
        ≤ ((∑ b ∈ blocks n₀ n (components K), (Nat.digits p (X b).toNat).sum : ℕ) : ℤ) := by
          exact_mod_cast hle
      _ = ∑ b ∈ blocks n₀ n (components K), ((Nat.digits p (X b).toNat).sum : ℤ) :=
          Nat.cast_sum _ _
      _ ≤ ∑ b ∈ blocks n₀ n (components K), bnd b :=
          Finset.sum_le_sum fun b hb ↦ (hblock b hb).2
  have hfirst : ∑ cc ∈ components K, ∑ j₀ ∈ lifts n cc.1, bnd (j₀, cc.2) =
      ∑ cc ∈ components K, (R : ℤ) * ((cc.2 : ℤ) * ((p : ℤ) - 1) + 1) := by
    refine Finset.sum_congr rfl fun cc hcc ↦ ?_
    have hconst : ∀ j₀ ∈ lifts n cc.1, bnd (j₀, cc.2) = (cc.2 : ℤ) * ((p : ℤ) - 1) + 1 := by
      intro j₀ hj₀
      simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      refine ite_eq_left ?_
      rw [hj₀]
      exact hcc
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_lifts hS, nsmul_eq_mul]
  have hsecond : ∑ j ∈ Finset.univ.filter (fun j : ZMod n ↦
      residue n₀ j ∉ intervalUnion (components K)), bnd (j, 1) =
      (R : ℤ) * ∑ s ∈ Finset.univ \ K, a' s := by
    have hfilt : (Finset.univ.filter fun j : ZMod n ↦ residue n₀ j ∉ intervalUnion (components K)) =
        Finset.univ.filter fun j : ZMod n ↦ residue n₀ j ∈ Finset.univ \ K := by
      ext j
      simp [hU]
    rw [hfilt, ← nsmul_eq_mul, ← sum_filter_residue hS]
    refine Finset.sum_congr rfl fun j hj ↦ ite_eq_right ?_
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
    exact fun h ↦ hj (hmemU _ _ le_rfl h)
  have hsum2 : ∑ cc ∈ components K, (R : ℤ) * ((cc.2 : ℤ) * ((p : ℤ) - 1) + 1) =
      (R : ℤ) * ((p : ℤ) - 1) * K.card + R * (components K).card := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have : (∑ cc ∈ components K, (cc.2 : ℤ)) = K.card := by
      exact_mod_cast sum_components_snd hKne
    rw [this]
    ring
  rw [sum_blocks _ (fun cc hcc ↦ (hF cc hcc).1) bnd, hfirst, hsecond, hsum2] at hle'
  have hcard : ((components K).card : ℤ) ≤ S.card := by
    exact_mod_cast card_components_thicken_le S θ
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have := mul_le_mul_of_nonneg_left hcard hR0
  linarith

/-- **Step 4 of the proof of `prop:basic`: the digit sum of `-dz`** (write-up:
`eq:outputside`).  Let `q` be a family with `0 ≤ q_s ≤ p - 1`, `q_s ≤ 2` on
`I' = ⋃_{s ∈ supp₀ η'} [s, s+θ)` and `q_s = 0` on `𝓔`; let `η = η' + ∑_ν X^{j_ν} G_ν`
where the `𝓔_ν` are pairwise disjoint, `I' ∩ 𝓔 = ∅`, some `s_*` lies outside `I' ∪ 𝓔`,
`1 ≤ λ_ν ≤ b_ν`, (B3) holds for `η'` with `m ≥ |supp₀ η'|`, and (B4) holds.  Then
`w(∑_j (p-1-q_{j̄}-η_j) p^j) ≤ R ∑_{s∉I'} (p-1-q_s) + R(p-1)|I'| + R|supp₀ η'|
  - (p-1) ∑_ν n⁻_ν (b_ν - λ_ν)`. -/
theorem digitSum_outputSide [NeZero n₀] (hS : SubringSetup n n₀ R) (hp : 5 ≤ p)
    {θ m r : ℕ} (hθ : 1 ≤ θ) {q : ZMod n₀ → ℤ} (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∀ s, q s ≤ (p : ℤ) - 1) {η' : CyclicPoly n} {j : Fin r → ZMod n}
    {G : Fin r → CyclicPoly R} {b lam : Fin r → ℕ}
    (hI' : ∀ s ∈ thicken (supp0 n₀ η') θ, q s ≤ 2) (hE : ∀ s ∈ basicUnion n₀ j b, q s = 0)
    (hlam1 : ∀ ν, 1 ≤ lam ν) (hlamb : ∀ ν, lam ν ≤ b ν)
    (hdisjE : ∀ ν ν', ν ≠ ν' → Disjoint (basicInterval n₀ j b ν) (basicInterval n₀ j b ν'))
    (hdisjI' : Disjoint (thicken (supp0 n₀ η') θ) (basicUnion n₀ j b))
    (hne : ∃ s₀, s₀ ∉ thicken (supp0 n₀ η') θ ∧ s₀ ∉ basicUnion n₀ j b)
    (hm : (supp0 n₀ η').card ≤ m) (hcoeff : ∀ i, m * (η'.coeff i).natAbs < p ^ (θ - 1))
    (hG : ∀ ν q', ((G ν).coeff q').natAbs ≤ p ^ (lam ν - 1)) :
    (digitSum p n (powSum p n fun i =>
        (p : ℤ) - 1 - q (residue n₀ i) - (rowSum n n₀ η' j G).coeff i) : ℤ) ≤
      R * ∑ s ∈ Finset.univ \ thicken (supp0 n₀ η') θ, ((p : ℤ) - 1 - q s) +
        R * ((p : ℤ) - 1) * (thicken (supp0 n₀ η') θ).card + R * (supp0 n₀ η').card -
        ((p : ℤ) - 1) * ∑ ν, (negCount (G ν) : ℤ) * ((b ν : ℤ) - lam ν) := by
  classical
  have := hS.neZero
  have hdvd := hS.dvd
  have hp2 : 2 ≤ p := by omega
  have hR := hS.R_pos
  set S' := supp0 n₀ η' with hS'def
  set I' := thicken S' θ with hI'def
  set E := basicUnion n₀ j b with hEdef
  set η := rowSum n n₀ η' j G with hηdef
  set sν : Fin r → ZMod n₀ := fun ν ↦ residue n₀ (j ν) with hsν
  have hEmem : ∀ ν, ∀ x ∈ cycInterval (sν ν) (b ν), x ∈ E := fun ν x hx ↦
    Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, hx⟩
  have hb1 : ∀ ν, 1 ≤ b ν := fun ν ↦ (hlam1 ν).trans (hlamb ν)
  have hsνmem : ∀ ν, sν ν ∈ cycInterval (sν ν) (b ν) := fun ν ↦
    mem_cycInterval.mpr ⟨0, hb1 ν, by simp⟩
  obtain ⟨s₀, hs₀I', hs₀E⟩ := hne
  have hbn : ∀ ν, b ν < n₀ := by
    intro ν
    by_contra h
    rw [not_lt] at h
    apply hs₀E
    refine hEmem ν _ (mem_cycInterval.mpr ⟨(s₀ - sν ν).val, (ZMod.val_lt _).trans_le h, ?_⟩)
    rw [ZMod.natCast_zmod_val]
    ring
  have hI'ne : I' ≠ Finset.univ := fun h ↦ hs₀I' (h ▸ Finset.mem_univ _)
  have hS'I' : ∀ y ∈ S', y ∈ I' := fun y hy ↦
    Finset.mem_biUnion.mpr ⟨y, hy, mem_cycInterval.mpr ⟨0, hθ, by simp⟩⟩
  have hI'E : ∀ x, x ∈ I' → x ∉ E := fun x hx hxE ↦ Finset.disjoint_left.mp hdisjI' hx hxE
  have hsν_ne : ∀ ν ν', ν ≠ ν' → ∀ l : ℕ, l < b ν → sν ν + (l : ZMod n₀) ≠ sν ν' := by
    intro ν ν' hne l hl h
    refine Finset.disjoint_left.mp (hdisjE ν ν' hne) (mem_cycInterval.mpr ⟨l, hl, rfl⟩) ?_
    show sν ν + (l : ZMod n₀) ∈ cycInterval (sν ν') (b ν')
    rw [h]
    exact hsνmem ν'
  have hres : ∀ (i : ZMod n) (l : ℕ),
      residue n₀ (i + (l : ZMod n)) = residue n₀ i + (l : ZMod n₀) := fun i l ↦ by
    rw [residue_add hdvd, residue_natCast hdvd]
  -- the coefficients of `η`
  set row : Fin r → CyclicPoly n := fun ν ↦ xPow (j ν) * incl n n₀ (G ν) with hrowdef
  have hrow0 : ∀ ν i, residue n₀ i ≠ sν ν → (row ν).coeff i = 0 := fun ν i hi ↦ by
    by_contra h
    exact hi (residue_of_mem_supp_xPow_mul_incl hS _ _ (mem_supp_iff.mpr h))
  have hηcoeff : ∀ i, η.coeff i = η'.coeff i + ∑ ν, (row ν).coeff i := fun i ↦ by
    rw [hηdef, rowSum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  have hη'0 : ∀ i, residue n₀ i ∉ I' → η'.coeff i = 0 := fun i hi ↦ by
    by_contra h
    exact hi (hS'I' _ (Finset.mem_image_of_mem _ (mem_supp_iff.mpr h)))
  have hηI' : ∀ i, residue n₀ i ∉ E → η.coeff i = η'.coeff i := fun i hi ↦ by
    rw [hηcoeff, Finset.sum_eq_zero fun ν _ ↦ hrow0 ν i fun h ↦ hi (h ▸ hEmem ν _ (hsνmem ν)),
      add_zero]
  have hηE : ∀ ν i (l : ℕ), l < b ν → residue n₀ i = sν ν + (l : ZMod n₀) →
      η.coeff i = (row ν).coeff i := by
    intro ν i l hl h
    rw [hηcoeff, hη'0 i (by
      rw [h]
      exact fun hI ↦ hI'E _ hI (hEmem ν _ (mem_cycInterval.mpr ⟨l, hl, rfl⟩))), zero_add,
      Finset.sum_eq_single ν]
    · intro ν' _ hν'
      exact hrow0 ν' i (by rw [h]; exact hsν_ne ν ν' (Ne.symm hν') l hl)
    · intro h'
      exact absurd (Finset.mem_univ ν) h'
  -- the family of intervals
  set Ec : Finset (ZMod n₀ × ℕ) := Finset.univ.image fun ν ↦ (sν ν, b ν) with hEc
  set C := components I' with hCdef
  obtain ⟨hC, hCdisj⟩ := components_family I'
  have hCU : intervalUnion C = I' := intervalUnion_components hI'ne
  have hEc_inj : Function.Injective fun ν ↦ (sν ν, b ν) := by
    intro ν ν' h
    by_contra hne
    simp only [Prod.mk.injEq] at h
    exact hsν_ne ν ν' hne 0 (hb1 ν) (by simpa using h.1)
  have hmemEc : ∀ c ∈ Ec, ∃ ν, c = (sν ν, b ν) := fun c hc ↦ by
    obtain ⟨ν, -, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨ν, rfl⟩
  have hCsub : ∀ c ∈ C, cycInterval c.1 c.2 ⊆ I' := fun c hc ↦ (mem_components.mp hc).2.2.1
  have hFfam : ∀ c ∈ C ∪ Ec, 1 ≤ c.2 ∧ c.2 < n₀ := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hC c hc
    · obtain ⟨ν, rfl⟩ := hmemEc c hc
      exact ⟨hb1 ν, hbn ν⟩
  have hCE : ∀ c ∈ C, ∀ ν, Disjoint (cycInterval c.1 c.2) (cycInterval (sν ν) (b ν)) :=
    fun c hc ν ↦ Finset.disjoint_left.mpr fun x hx hx' ↦ hI'E x (hCsub c hc hx) (hEmem ν x hx')
  have hFdisj : ∀ c ∈ C ∪ Ec, ∀ c' ∈ C ∪ Ec, c ≠ c' →
      Disjoint (cycInterval c.1 c.2) (cycInterval c'.1 c'.2) := by
    intro c hc c' hc' hne
    rcases Finset.mem_union.mp hc with hc | hc <;> rcases Finset.mem_union.mp hc' with hc' | hc'
    · exact hCdisj c hc c' hc' hne
    · obtain ⟨ν', rfl⟩ := hmemEc c' hc'
      exact hCE c hc ν'
    · obtain ⟨ν, rfl⟩ := hmemEc c hc
      exact (hCE c' hc' ν).symm
    · obtain ⟨ν, rfl⟩ := hmemEc c hc
      obtain ⟨ν', rfl⟩ := hmemEc c' hc'
      exact hdisjE ν ν' fun h ↦ hne (by rw [h])
  have hCEc : Disjoint C Ec := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨ν, rfl⟩ := hmemEc c hc'
    exact hI'E _ (hCsub _ hc (hsνmem ν)) (hEmem ν _ (hsνmem ν))
  have hFU : intervalUnion (C ∪ Ec) = I' ∪ E := by
    rw [intervalUnion, Finset.union_biUnion, ← intervalUnion, hCU, hEc, Finset.image_biUnion]
    rfl
  -- the block values
  set c : ZMod n → ℤ := fun i ↦ (p : ℤ) - 1 - q (residue n₀ i) - η.coeff i with hcdef
  set X : ZMod n × ℕ → ℤ := fun bb ↦
    ∑ l ∈ Finset.range bb.2, c (bb.1 + (l : ZMod n)) * (p : ℤ) ^ l with hX
  set Y : ZMod n × ℕ → ℤ := fun bb ↦ ((Nat.digits p (X bb).toNat).sum : ℤ) with hY
  have hp1 : (1 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast hp
    linarith
  -- components of `I'`
  have hcomp : ∀ cc ∈ C, ∀ j₀ ∈ lifts n cc.1,
      0 ≤ X (j₀, cc.2) ∧ Y (j₀, cc.2) ≤ (cc.2 : ℤ) * ((p : ℤ) - 1) + 1 := by
    intro cc hcc j₀ hj₀
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
    have hcp := mem_components.mp hcc
    have hk1 : 1 ≤ cc.2 := hcp.1
    have hin : ∀ l ∈ Finset.range cc.2, cc.1 + (l : ZMod n₀) ∈ I' := fun l hl ↦
      hcp.2.2.1 (mem_cycInterval.mpr ⟨l, Finset.mem_range.mp hl, rfl⟩)
    have hX1 : X (j₀, cc.2) = ∑ l ∈ Finset.range cc.2, ((p : ℤ) - 1 - q (cc.1 + (l : ZMod n₀))) *
        (p : ℤ) ^ l - ∑ l ∈ Finset.range cc.2, η'.coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l := by
      simp only [hX, hcdef]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have h1 := hin l hl
      rw [hres, hj₀, hηI' _ (by rw [hres, hj₀]; exact hI'E _ h1)]
      ring
    have hpert := abs_lt.mp (abs_sum_coeff_lt hS hp2 hθ hcp hj₀ hm hcoeff)
    obtain ⟨g1, -⟩ := geom_bounds hp2 hk1
    have hgeo := geom_sum_mul (p : ℤ) cc.2
    have hA1 : ∑ l ∈ Finset.range cc.2, (p : ℤ) ^ l ≤ ∑ l ∈ Finset.range cc.2,
        ((p : ℤ) - 1 - q (cc.1 + (l : ZMod n₀))) * (p : ℤ) ^ l := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have := hI' _ (hin l hl)
      have hpl : (0 : ℤ) ≤ (p : ℤ) ^ l := by positivity
      nlinarith
    have hA2 : ∑ l ∈ Finset.range cc.2, ((p : ℤ) - 1 - q (cc.1 + (l : ZMod n₀))) * (p : ℤ) ^ l ≤
        (∑ l ∈ Finset.range cc.2, (p : ℤ) ^ l) * ((p : ℤ) - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have := hq0 (cc.1 + (l : ZMod n₀))
      have hpl : (0 : ℤ) ≤ (p : ℤ) ^ l := by positivity
      nlinarith
    have hpp : (p : ℤ) ^ (cc.2 - 1) ≤ (p : ℤ) ^ cc.2 :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
    have hXpos : 0 < X (j₀, cc.2) := by rw [hX1]; linarith
    have hXlt : X (j₀, cc.2) < 2 * (p : ℤ) ^ cc.2 := by rw [hX1]; linarith
    refine ⟨hXpos.le, ?_⟩
    have hlt : (X (j₀, cc.2)).toNat < 2 * p ^ cc.2 := by
      have : ((X (j₀, cc.2)).toNat : ℤ) < ((2 * p ^ cc.2 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hXpos.le]
        push_cast
        exact hXlt
      exact_mod_cast this
    have hd := digits_sum_le_of_lt_two_mul_pow hp2 hlt
    calc Y (j₀, cc.2) ≤ ((cc.2 * (p - 1) + 1 : ℕ) : ℤ) := by
          simp only [hY]
          exact_mod_cast hd
      _ = (cc.2 : ℤ) * ((p : ℤ) - 1) + 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
          ring
  -- the intervals `𝓔_ν`
  have hEblock : ∀ ν (qq : ZMod R),
      0 ≤ X (j ν + ((n₀ * qq.val : ℕ) : ZMod n), b ν) ∧
        Y (j ν + ((n₀ * qq.val : ℕ) : ZMod n), b ν) ≤ (b ν : ℤ) * ((p : ℤ) - 1) -
          (if (G ν).coeff qq < 0 then ((b ν : ℤ) - lam ν) * ((p : ℤ) - 1) else 0) := by
    intro ν qq
    set j₀ := j ν + ((n₀ * qq.val : ℕ) : ZMod n) with hj₀def
    have hj₀ : residue n₀ j₀ = sν ν := by
      rw [hj₀def, residue_add hdvd, residue_natCast hdvd, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, add_zero]
    have hg : (row ν).coeff j₀ = (G ν).coeff qq := coeff_xPow_mul_incl hS _ _ _
    have hX1 : X (j₀, b ν) = ∑ l ∈ Finset.range (b ν), ((p : ℤ) - 1) * (p : ℤ) ^ l -
        (G ν).coeff qq := by
      have hsplit : X (j₀, b ν) = ∑ l ∈ Finset.range (b ν), ((p : ℤ) - 1) * (p : ℤ) ^ l -
          ∑ l ∈ Finset.range (b ν), (row ν).coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l := by
        simp only [hX, hcdef]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl' := Finset.mem_range.mp hl
        rw [hres, hj₀, hE _ (hEmem ν _ (mem_cycInterval.mpr ⟨l, hl', rfl⟩)),
          hηE ν _ l hl' (by rw [hres, hj₀])]
        ring
      have hsec : ∑ l ∈ Finset.range (b ν), (row ν).coeff (j₀ + (l : ZMod n)) * (p : ℤ) ^ l =
          (G ν).coeff qq := by
        rw [Finset.sum_eq_single 0]
        · simp [hg]
        · intro l hl hl0
          have hl' := Finset.mem_range.mp hl
          have hbn' := hbn ν
          rw [hrow0 ν _ (by
            rw [hres, hj₀]
            intro h
            have h' := congrArg ZMod.val (add_eq_left.mp h)
            rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at h'
            exact hl0 h'), zero_mul]
        · intro h
          exact absurd (Finset.mem_range.mpr (hb1 ν)) h
      rw [hsplit, hsec]
    have hgeo : ∑ l ∈ Finset.range (b ν), ((p : ℤ) - 1) * (p : ℤ) ^ l = (p : ℤ) ^ b ν - 1 := by
      rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
    rw [hgeo] at hX1
    have hGb := hG ν qq
    have hlam : (p : ℤ) ^ (lam ν - 1) ≤ (p : ℤ) ^ (b ν - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by have := hlamb ν; omega)
    have hpb : (p : ℤ) ^ b ν = (p : ℤ) * (p : ℤ) ^ (b ν - 1) := by
      rw [← pow_succ']
      congr 1
      have := hb1 ν
      omega
    have hp0 : (1 : ℤ) ≤ (p : ℤ) ^ (b ν - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have hGabs : |((G ν).coeff qq : ℤ)| ≤ (p : ℤ) ^ (lam ν - 1) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hGb
    have hp5 : (5 : ℤ) ≤ p := by exact_mod_cast hp
    by_cases hneg : (G ν).coeff qq < 0
    · rw [ite_eq_left hneg]
      set y := -(G ν).coeff qq - 1 with hy
      have hy0 : 0 ≤ y := by omega
      have hylt : y < (p : ℤ) ^ (lam ν - 1) := by
        have := (abs_le.mp hGabs).1
        omega
      have hXeq : X (j₀, b ν) = (p : ℤ) ^ b ν + y := by rw [hX1, hy]; ring
      have hXpos : 0 ≤ X (j₀, b ν) := by rw [hXeq]; positivity
      refine ⟨hXpos, ?_⟩
      have hyN : y.toNat < p ^ (lam ν - 1) := by
        have : (y.toNat : ℤ) < ((p ^ (lam ν - 1) : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hy0]
          push_cast
          exact hylt
        exact_mod_cast this
      have hyb : y.toNat < p ^ b ν := lt_of_lt_of_le hyN
        (Nat.pow_le_pow_right (by omega) (by have := hlamb ν; omega))
      have hXN : (X (j₀, b ν)).toNat = p ^ b ν + y.toNat := by
        have : ((X (j₀, b ν)).toNat : ℤ) = ((p ^ b ν + y.toNat : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hXpos, hXeq]
          push_cast
          rw [Int.toNat_of_nonneg hy0]
        exact_mod_cast this
      have h1 := digits_sum_pow_add_le hp2 hyb
      have h2 := digits_sum_le_of_lt_pow hp2 hyN
      have hlam1' := hlam1 ν
      calc Y (j₀, b ν) ≤ ((1 + (lam ν - 1) * (p - 1) : ℕ) : ℤ) := by
            simp only [hY, hXN]
            exact_mod_cast h1.trans (by omega)
        _ ≤ (b ν : ℤ) * ((p : ℤ) - 1) - ((b ν : ℤ) - lam ν) * ((p : ℤ) - 1) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hlam1']
            nlinarith
    · rw [ite_eq_right hneg, sub_zero]
      have hX0 : 0 ≤ X (j₀, b ν) := by
        rw [hX1]
        have := (abs_le.mp hGabs).2
        nlinarith
      refine ⟨hX0, ?_⟩
      have hXlt : (X (j₀, b ν)).toNat < p ^ b ν := by
        have : ((X (j₀, b ν)).toNat : ℤ) < ((p ^ b ν : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hX0, hX1]
          push_cast
          omega
        exact_mod_cast this
      have hd := digits_sum_le_of_lt_pow hp2 hXlt
      calc Y (j₀, b ν) ≤ ((b ν * (p - 1) : ℕ) : ℤ) := by
            simp only [hY]
            exact_mod_cast hd
        _ = (b ν : ℤ) * ((p : ℤ) - 1) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
            ring
  -- singletons
  have hsingle : ∀ i, residue n₀ i ∉ I' ∪ E →
      0 ≤ X (i, 1) ∧ Y (i, 1) ≤ (p : ℤ) - 1 - q (residue n₀ i) := by
    intro i hi
    rw [Finset.mem_union, not_or] at hi
    have hXi : X (i, 1) = (p : ℤ) - 1 - q (residue n₀ i) := by
      simp only [hX, hcdef, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
        pow_zero, mul_one]
      rw [hηI' i hi.2, hη'0 i hi.1, sub_zero]
    have hX0 : 0 ≤ X (i, 1) := by rw [hXi]; have := hq1 (residue n₀ i); linarith
    refine ⟨hX0, ?_⟩
    have h1 := Nat.digit_sum_le p (X (i, 1)).toNat
    calc Y (i, 1) ≤ ((X (i, 1)).toNat : ℤ) := by simp only [hY]; exact_mod_cast h1
      _ = (p : ℤ) - 1 - q (residue n₀ i) := by rw [Int.toNat_of_nonneg hX0, hXi]
  have : NeZero R := hS.neZeroR
  -- every block is nonnegative
  have hxall : ∀ bb ∈ blocks n₀ n (C ∪ Ec), 0 ≤ X bb := by
    intro bb hbb
    rcases mem_blocks.mp hbb with hF | ⟨hU, h1⟩
    · rcases Finset.mem_union.mp hF with hFC | hFE
      · exact (hcomp _ hFC bb.1 (by simp [lifts])).1
      · obtain ⟨ν, hν⟩ := hmemEc _ hFE
        simp only [Prod.mk.injEq] at hν
        have hmem : bb.1 ∈ lifts n (residue n₀ (j ν)) := by
          simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hν.1
        rw [lifts_eq_image hS] at hmem
        obtain ⟨qq, -, hqq⟩ := Finset.mem_image.mp hmem
        have h := (hEblock ν qq).1
        rw [hqq, ← hν.2] at h
        exact h
    · rw [hFU] at hU
      have h := (hsingle bb.1 hU).1
      rw [← h1] at h
      exact h
  have hle := digitSum_powSum_le_blocks hS (by omega) c hFfam hFdisj hxall
  have hle' : (digitSum p n (powSum p n c) : ℤ) ≤ ∑ bb ∈ blocks n₀ n (C ∪ Ec), Y bb := by
    calc (digitSum p n (powSum p n c) : ℤ)
        ≤ ((∑ bb ∈ blocks n₀ n (C ∪ Ec), (Nat.digits p (X bb).toNat).sum : ℕ) : ℤ) := by
          exact_mod_cast hle
      _ = ∑ bb ∈ blocks n₀ n (C ∪ Ec), Y bb := Nat.cast_sum _ _
  rw [sum_blocks _ (fun cc hcc ↦ (hFfam cc hcc).1) Y, Finset.sum_union hCEc, hEc,
    Finset.sum_image fun ν _ ν' _ h ↦ hEc_inj h] at hle'
  -- the components of `I'`
  have hP1 : ∑ cc ∈ C, ∑ j₀ ∈ lifts n cc.1, Y (j₀, cc.2) ≤
      (R : ℤ) * ((p : ℤ) - 1) * I'.card + R * C.card := by
    calc ∑ cc ∈ C, ∑ j₀ ∈ lifts n cc.1, Y (j₀, cc.2)
        ≤ ∑ cc ∈ C, ∑ _j₀ ∈ lifts n cc.1, ((cc.2 : ℤ) * ((p : ℤ) - 1) + 1) :=
          Finset.sum_le_sum fun cc hcc ↦ Finset.sum_le_sum fun j₀ hj₀ ↦ (hcomp cc hcc j₀ hj₀).2
      _ = ∑ cc ∈ C, (R : ℤ) * ((cc.2 : ℤ) * ((p : ℤ) - 1) + 1) := by
          refine Finset.sum_congr rfl fun cc _ ↦ ?_
          rw [Finset.sum_const, card_lifts hS, nsmul_eq_mul]
      _ = (R : ℤ) * ((p : ℤ) - 1) * I'.card + R * C.card := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            nsmul_eq_mul, mul_one]
          have : (∑ cc ∈ C, (cc.2 : ℤ)) = I'.card := by exact_mod_cast sum_components_snd hI'ne
          rw [this]
          ring
  -- the intervals `𝓔_ν`
  have hP2 : ∀ ν, ∑ j₀ ∈ lifts n (sν ν), Y (j₀, b ν) ≤
      (R : ℤ) * b ν * ((p : ℤ) - 1) - ((b ν : ℤ) - lam ν) * ((p : ℤ) - 1) * negCount (G ν) := by
    intro ν
    rw [show sν ν = residue n₀ (j ν) from rfl, lifts_eq_image hS,
      Finset.sum_image fun a _ a' _ h ↦ incl_fun_injective hS (add_left_cancel h)]
    calc ∑ qq : ZMod R, Y (j ν + ((n₀ * qq.val : ℕ) : ZMod n), b ν)
        ≤ ∑ qq : ZMod R, ((b ν : ℤ) * ((p : ℤ) - 1) -
            (if (G ν).coeff qq < 0 then ((b ν : ℤ) - lam ν) * ((p : ℤ) - 1) else 0)) :=
          Finset.sum_le_sum fun qq _ ↦ (hEblock ν qq).2
      _ = (R : ℤ) * b ν * ((p : ℤ) - 1) -
            ((b ν : ℤ) - lam ν) * ((p : ℤ) - 1) * negCount (G ν) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
            Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
            nsmul_eq_mul]
          have hcnt : (Finset.univ.filter fun qq : ZMod R ↦ (G ν).coeff qq < 0).card =
              negCount (G ν) := by
            unfold negCount
            congr 1
            ext qq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
            exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
          rw [hcnt]
          ring
  -- singletons
  have hP3 : ∑ i ∈ Finset.univ.filter (fun i : ZMod n ↦
      residue n₀ i ∉ intervalUnion (C ∪ Ec)), Y (i, 1) ≤
      (R : ℤ) * ∑ s ∈ Finset.univ \ (I' ∪ E), ((p : ℤ) - 1 - q s) := by
    have hfilt : (Finset.univ.filter fun i : ZMod n ↦ residue n₀ i ∉ intervalUnion (C ∪ Ec)) =
        Finset.univ.filter fun i : ZMod n ↦ residue n₀ i ∈ Finset.univ \ (I' ∪ E) := by
      ext i
      simp [hFU]
    rw [hfilt, ← nsmul_eq_mul, ← sum_filter_residue hS]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    exact (hsingle i hi).2
  -- `∑_{s ∉ I'} (p - 1 - q_s)`
  have hEcard : (E.card : ℤ) = ∑ ν, (b ν : ℤ) := by
    have : E.card = ∑ ν, b ν := by
      rw [hEdef, basicUnion, Finset.card_biUnion fun ν _ ν' _ hne ↦ hdisjE ν ν' hne]
      exact Finset.sum_congr rfl fun ν _ ↦ card_cycInterval _ (hbn ν).le
    exact_mod_cast this
  have hsplit : ∑ s ∈ Finset.univ \ I', ((p : ℤ) - 1 - q s) =
      ∑ s ∈ Finset.univ \ (I' ∪ E), ((p : ℤ) - 1 - q s) + ((p : ℤ) - 1) * ∑ ν, (b ν : ℤ) := by
    have hsub : E ⊆ Finset.univ \ I' := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hI'E x h hx⟩
    rw [← Finset.sum_sdiff hsub]
    have hset : (Finset.univ \ I') \ E = Finset.univ \ (I' ∪ E) := by
      ext x
      simp [not_or]
    have hEsum : ∑ s ∈ E, ((p : ℤ) - 1 - q s) = ((p : ℤ) - 1) * E.card := by
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hE s hs, sub_zero], Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hset, hEsum, hEcard]
  have hCcard : (C.card : ℤ) ≤ S'.card := by exact_mod_cast card_components_thicken_le S' θ
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hsumν : ∑ ν, ((R : ℤ) * b ν * ((p : ℤ) - 1) -
      ((b ν : ℤ) - lam ν) * ((p : ℤ) - 1) * negCount (G ν)) =
      (R : ℤ) * ((p : ℤ) - 1) * ∑ ν, (b ν : ℤ) -
        ((p : ℤ) - 1) * ∑ ν, (negCount (G ν) : ℤ) * ((b ν : ℤ) - lam ν) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun ν _ ↦ by ring
    · exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hP2' := Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) ↦ hP2 ν
  rw [hsumν] at hP2'
  rw [hsplit]
  have := mul_le_mul_of_nonneg_left hCcard hR0
  nlinarith

end DembowskiOstrom.Localization
