module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import DembowskiOstrom.Circulants.Coset

@[expose] public section

/-!
# Reduction to full support

Write-up: `circulants.tex`, Section "Reduction to full support", label
`lem:reduction`.

By `lem:coset`, `V = k₀ + H` with `|H| = s`; then `s ∣ t` and `H` is the image of the
injective homomorphism `ι : ℤ/sℤ → ℤ/tℤ`, `ι(l) = (t/s) l`.  This is
`exists_isSupportCoset`, phrased with the predicate `S.IsSupportCoset k₀`
(`V = k₀ + ι(ℤ/sℤ)`).  The circulant `Γ̄ = ∑_l c_{ι(l) - k₀} S̄^l` of size `s` has the
coefficients `S.reducedCoeff k₀`, and its inverse has the coefficients
`S.reducedAlpha k₀ = (α_{k₀ + ι(l)})_l`.

`ι` is the plain function `l ↦ (t/s) · l.val`; it is an additive homomorphism and
injective when `s ∣ t` (`iota_add`, `iota_injective`).
-/

namespace DembowskiOstrom

/-- `ι : ℤ/sℤ → ℤ/tℤ`, `ι(l) = (t/s) l` (write-up: Section "Reduction to full support",
circulants.tex).  A total function; it is an injective additive homomorphism with image
the subgroup of order `s` when `s ∣ t` and `t ≠ 0`. -/
def iota (t s : ℕ) (l : ZMod s) : ZMod t :=
  ((t / s : ℕ) : ZMod t) * (l.val : ZMod t)

/-- **`ι` is additive** (write-up: Section "Reduction to full support",
circulants.tex). -/
theorem iota_add {t s : ℕ} (hs : s ∣ t) (l l' : ZMod s) :
    iota t s (l + l') = iota t s l + iota t s l' := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · obtain rfl : t = 0 := Nat.eq_zero_of_zero_dvd hs
    simp [iota]
  have : NeZero s := ⟨hs0.ne'⟩
  have key : ∀ m : ℕ, ((t / s : ℕ) : ZMod t) * ((m % s : ℕ) : ZMod t) =
      ((t / s : ℕ) : ZMod t) * (m : ZMod t) := by
    intro m
    conv_rhs => rw [← Nat.mod_add_div m s]
    push_cast
    rw [mul_add, ← mul_assoc, ← Nat.cast_mul (t / s) s, Nat.div_mul_cancel hs, ZMod.natCast_self,
      zero_mul, add_zero]
  unfold iota
  rw [ZMod.val_add, key]
  push_cast
  ring

/-- `ι 0 = 0`. -/
theorem iota_zero (t s : ℕ) : iota t s 0 = 0 := by
  simp [iota]

/-- `ι(-l) = -ι(l)`. -/
theorem iota_neg {t s : ℕ} (hs : s ∣ t) (l : ZMod s) : iota t s (-l) = -iota t s l := by
  have h := iota_add hs l (-l)
  rw [add_neg_cancel, iota_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- `ι(l - l') = ι(l) - ι(l')`. -/
theorem iota_sub {t s : ℕ} (hs : s ∣ t) (l l' : ZMod s) :
    iota t s (l - l') = iota t s l - iota t s l' := by
  rw [sub_eq_add_neg, iota_add hs, iota_neg hs, ← sub_eq_add_neg]

/-- `H = ι(ℤ/sℤ)` is closed under translation by its elements. -/
theorem exists_iota_add_iff {t s : ℕ} (hs : s ∣ t) (g : ZMod t) (l : ZMod s) :
    (∃ l', g + iota t s l = iota t s l') ↔ ∃ l', g = iota t s l' := by
  constructor
  · rintro ⟨l', h⟩
    exact ⟨l' - l, by rw [iota_sub hs, ← h]; abel⟩
  · rintro ⟨l', rfl⟩
    exact ⟨l' + l, (iota_add hs l' l).symm⟩

/-- `H = ι(ℤ/sℤ)` is closed under negation. -/
theorem exists_iota_neg_iff {t s : ℕ} (hs : s ∣ t) (g : ZMod t) :
    (∃ l, -g = iota t s l) ↔ ∃ l, g = iota t s l := by
  constructor
  · rintro ⟨l, h⟩
    exact ⟨-l, by rw [iota_neg hs, ← h, neg_neg]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨-l, by rw [iota_neg hs]⟩

/-- **`ι` is injective** (write-up: Section "Reduction to full support",
circulants.tex). -/
theorem iota_injective {t s : ℕ} [NeZero t] (hs : s ∣ t) : Function.Injective (iota t s) := by
  intro l l' h
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by
    rintro rfl
    exact NeZero.ne t (Nat.eq_zero_of_zero_dvd hs))
  have : NeZero s := ⟨hs0.ne'⟩
  have hts : 0 < t / s := Nat.div_pos (Nat.le_of_dvd (NeZero.pos t) hs) hs0
  have hlt : ∀ m : ZMod s, t / s * m.val < t := fun m ↦ by
    calc t / s * m.val < t / s * s := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt m) hts
      _ = t := Nat.div_mul_cancel hs
  unfold iota at h
  rw [← Nat.cast_mul, ← Nat.cast_mul] at h
  have h' := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt l), ZMod.val_cast_of_lt (hlt l')] at h'
  exact ZMod.val_injective s (Nat.eq_of_mul_eq_mul_left hts h')

/-- The coordinate `φ : ℤ/tℤ → ℤ/sℤ`, `φ(g) = ⌊⟨g⟩/(t/s)⌋` (write-up: proof of
`lem:reduction`(b), circulants.tex: it replaces the choice of coset representatives
`ϱ + ι(l) ↦ l`). -/
def cosetCoord (t s : ℕ) (g : ZMod t) : ZMod s :=
  ((g.val / (t / s) : ℕ) : ZMod s)

/-- **`φ(g + ι l) = φ(g) + l`**. -/
theorem cosetCoord_add_iota {t s : ℕ} [NeZero t] (hs : s ∣ t) (g : ZMod t) (l : ZMod s) :
    cosetCoord t s (g + iota t s l) = cosetCoord t s g + l := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by
    rintro rfl
    exact NeZero.ne t (Nat.eq_zero_of_zero_dvd hs))
  have : NeZero s := ⟨hs0.ne'⟩
  have hd : 0 < t / s := Nat.div_pos (Nat.le_of_dvd (NeZero.pos t) hs) hs0
  have hlt : t / s * l.val < t := by
    calc t / s * l.val < t / s * s := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt l) hd
      _ = t := Nat.div_mul_cancel hs
  have key : ∀ m : ℕ, m % t / (t / s) = m / (t / s) % s := by
    intro m
    have := Nat.mod_mul_right_div_self m (t / s) s
    rwa [Nat.div_mul_cancel hs] at this
  unfold cosetCoord iota
  rw [← Nat.cast_mul, ZMod.val_add, ZMod.val_cast_of_lt hlt, key, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ hd, Nat.cast_add, ZMod.natCast_zmod_val]

/-- **The fibres of `φ` have `t/s` elements.** -/
theorem card_cosetCoord_fiber {t s : ℕ} [NeZero t] (hs : s ∣ t) (m : ZMod s) :
    (Finset.univ.filter fun g : ZMod t ↦ cosetCoord t s g = m).card = t / s := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by
    rintro rfl
    exact NeZero.ne t (Nat.eq_zero_of_zero_dvd hs))
  have : NeZero s := ⟨hs0.ne'⟩
  have htrans : ∀ m l : ZMod s,
      (Finset.univ.filter fun g : ZMod t ↦ cosetCoord t s g = m).card =
        (Finset.univ.filter fun g : ZMod t ↦ cosetCoord t s g = m + l).card := by
    intro m l
    refine Finset.card_nbij' (fun g ↦ g + iota t s l) (fun g ↦ g + iota t s (-l)) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      rw [cosetCoord_add_iota hs, hg]
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      rw [cosetCoord_add_iota hs, hg, add_neg_cancel_right]
    · intro g _
      simp only
      rw [add_assoc, ← iota_add hs, add_neg_cancel, iota_zero, add_zero]
    · intro g _
      simp only
      rw [add_assoc, ← iota_add hs, neg_add_cancel, iota_zero, add_zero]
  have hall : ∀ m : ZMod s, (Finset.univ.filter fun g : ZMod t ↦ cosetCoord t s g = m).card =
      (Finset.univ.filter fun g : ZMod t ↦ cosetCoord t s g = 0).card := by
    intro m
    rw [htrans 0 m, zero_add]
  have htot : t = s * (Finset.univ.filter fun g : ZMod t ↦ cosetCoord t s g = 0).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := cosetCoord t s) (s := Finset.univ)
      (t := Finset.univ) fun g _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Finset.card_univ, ZMod.card, Finset.sum_congr rfl fun m _ ↦ hall m, Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul] at this
    exact this
  rw [hall m]
  exact (Nat.div_eq_of_eq_mul_right hs0 htot).symm

/-- **Sums along `φ`**: `∑_g F(φ(g)) = (t/s) ∑_m F(m)` (write-up: proof of
`lem:reduction`(b): "every coordinate of `x̄` occurs exactly `t/s` times"). -/
theorem sum_comp_cosetCoord {t s : ℕ} [NeZero t] [NeZero s] (hs : s ∣ t) (F : ZMod s → ℝ) :
    ∑ g : ZMod t, F (cosetCoord t s g) = ((t / s : ℕ) : ℝ) * ∑ m, F m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cosetCoord t s) (t := Finset.univ)
    (fun g _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
    card_cosetCoord_fiber hs m, nsmul_eq_mul]

/-- **Reindexing over `H - k₀`**: if `f` vanishes outside `ι(ℤ/sℤ) - k₀`, then
`∑_l f(ι(l) - k₀) = ∑_a f(a)`. -/
theorem sum_comp_iota_sub {t s : ℕ} [NeZero t] [NeZero s] (hs : s ∣ t) {M : Type*} [AddCommMonoid M]
    (k₀ : ZMod t) (f : ZMod t → M) (hf : ∀ a, (∀ l : ZMod s, a + k₀ ≠ iota t s l) → f a = 0) :
    ∑ l : ZMod s, f (iota t s l - k₀) = ∑ a, f a := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := fun l ↦ iota t s l - k₀) (f := f)
    fun l _ l' _ h ↦ iota_injective hs (sub_left_inj.mp h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ hf a fun l hl ↦ ha ?_
  exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [← hl]; abel⟩

/-- **Reindexing over `k₀ + H`**: if `f` vanishes outside `k₀ + ι(ℤ/sℤ)`, then
`∑_l f(k₀ + ι(l)) = ∑_k f(k)`. -/
theorem sum_comp_add_iota {t s : ℕ} [NeZero t] [NeZero s] (hs : s ∣ t) {M : Type*} [AddCommMonoid M]
    (k₀ : ZMod t) (f : ZMod t → M) (hf : ∀ k, (∀ l : ZMod s, k ≠ k₀ + iota t s l) → f k = 0) :
    ∑ l : ZMod s, f (k₀ + iota t s l) = ∑ k, f k := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := fun l ↦ k₀ + iota t s l) (f := f)
    fun l _ l' _ h ↦ iota_injective hs (add_left_cancel h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hf k fun l hl ↦ hk ?_
  exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl.symm⟩

/-- **A convolution criterion for inverses**: if `∑_l γ_l δ_{n-l} = [n = 0]` for all `n`,
then `(∑ γ_l S^l)(∑ δ_l S^l) = 1`. -/
theorem realCirculant_realCirculant_eq_self {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (γ δ : G → ℝ) (h : ∀ n, ∑ l, γ l * δ (n - l) = if n = 0 then 1 else 0)
    (x : G → ℝ) : realCirculant γ (realCirculant δ x) = x := by
  funext m
  simp only [realCirculant, Finset.mul_sum]
  have hre : ∀ l, ∑ l', γ l * (δ l' * x (m + l + l')) = ∑ n, γ l * δ (n - l) * x (m + n) := by
    intro l
    refine (Fintype.sum_equiv (Equiv.subRight l) _ _ fun n ↦ ?_).symm
    simp only [Equiv.subRight_apply]
    rw [show m + l + (n - l) = m + n by abel]
    ring
  rw [Finset.sum_congr rfl fun l _ ↦ hre l, Finset.sum_comm]
  simp only [← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, add_zero]

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- `V = k₀ + ι(ℤ/sℤ)`: the support of `Γ⁻¹` is the coset `k₀ + H` with `H = ι(ℤ/sℤ)`
(write-up: Section "Reduction to full support", circulants.tex). -/
def IsSupportCoset (k₀ : ZMod t) : Prop :=
  ∀ k, S.alpha k ≠ 0 ↔ ∃ l : ZMod S.invSupportCard, k = k₀ + iota t S.invSupportCard l

/-- **`V` is a coset of `ι(ℤ/sℤ)`** (write-up: first paragraph of Section "Reduction to
full support", circulants.tex): `s ∣ t`, and `V = k₀ + ι(ℤ/sℤ)` for some `k₀`.  (From
`lem:coset`, since the subgroup of order `s` of the cyclic group `ℤ/tℤ` is
`ι(ℤ/sℤ)`.) -/
theorem exists_isSupportCoset :
    S.invSupportCard ∣ t ∧ ∃ k₀ : ZMod t, S.IsSupportCoset k₀ := by
  classical
  obtain ⟨H, hHcard, k₀, hk₀⟩ := S.exists_addSubgroup_coset
  have hdvd : S.invSupportCard ∣ t := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [hHcard, Nat.card_zmod] at this
  refine ⟨hdvd, k₀, fun k ↦ ?_⟩
  have : NeZero S.invSupportCard := ⟨(Finset.card_pos.mpr S.invSupport_nonempty).ne'⟩
  let ι : ZMod S.invSupportCard →+ ZMod t :=
    { toFun := iota t S.invSupportCard
      map_zero' := iota_zero _ _
      map_add' := iota_add hdvd }
  have hK : Nat.card ι.range = S.invSupportCard := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun x ↦ x ∈ ι.range)
      (q := fun x ↦ x ∈ Set.range (iota t S.invSupportCard)) fun x ↦ by
        rw [AddMonoidHom.mem_range, Set.mem_range]
        rfl),
      Nat.card_range_of_injective (iota_injective hdvd), Nat.card_zmod]
  have hHK : H = ι.range :=
    (IsAddCyclic.addSubgroup_eq_iff_card_eq).mpr (by rw [hHcard, hK])
  rw [← S.mem_invSupport, hk₀, hHK, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [show iota t S.invSupportCard l = k - k₀ from hl]
    abel
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    show iota t S.invSupportCard l = k - k₀
    rw [hl]
    abel

/-- The coefficients `c̄_l = c_{ι(l) - k₀}` of `Γ̄ = ∑_l c̄_l S̄^l` (write-up:
`lem:reduction`(b), circulants.tex). -/
noncomputable def reducedCoeff (k₀ : ZMod t) : ZMod S.invSupportCard → ℤ :=
  fun l => S.c (iota t S.invSupportCard l - k₀)

/-- The coefficients `α_{k₀ + ι(l)}` of `Γ̄⁻¹` (write-up: `lem:reduction`(b),
circulants.tex). -/
noncomputable def reducedAlpha (k₀ : ZMod t) : ZMod S.invSupportCard → ℝ :=
  fun l => S.alpha (k₀ + iota t S.invSupportCard l)

variable {k₀ : ZMod t}

/-- **Support of `Γ`** (write-up: `lem:reduction`(a), circulants.tex): `c_a = 0`
whenever `a + k₀ ∉ H = ι(ℤ/sℤ)`. -/
theorem coeff_eq_zero_of_forall_ne_iota (hs : S.invSupportCard ∣ t)
    (hk₀ : S.IsSupportCoset k₀) (a : ZMod t)
    (ha : ∀ l : ZMod S.invSupportCard, a + k₀ ≠ iota t S.invSupportCard l) :
    S.c a = 0 := by
  classical
  set P : ZMod t → Prop := fun g ↦ ∃ l : ZMod S.invSupportCard, g = iota t S.invSupportCard l
    with hPdef
  -- vectors supported on the coset `a + k₀ + H`
  let W : Submodule ℝ (ZMod t → ℝ) :=
    { carrier := {x | ∀ g, ¬ P (g - (a + k₀)) → x g = 0}
      add_mem' := fun {x y} hx hy g hg ↦ by
        simp only [Pi.add_apply]
        rw [hx g hg, hy g hg, add_zero]
      zero_mem' := fun g _ ↦ rfl
      smul_mem' := fun r x hx g hg ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hx g hg, mul_zero] }
  -- `M = S^{-k₀} Γ⁻¹`, a real circulant
  let M : (ZMod t → ℝ) →ₗ[ℝ] (ZMod t → ℝ) := realCirculantLinearMap fun j ↦ S.alpha (j + k₀)
  have hMrel : ∀ x g, M x g = realCirculant S.alpha x (g - k₀) := by
    intro x g
    show ∑ j, S.alpha (j + k₀) * x (g + j) = ∑ k, S.alpha k * x (g - k₀ + k)
    exact Fintype.sum_equiv (Equiv.addRight k₀) _ _ fun j ↦ by
      simp only [Equiv.coe_addRight]
      rw [show g - k₀ + (j + k₀) = g + j by abel]
  have hMW : ∀ x ∈ W, M x ∈ W := by
    intro x hx g hg
    show ∑ j, S.alpha (j + k₀) * x (g + j) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hαj : S.alpha (j + k₀) = 0
    · rw [hαj, zero_mul]
    · obtain ⟨l, hl⟩ := (hk₀ (j + k₀)).mp hαj
      have hj : j = iota t S.invSupportCard l := by
        calc j = (j + k₀) - k₀ := by abel
          _ = (k₀ + iota t S.invSupportCard l) - k₀ := by rw [hl]
          _ = iota t S.invSupportCard l := by abel
      rw [hx (g + j) ?_, mul_zero]
      intro hP'
      apply hg
      rw [show g + j - (a + k₀) = (g - (a + k₀)) + iota t S.invSupportCard l by rw [hj]; abel]
        at hP'
      exact (exists_iota_add_iff hs _ l).mp hP'
  have hMinj : Function.Injective M := by
    intro x y hxy
    have h1 : realCirculant S.alpha x = realCirculant S.alpha y := by
      funext g
      have := congrFun hxy (g + k₀)
      rwa [hMrel, hMrel, add_sub_cancel_right] at this
    have := congrArg (circulant S.c) h1
    rwa [S.alpha_right_inv, S.alpha_right_inv] at this
  let MW : W →ₗ[ℝ] W := M.restrict hMW
  have hMWinj : Function.Injective MW := fun x y h ↦
    Subtype.ext (hMinj (congrArg Subtype.val h))
  have hMWsurj := LinearMap.injective_iff_surjective.mp hMWinj
  set y₀ : ZMod t → ℝ := fun g ↦ (Pi.single a (1 : ℝ) : ZMod t → ℝ) (g - k₀) with hy₀def
  have hy₀ : y₀ ∈ W := by
    intro g hg
    simp only [hy₀def, Pi.single_apply]
    refine ite_eq_right fun h ↦ hg ⟨0, ?_⟩
    rw [iota_zero, ← h]
    abel
  obtain ⟨⟨x, hxW⟩, hx⟩ := hMWsurj ⟨y₀, hy₀⟩
  have hx' : M x = y₀ := congrArg Subtype.val hx
  have hΓ : realCirculant S.alpha x = Pi.single a 1 := by
    funext g
    have := congrFun hx' (g + k₀)
    rw [hMrel, add_sub_cancel_right] at this
    rw [this]
    show (Pi.single a (1 : ℝ) : ZMod t → ℝ) (g + k₀ - k₀) = _
    rw [add_sub_cancel_right]
  have hxeq : x = circulant S.c (Pi.single a 1) := by rw [← hΓ, S.alpha_right_inv]
  have hzero := hxW 0 (by
    rintro ⟨l, hl⟩
    exact ha (-l) (by rw [iota_neg hs, ← hl]; abel))
  rw [hxeq, circulant_apply_eq_sum, Finset.sum_eq_single a] at hzero
  · rw [zero_add, Pi.single_eq_same, mul_one] at hzero
    exact_mod_cast hzero
  · intro b _ hb
    rw [zero_add, Pi.single_eq_of_ne hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **`Γ⁻¹ Γ = 1` in coefficients** (write-up: proof of `lem:reduction`(b),
circulants.tex): `∑_k α_k c_{d-k} = [d = 0]`. -/
theorem sum_alpha_mul_c_sub (d : ZMod t) :
    ∑ k, S.alpha k * (S.c (d - k) : ℝ) = if d = 0 then 1 else 0 := by
  classical
  have h := congrFun (S.alpha_left_inv (Pi.single d 1)) 0
  have hcol : ∀ k, circulant S.c (Pi.single d 1) k = (S.c (d - k) : ℝ) := by
    intro k
    rw [circulant_apply_eq_sum, Finset.sum_eq_single (d - k)]
    · rw [show k + (d - k) = d by abel, Pi.single_eq_same, mul_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne (fun h ↦ hb (by rw [← h]; abel)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [realCirculant, zero_add, hcol] at h
  rw [h, Pi.single_apply]
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd, Ne.symm hd]

section Reduced

variable [NeZero S.invSupportCard]

/-- **`Γ̄` has coefficient sum `2`** (write-up: `lem:reduction`(b), circulants.tex). -/
theorem sum_reducedCoeff (hs : S.invSupportCard ∣ t) (hk₀ : S.IsSupportCoset k₀) :
    ∑ l, S.reducedCoeff k₀ l = 2 := by
  unfold reducedCoeff
  rw [sum_comp_iota_sub hs k₀ S.c fun a ha ↦ S.coeff_eq_zero_of_forall_ne_iota hs hk₀ a ha,
    S.sum_eq_two]

/-- **`Γ̄` satisfies `eq:test`** (write-up: `lem:reduction`(b), last paragraph of its
proof, circulants.tex): `ht(x̄) + ht(-Γ̄ x̄) ≥ 1/2` for every `Γ̄`-generic `x̄ ∈ ℝ^{ℤ/sℤ}`
(obtained by applying `eq:test` for `Γ` to the vector `x` with
`x_{ϱ + ι(l)} = x̄_l`). -/
theorem reducedCoeff_test (hs : S.invSupportCard ∣ t) (hk₀ : S.IsSupportCoset k₀) :
    ∀ x : ZMod S.invSupportCard → ℝ, IsGeneric (S.reducedCoeff k₀) x →
      1 / 2 ≤ realHeight x + realHeight (-(circulant (S.reducedCoeff k₀) x)) := by
  intro xb hgen
  set x : ZMod t → ℝ := fun g ↦ xb (cosetCoord t S.invSupportCard g) with hxdef
  have hΓx : ∀ g, circulant S.c x g =
      circulant (S.reducedCoeff k₀) xb (cosetCoord t S.invSupportCard (g - k₀)) := by
    intro g
    rw [circulant_apply_eq_sum, circulant_apply_eq_sum,
      ← sum_comp_iota_sub hs k₀ (fun a ↦ (S.c a : ℝ) * x (g + a)) fun a ha ↦ by
        rw [S.coeff_eq_zero_of_forall_ne_iota hs hk₀ a ha, Int.cast_zero, zero_mul]]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hxdef, reducedCoeff]
    rw [show g + (iota t S.invSupportCard l - k₀) = (g - k₀) + iota t S.invSupportCard l by abel,
      cosetCoord_add_iota hs]
  have hgenx : IsGeneric S.c x := fun g ↦
    ⟨fun k hk ↦ (hgen _).1 k hk, fun k hk ↦ (hgen _).2 k ((hΓx g).symm.trans hk)⟩
  have htest := S.test x hgenx
  rw [half_le_realHeight_add_iff] at htest ⊢
  have h1 : ∑ g, Int.fract (x g) =
      ((t / S.invSupportCard : ℕ) : ℝ) * ∑ m, Int.fract (xb m) :=
    sum_comp_cosetCoord hs fun m ↦ Int.fract (xb m)
  have h2 : ∑ g, Int.fract (-(circulant S.c x g)) =
      ((t / S.invSupportCard : ℕ) : ℝ) *
        ∑ m, Int.fract (-(circulant (S.reducedCoeff k₀) xb m)) := by
    simp_rw [hΓx]
    rw [← sum_comp_cosetCoord hs fun m ↦ Int.fract (-(circulant (S.reducedCoeff k₀) xb m))]
    exact Fintype.sum_equiv (Equiv.subRight k₀) _ _ fun g ↦ rfl
  rw [h1, h2, ← mul_add] at htest
  have ht : (t : ℝ) = ((t / S.invSupportCard : ℕ) : ℝ) * S.invSupportCard := by
    exact_mod_cast (Nat.div_mul_cancel hs).symm
  have hd : (0 : ℝ) < ((t / S.invSupportCard : ℕ) : ℝ) := by
    have := Nat.div_pos (Nat.le_of_dvd (NeZero.pos t) hs) (NeZero.pos S.invSupportCard)
    exact_mod_cast this
  rw [ht] at htest
  have h3 : ((t / S.invSupportCard : ℕ) : ℝ) * ((S.invSupportCard : ℝ) / 2) ≤
      ((t / S.invSupportCard : ℕ) : ℝ) * (∑ m, Int.fract (xb m) +
        ∑ m, Int.fract (-(circulant (S.reducedCoeff k₀) xb m))) := by
    linarith
  exact le_of_mul_le_mul_left h3 hd

/-- **`Γ̄⁻¹ Γ̄ = 1`** (write-up: `lem:reduction`(b), circulants.tex). -/
theorem reducedAlpha_left_inv (hs : S.invSupportCard ∣ t) (hk₀ : S.IsSupportCoset k₀) :
    ∀ x : ZMod S.invSupportCard → ℝ,
      realCirculant (S.reducedAlpha k₀) (circulant (S.reducedCoeff k₀) x) = x := by
  classical
  intro x
  rw [circulant_eq_realCirculant]
  refine realCirculant_realCirculant_eq_self _ _ (fun n ↦ ?_) x
  have hconv : ∑ l, S.reducedAlpha k₀ l * (S.reducedCoeff k₀ (n - l) : ℝ) =
      ∑ k, S.alpha k * (S.c (iota t S.invSupportCard n - k) : ℝ) := by
    unfold reducedAlpha reducedCoeff
    rw [← sum_comp_add_iota hs k₀ (fun k ↦ S.alpha k * (S.c (iota t S.invSupportCard n - k) : ℝ))
      fun k hk ↦ by
        have : S.alpha k = 0 := by
          by_contra hα
          obtain ⟨l, hl⟩ := (hk₀ k).mp hα
          exact hk l hl
        rw [this, zero_mul]]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iota_sub hs, show iota t S.invSupportCard n - iota t S.invSupportCard l - k₀ =
      iota t S.invSupportCard n - (k₀ + iota t S.invSupportCard l) by abel]
  rw [hconv, S.sum_alpha_mul_c_sub]
  have hiff : iota t S.invSupportCard n = 0 ↔ n = 0 :=
    ⟨fun h ↦ iota_injective hs (h.trans (iota_zero _ _).symm), fun h ↦ h ▸ iota_zero _ _⟩
  by_cases hn : n = 0
  · rw [ite_eq_left (hiff.mpr hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h ↦ hn (hiff.mp h)), ite_eq_right hn]

/-- **`Γ̄ Γ̄⁻¹ = 1`** (write-up: `lem:reduction`(b), circulants.tex). -/
theorem reducedAlpha_right_inv (hs : S.invSupportCard ∣ t) (hk₀ : S.IsSupportCoset k₀) :
    ∀ x : ZMod S.invSupportCard → ℝ,
      circulant (S.reducedCoeff k₀) (realCirculant (S.reducedAlpha k₀) x) = x := by
  intro x
  rw [circulant_eq_realCirculant, realCirculant_comm, ← circulant_eq_realCirculant]
  exact S.reducedAlpha_left_inv hs hk₀ x

omit [NeZero S.invSupportCard] in
/-- **No coefficient of `Γ̄⁻¹` vanishes** (write-up: `lem:reduction`(b),
circulants.tex). -/
theorem reducedAlpha_ne_zero (hk₀ : S.IsSupportCoset k₀) (l : ZMod S.invSupportCard) :
    S.reducedAlpha k₀ l ≠ 0 :=
  (hk₀ _).mpr ⟨l, rfl⟩

/-- **The reduced setting** (write-up: `lem:reduction`(b) and the remark after the
lemma, circulants.tex).  `Γ̄` with inverse `∑_l α_{k₀+ι(l)} S̄^l` satisfies all standing
assumptions (an `InvertibleCirculantSetting` of size `s`), and its inverse has full
support. -/
theorem exists_reducedSetting (hs : S.invSupportCard ∣ t) (hk₀ : S.IsSupportCoset k₀) :
    ∃ S' : InvertibleCirculantSetting S.invSupportCard,
      S'.c = S.reducedCoeff k₀ ∧ S'.alpha = S.reducedAlpha k₀ ∧ ∀ l, S'.alpha l ≠ 0 :=
  ⟨{ c := S.reducedCoeff k₀
     sum_eq_two := S.sum_reducedCoeff hs hk₀
     test := S.reducedCoeff_test hs hk₀
     alpha := S.reducedAlpha k₀
     alpha_left_inv := S.reducedAlpha_left_inv hs hk₀
     alpha_right_inv := S.reducedAlpha_right_inv hs hk₀ },
    rfl, rfl, S.reducedAlpha_ne_zero hk₀⟩

/-- **Lifting `S̄^a + S̄^b`** (write-up: `lem:reduction`(c), circulants.tex): if
`Γ̄ = S̄^a + S̄^b`, then `Γ = S^{ι(a) - k₀} + S^{ι(b) - k₀}`. -/
theorem circulant_eq_shift_add_shift_of_reduced (hs : S.invSupportCard ∣ t)
    (hk₀ : S.IsSupportCoset k₀) (a b : ZMod S.invSupportCard)
    (h : ∀ x : ZMod S.invSupportCard → ℝ,
      circulant (S.reducedCoeff k₀) x = shift a x + shift b x) :
    ∀ x : ZMod t → ℝ, circulant S.c x =
      shift (iota t S.invSupportCard a - k₀) x + shift (iota t S.invSupportCard b - k₀) x := by
  classical
  intro x
  funext g
  have hcbar : ∀ l, (S.reducedCoeff k₀ l : ℝ) =
      (if l = a then 1 else 0) + (if l = b then 1 else 0) := by
    intro l
    have := congrFun (h (Pi.single l 1)) 0
    rw [circulant_apply_eq_sum, Finset.sum_eq_single l (fun b' _ hb' ↦ by
      rw [zero_add, Pi.single_eq_of_ne hb', mul_zero]) (by simp)] at this
    simp only [zero_add, Pi.single_eq_same, mul_one, Pi.add_apply, shift] at this
    rw [this]
    simp only [Pi.single_apply, @eq_comm _ a l, @eq_comm _ b l]
  rw [circulant_apply_eq_sum, ← sum_comp_iota_sub hs k₀ (fun a' ↦ (S.c a' : ℝ) * x (g + a'))
    fun a' ha' ↦ by rw [S.coeff_eq_zero_of_forall_ne_iota hs hk₀ a' ha', Int.cast_zero, zero_mul]]
  simp only [Pi.add_apply, shift]
  rw [Finset.sum_congr rfl fun l _ ↦ by
    rw [show (S.c (iota t S.invSupportCard l - k₀) : ℝ) = S.reducedCoeff k₀ l from rfl, hcbar l]]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

end Reduced

end InvertibleCirculantSetting

end DembowskiOstrom
