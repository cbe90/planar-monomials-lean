module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import DembowskiOstrom.Basic.Configurations

@[expose] public section

/-!
# Circulants: real circulants, the commutant, and the standing setting

Write-up: `circulants.tex`, Section "Circulants and the centred sawtooth function"
(`lem:commutant`, `eq:rowsum`, `eq:test`), together with the standing assumptions of
Sections "Invertibility" to "The case of full support" (`eq:gammaone`) and the
inverse `Γ⁻¹ = ∑ α_k S^k` of Section "The coefficients of the inverse"
(`eq:column`, `eq:inversesum`).

* `realCirculant γ` is the circulant `∑_a γ_a S^a` with *real* coefficients acting on
  `ℝ^G` (`circulant` of `Basic/Configurations` only allows integer coefficients).
* `CirculantSetting t` bundles an integral circulant `Γ` of size `t` with `∑ c_a = 2`
  satisfying `eq:test` (the standing assumptions from Section "Invertibility" on).
* `InvertibleCirculantSetting t` additionally bundles the coefficients `α` of `Γ⁻¹`
  (the standing assumption "Γ is invertible" from Section "The coefficients of the
  inverse" on).  By `circulant_exists_inverse` such an `α` exists as soon as `Γ` is
  injective, and it is unique.
* `S.invSupport` is `V = supp Γ⁻¹`, `S.invSupportCard` is `s = |V|`, and
  `S.column j` is the column `Γ⁻¹ e_j = (α_{j-g})_g`.

Throughout, `S^a` is `shift a` (`(S^a x)_g = x_{g+a}`), `e_j` is `Pi.single j 1`, `𝟏` is
`fun _ => 1`, and `ℝ^{ℤ/tℤ}` is `ZMod t → ℝ` with `[NeZero t]`.
-/

namespace DembowskiOstrom

open Filter Topology

section RealCirculant

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The circulant `∑_a γ_a S^a` with real coefficients `γ : G → ℝ`, acting on `ℝ^G` by
`(Γ x)_g = ∑_a γ_a x_{g+a}` (write-up: Section "Circulants and the centred sawtooth
function", circulants.tex).  Used for `Γ⁻¹`, whose coefficients are not integers. -/
noncomputable def realCirculant (γ : G → ℝ) (x : G → ℝ) : G → ℝ :=
  fun g => ∑ a, γ a * x (g + a)

/-- An integral circulant acting on `ℝ^G` is the real circulant with the same
coefficients. -/
theorem circulant_eq_realCirculant (c : G → ℤ) (x : G → ℝ) :
    circulant c x = realCirculant (fun a => (c a : ℝ)) x := by
  funext g
  simp only [circulant, realCirculant, zsmul_eq_mul]

/-- `(Γ x)_g = ∑_a c_a x_{g+a}` with real multiplication. -/
theorem circulant_apply_eq_sum (c : G → ℤ) (x : G → ℝ) (g : G) :
    circulant c x g = ∑ a, (c a : ℝ) * x (g + a) := by
  simp only [circulant, zsmul_eq_mul]

/-- **Coefficients are determined by the circulant** (write-up: Section "Circulants and
the centred sawtooth function", circulants.tex: "the maps `S^a` are linearly
independent; hence the coefficients `c_a` are determined by `Γ`"). -/
theorem eq_of_realCirculant_eq {γ γ' : G → ℝ}
    (h : ∀ x : G → ℝ, realCirculant γ x = realCirculant γ' x) : γ = γ' := by
  classical
  funext k
  have := congrFun (h (Pi.single k 1)) 0
  simpa [realCirculant, Pi.single_apply] using this

/-- **Circulants commute** (write-up: Section "Circulants and the centred sawtooth
function", circulants.tex: "the circulants of size `t` form a commutative algebra"). -/
theorem realCirculant_comm (γ γ' : G → ℝ) (x : G → ℝ) :
    realCirculant γ (realCirculant γ' x) = realCirculant γ' (realCirculant γ x) := by
  funext g
  simp only [realCirculant, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [add_right_comm g a b]
  ring

/-- **Row sums** (write-up: `eq:rowsum`, circulants.tex): `Γ 𝟏 = (∑_a γ_a) 𝟏`. -/
theorem realCirculant_const (γ : G → ℝ) (r : ℝ) :
    realCirculant γ (fun _ => r) = fun _ => (∑ a, γ a) * r := by
  funext g
  simp [realCirculant, Finset.sum_mul]

/-- **Row sums for integral circulants** (write-up: `eq:rowsum`, circulants.tex):
`Γ 𝟏 = (∑_a c_a) 𝟏`. -/
theorem circulant_const (c : G → ℤ) (r : ℝ) :
    circulant c (fun _ => r) = fun _ => ((∑ a, c a : ℤ) : ℝ) * r := by
  rw [circulant_eq_realCirculant, realCirculant_const]
  push_cast
  rfl

/-- Integral circulants commute with scalar multiplication. -/
theorem circulant_const_mul (c : G → ℤ) (r : ℝ) (x : G → ℝ) :
    circulant c (fun g => r * x g) = fun g => r * circulant c x g := by
  funext g
  rw [circulant_apply_eq_sum, circulant_apply_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- `realCirculant γ` is linear. -/
noncomputable def realCirculantLinearMap (γ : G → ℝ) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun := realCirculant γ
  map_add' x y := by
    funext g
    simp only [realCirculant, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext g
    simp only [realCirculant, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Real circulants commute with shifts. -/
theorem realCirculant_shift (γ : G → ℝ) (a : G) (x : G → ℝ) :
    realCirculant γ (shift a x) = shift a (realCirculant γ x) := by
  funext g
  simp only [realCirculant, shift]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [add_right_comm]

end RealCirculant

variable {t : ℕ} [NeZero t]

/-- **Commutant of the shift** (write-up: `lem:commutant`, first sentence,
circulants.tex).  A linear map of `ℝ^{ℤ/tℤ}` that commutes with `S = S^1` is a
circulant. -/
theorem exists_realCirculant_of_comm_shift (M : (ZMod t → ℝ) →ₗ[ℝ] (ZMod t → ℝ))
    (hM : ∀ x, M (shift 1 x) = shift 1 (M x)) :
    ∃ m : ZMod t → ℝ, ∀ x, M x = realCirculant m x := by
  classical
  have hMn : ∀ n : ℕ, ∀ x, M (shift (n : ZMod t) x) = shift (n : ZMod t) (M x) := by
    intro n
    induction n with
    | zero =>
        intro x
        have h0 : ∀ y : ZMod t → ℝ, shift ((0 : ℕ) : ZMod t) y = y := fun y ↦ by
          funext g
          simp [shift]
        rw [h0, h0]
    | succ n ih =>
        intro x
        have hs : ∀ y : ZMod t → ℝ, shift ((n + 1 : ℕ) : ZMod t) y =
            shift 1 (shift (n : ZMod t) y) := fun y ↦ by
          funext g
          simp only [shift]
          congr 1
          push_cast
          ring
        rw [hs, hM, ih, hs]
  have hMa : ∀ a : ZMod t, ∀ x, M (shift a x) = shift a (M x) := by
    intro a x
    rw [← ZMod.natCast_zmod_val a]
    exact hMn _ x
  have hsingle : ∀ h g : ZMod t, shift g (Pi.single h 1 : ZMod t → ℝ) = Pi.single (h - g) 1 := by
    intro h g
    funext k
    simp only [shift, Pi.single_apply, eq_sub_iff_add_eq]
  have hcol : ∀ h g : ZMod t, M (Pi.single h 1) g = M (Pi.single (h - g) 1) 0 := by
    intro h g
    rw [← hsingle, hMa]
    simp [shift]
  refine ⟨fun a ↦ M (Pi.single a 1) 0, fun x ↦ ?_⟩
  have hx : x = ∑ h, x h • (Pi.single h 1 : ZMod t → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  funext g
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold realCirculant
  calc ∑ h, x h * M (Pi.single h 1) g
      = ∑ a, x (g + a) * M (Pi.single (g + a) 1) g :=
        (Fintype.sum_equiv (Equiv.addLeft g) _ _ fun a ↦ rfl).symm
    _ = ∑ a, M (Pi.single a 1) 0 * x (g + a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hcol, add_sub_cancel_left, mul_comm]

/-- **The inverse of an invertible circulant is a circulant** (write-up:
`lem:commutant`, second sentence, circulants.tex).  Invertibility is expressed as
injectivity (equivalent in finite dimension); the inverse is two-sided. -/
theorem realCirculant_exists_inverse (γ : ZMod t → ℝ)
    (hγ : Function.Injective (realCirculant γ)) :
    ∃ α : ZMod t → ℝ, (∀ x, realCirculant α (realCirculant γ x) = x) ∧
      ∀ x, realCirculant γ (realCirculant α x) = x := by
  let e := LinearEquiv.ofInjectiveEndo (realCirculantLinearMap γ) hγ
  have he : ∀ x, e x = realCirculant γ x := fun x ↦ rfl
  have hMinv : ∀ x, e.symm.toLinearMap (shift 1 x) = shift 1 (e.symm.toLinearMap x) := by
    intro x
    apply hγ
    simp only [LinearEquiv.coe_coe]
    rw [← he, e.apply_symm_apply, realCirculant_shift, ← he, e.apply_symm_apply]
  obtain ⟨α, hα⟩ := exists_realCirculant_of_comm_shift e.symm.toLinearMap hMinv
  refine ⟨α, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hα, LinearEquiv.coe_coe, ← he, e.symm_apply_apply]
  · rw [← hα, LinearEquiv.coe_coe, ← he, e.apply_symm_apply]

/-- **The inverse of an invertible integral circulant** (write-up: `lem:commutant`,
second sentence, specialised to integral `Γ`; used at the beginning of Section "The
coefficients of the inverse", circulants.tex): if `Γ = ∑ c_a S^a` is injective on
`ℝ^{ℤ/tℤ}`, there are real `α_k` with `Γ⁻¹ = ∑ α_k S^k`. -/
theorem circulant_exists_inverse (c : ZMod t → ℤ)
    (hc : Function.Injective (circulant c : (ZMod t → ℝ) → (ZMod t → ℝ))) :
    ∃ α : ZMod t → ℝ, (∀ x, realCirculant α (circulant c x) = x) ∧
      ∀ x, circulant c (realCirculant α x) = x := by
  have hc' : Function.Injective (realCirculant (fun a => (c a : ℝ))) := by
    intro x y hxy
    apply hc
    rw [circulant_eq_realCirculant, circulant_eq_realCirculant]
    exact hxy
  obtain ⟨α, h1, h2⟩ := realCirculant_exists_inverse _ hc'
  exact ⟨α, fun x ↦ by rw [circulant_eq_realCirculant]; exact h1 x,
    fun x ↦ by rw [circulant_eq_realCirculant]; exact h2 x⟩

/-- **`eq:circ` is `eq:test`** (write-up: `eq:test`, circulants.tex).  For a vector `x`,
`ht(x) + ht(-Γx) ≥ 1/2` is the inequality `∑_g {x_g} + ∑_g {-(Γx)_g} ≥ t/2` of
`thm:circulant`. -/
theorem half_le_realHeight_add_iff (c : ZMod t → ℤ) (x : ZMod t → ℝ) :
    1 / 2 ≤ realHeight x + realHeight (-(circulant c x)) ↔
      (t : ℝ) / 2 ≤ ∑ g, Int.fract (x g) + ∑ g, Int.fract (-(circulant c x g)) := by
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  unfold realHeight
  rw [ZMod.card, ← add_div, le_div_iff₀ ht]
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Standing assumptions of Sections "Invertibility"–"The case of full support"**
(write-up: beginning of Section "Invertibility", circulants.tex).  An integral
circulant `Γ = ∑_a c_a S^a` of size `t` with `∑_a c_a = 2` satisfying `eq:test`:
`ht(x) + ht(-Γx) ≥ 1/2` for every `Γ`-generic `x`. -/
structure CirculantSetting (t : ℕ) [NeZero t] where
  /-- The coefficients `c_a` of `Γ = ∑_a c_a S^a`. -/
  c : ZMod t → ℤ
  /-- `∑_a c_a = 2`. -/
  sum_eq_two : ∑ a, c a = 2
  /-- The inequality `eq:test`. -/
  test : ∀ x : ZMod t → ℝ, IsGeneric c x →
    1 / 2 ≤ realHeight x + realHeight (-(circulant c x))

/-- **Standing assumptions from Section "The coefficients of the inverse" on**
(write-up: beginning of Section "The coefficients of the inverse", circulants.tex).
A `CirculantSetting` in which `Γ` is invertible, together with the coefficients
`α_k` of `Γ⁻¹ = ∑_k α_k S^k` (which exist by `lem:commutant`, see
`circulant_exists_inverse`, and are unique). -/
structure InvertibleCirculantSetting (t : ℕ) [NeZero t] extends CirculantSetting t where
  /-- The coefficients `α_k` of `Γ⁻¹ = ∑_k α_k S^k`. -/
  alpha : ZMod t → ℝ
  /-- `Γ⁻¹ Γ = 1`. -/
  alpha_left_inv : ∀ x : ZMod t → ℝ, realCirculant alpha (circulant c x) = x
  /-- `Γ Γ⁻¹ = 1`. -/
  alpha_right_inv : ∀ x : ZMod t → ℝ, circulant c (realCirculant alpha x) = x

/-- `c + ε e → c` as `ε → 0⁺`. -/
theorem tendsto_add_mul_nhdsWithin (c e : ℝ) :
    Tendsto (fun ε : ℝ ↦ c + ε * e) (𝓝[>] 0) (𝓝 c) := by
  have : Tendsto (fun ε : ℝ ↦ c + ε * e) (𝓝 0) (𝓝 (c + 0 * e)) :=
    tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
  rw [zero_mul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Fractional parts along `ε → 0⁺`** (write-up: the limits of `{x_g}` in the proofs
of `lem:singular`, `lem:inversemultiset`, `lem:signineq`, circulants.tex).  If
`{a} > 0` or `d > 0`, then `{a + ε d} = {a} + ε d > 0` for all small `ε > 0`. -/
theorem eventually_fract_add_mul {a d : ℝ} (h : 0 < Int.fract a ∨ 0 < d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Int.fract (a + ε * d) = Int.fract a + ε * d ∧ 0 < Int.fract a + ε * d := by
  have hlim := tendsto_add_mul_nhdsWithin (Int.fract a) d
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Int.fract a + ε * d < 1 :=
    hlim.eventually (gt_mem_nhds (Int.fract_lt_one a))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Int.fract a + ε * d := by
    rcases h with h | h
    · exact hlim.eventually (lt_mem_nhds h)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have := Int.fract_nonneg a
      have : 0 < ε * d := mul_pos hε h
      linarith
  filter_upwards [hlt, hpos] with ε h1 h2
  refine ⟨Int.fract_eq_iff.mpr ⟨h2.le, h1, ⌊a⌋, ?_⟩, h2⟩
  rw [show a + ε * d - (Int.fract a + ε * d) = a - Int.fract a by ring, Int.self_sub_fract]

/-- **Fractional parts along `ε → 0⁺`, integral case with `d < 0`** (write-up: proof of
`lem:signineq`, circulants.tex): if `a ∈ ℤ` and `d < 0`, then
`{a + ε d} = 1 + ε d > 0` for all small `ε > 0`. -/
theorem eventually_fract_add_mul_of_neg {a d : ℝ} (ha : Int.fract a = 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Int.fract (a + ε * d) = 1 + ε * d ∧ 0 < 1 + ε * d := by
  have hlim := tendsto_add_mul_nhdsWithin 1 d
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε * d := hlim.eventually (lt_mem_nhds one_pos)
  filter_upwards [hpos, self_mem_nhdsWithin] with ε h1 hε
  have hneg : ε * d < 0 := mul_neg_of_pos_of_neg hε hd
  have hfl := Int.self_sub_fract a
  rw [ha, sub_zero] at hfl
  refine ⟨Int.fract_eq_iff.mpr ⟨h1.le, by linarith, ⌊a⌋ - 1, ?_⟩, h1⟩
  push_cast
  linarith

namespace CirculantSetting

variable (S : CirculantSetting t)

/-- **`Γ 𝟏 = 2·𝟏`** (write-up: `eq:gammaone`, circulants.tex). -/
theorem circulant_one : circulant S.c (fun _ => (1 : ℝ)) = fun _ => 2 := by
  rw [circulant_const, S.sum_eq_two]
  funext g
  norm_num

/-- **`eq:test` in the limit** (write-up: the limiting argument "applying `eq:test` to
`x` and letting `ε` tend to `0`", used in the proofs of `lem:singular`,
`lem:inversemultiset` and `lem:signineq`, circulants.tex).  If the vectors `x i` are
eventually `Γ`-generic along a nontrivial filter `l` (in practice `𝓝[>] 0` in `ε`),
and the fractional parts `{x_g}` and `{-(Γx)_g}` converge to `L g` and `M g`, then
`∑_g L g + ∑_g M g ≥ t/2`. -/
theorem le_sum_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (x : ι → ZMod t → ℝ)
    (hx : ∀ᶠ i in l, IsGeneric S.c (x i)) (L M : ZMod t → ℝ)
    (hL : ∀ g, Tendsto (fun i => Int.fract (x i g)) l (𝓝 (L g)))
    (hM : ∀ g, Tendsto (fun i => Int.fract (-(circulant S.c (x i) g))) l (𝓝 (M g))) :
    (t : ℝ) / 2 ≤ ∑ g, L g + ∑ g, M g := by
  have hlim : Tendsto (fun i ↦ ∑ g, Int.fract (x i g) + ∑ g, Int.fract (-(circulant S.c (x i) g)))
      l (𝓝 (∑ g, L g + ∑ g, M g)) :=
    (tendsto_finsetSum _ fun g _ ↦ hL g).add (tendsto_finsetSum _ fun g _ ↦ hM g)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hx] with i hi
  exact (half_le_realHeight_add_iff S.c (x i)).mp (S.test (x i) hi)

/-- `∑_a c_a = 2` in `ℝ`. -/
theorem sum_cast_c : ∑ a, (S.c a : ℝ) = 2 := by
  rw [← Int.cast_sum, S.sum_eq_two]
  norm_num

/-- **Testing `eq:test` at `x = 𝟏/2 + w - ε d`, `ε → 0⁺`** (write-up: the common
limiting argument of the proofs of `lem:singular`, `lem:inversemultiset` and
`lem:signineq`, circulants.tex).  Let `w, d ∈ ℝ^{ℤ/tℤ}`.  Suppose that for every `g`
either `1/2 + w_g ∉ ℤ` and `L_g = {1/2 + w_g}`, or `1/2 + w_g ∈ ℤ`, `d_g ≠ 0` and
`L_g = 1` resp. `0` according as `d_g > 0` or `d_g < 0`; and that for every `g`
either `(Γ w)_g ∉ ℤ` or `(Γ d)_g > 0`.  Then
`t/2 ≤ ∑_g L_g + ∑_g {-(Γ w)_g}`. -/
theorem le_sum_of_half_add_sub_mul (w d L : ZMod t → ℝ)
    (hL : ∀ g, (0 < Int.fract (1 / 2 + w g) ∧ L g = Int.fract (1 / 2 + w g)) ∨
      (Int.fract (1 / 2 + w g) = 0 ∧ 0 < d g ∧ L g = 1) ∨
      (Int.fract (1 / 2 + w g) = 0 ∧ d g < 0 ∧ L g = 0))
    (hd : ∀ g, 0 < Int.fract (-(circulant S.c w g)) ∨ 0 < circulant S.c d g) :
    (t : ℝ) / 2 ≤ ∑ g, L g + ∑ g, Int.fract (-(circulant S.c w g)) := by
  set x : ℝ → ZMod t → ℝ := fun ε g ↦ (1 / 2 + w g) + ε * (-d g) with hxdef
  have hΓ : ∀ ε g, -(circulant S.c (x ε) g) =
      (-(circulant S.c w g) - 1) + ε * circulant S.c d g := by
    intro ε g
    rw [circulant_apply_eq_sum, circulant_apply_eq_sum, circulant_apply_eq_sum]
    have e : ∑ a, (S.c a : ℝ) * x ε (g + a) =
        (∑ a, (S.c a : ℝ)) * (1 / 2) + ∑ a, (S.c a : ℝ) * w (g + a) -
          ε * ∑ a, (S.c a : ℝ) * d (g + a) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [hxdef]; ring
    rw [e, S.sum_cast_c]
    ring
  -- the coordinates of `x`
  have hxg : ∀ g, ∃ f : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), Int.fract (x ε g) = f ε ∧ 0 < f ε) ∧
      Tendsto f (𝓝[>] 0) (𝓝 (L g)) := by
    intro g
    rcases hL g with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun ε ↦ Int.fract (1 / 2 + w g) + ε * (-d g),
        eventually_fract_add_mul (Or.inl h1), ?_⟩
      rw [h2]
      exact tendsto_add_mul_nhdsWithin _ _
    · refine ⟨fun ε ↦ 1 + ε * (-d g), eventually_fract_add_mul_of_neg h1 (by linarith), ?_⟩
      rw [h3]
      exact tendsto_add_mul_nhdsWithin _ _
    · refine ⟨fun ε ↦ Int.fract (1 / 2 + w g) + ε * (-d g),
        eventually_fract_add_mul (Or.inr (by linarith)), ?_⟩
      rw [h3]
      convert tendsto_add_mul_nhdsWithin (Int.fract (1 / 2 + w g)) (-d g) using 2
      exact h1.symm
  -- the coordinates of `-Γ x`
  have hΓg : ∀ g, ∃ f : ℝ → ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), Int.fract (-(circulant S.c (x ε) g)) = f ε ∧ 0 < f ε) ∧
      Tendsto f (𝓝[>] 0) (𝓝 (Int.fract (-(circulant S.c w g)))) := by
    intro g
    have hfr : Int.fract (-(circulant S.c w g) - 1) = Int.fract (-(circulant S.c w g)) :=
      Int.fract_sub_one _
    refine ⟨fun ε ↦ Int.fract (-(circulant S.c w g) - 1) + ε * circulant S.c d g, ?_, ?_⟩
    · have := eventually_fract_add_mul (a := -(circulant S.c w g) - 1)
        (d := circulant S.c d g) (by rw [hfr]; exact hd g)
      filter_upwards [this] with ε hε
      rw [hΓ]
      exact hε
    · rw [← hfr]
      exact tendsto_add_mul_nhdsWithin _ _
  choose fx hfx₁ hfx₂ using hxg
  choose fΓ hfΓ₁ hfΓ₂ using hΓg
  refine S.le_sum_of_tendsto x ?_ L (fun g ↦ Int.fract (-(circulant S.c w g)))
    (fun g ↦ (hfx₂ g).congr' ((hfx₁ g).mono fun ε hε ↦ hε.1.symm))
    (fun g ↦ (hfΓ₂ g).congr' ((hfΓ₁ g).mono fun ε hε ↦ hε.1.symm))
  have hall₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g, Int.fract (x ε g) = fx g ε ∧ 0 < fx g ε :=
    Filter.eventually_all.mpr hfx₁
  have hall₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ g, Int.fract (-(circulant S.c (x ε) g)) = fΓ g ε ∧ 0 < fΓ g ε :=
    Filter.eventually_all.mpr hfΓ₁
  filter_upwards [hall₁, hall₂] with ε h1 h2
  intro g
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have := h1 g
    rw [hk, Int.fract_intCast] at this
    linarith [this.1, this.2]
  · have := h2 g
    rw [hk, ← Int.cast_neg, Int.fract_intCast] at this
    linarith [this.1, this.2]

end CirculantSetting

namespace InvertibleCirculantSetting

variable (S : InvertibleCirculantSetting t)

/-- The support `V = supp Γ⁻¹ = {k : α_k ≠ 0}` (write-up: Section "The coefficients of
the inverse", circulants.tex). -/
noncomputable def invSupport : Finset (ZMod t) :=
  Finset.univ.filter fun k => S.alpha k ≠ 0

/-- `s = |V|`, the number of nonzero coefficients of `Γ⁻¹` (write-up: Section "The
coefficients of the inverse", circulants.tex). -/
noncomputable def invSupportCard : ℕ :=
  S.invSupport.card

/-- The column `Γ⁻¹ e_j = (α_{j-g})_{g}` (write-up: `eq:column`, circulants.tex). -/
noncomputable def column (j : ZMod t) : ZMod t → ℝ :=
  fun g => S.alpha (j - g)

/-- Membership in `V = supp Γ⁻¹`. -/
theorem mem_invSupport {k : ZMod t} : k ∈ S.invSupport ↔ S.alpha k ≠ 0 := by
  simp [invSupport]

/-- **Columns of `Γ⁻¹`** (write-up: `eq:column`, circulants.tex):
`(Γ⁻¹ e_j)_g = α_{j-g}`. -/
theorem realCirculant_alpha_single (j : ZMod t) :
    realCirculant S.alpha (Pi.single j 1) = S.column j := by
  classical
  funext g
  simp only [realCirculant, column, Pi.single_apply]
  rw [Finset.sum_eq_single (j - g)]
  · simp
  · intro a _ ha
    rw [ite_eq_right fun h ↦ ha (by rw [← h]; abel), mul_zero]
  · simp

/-- **Coefficient sum of `Γ⁻¹`** (write-up: `eq:inversesum`, circulants.tex):
`∑_k α_k = 1/2`. -/
theorem sum_alpha : ∑ k, S.alpha k = 1 / 2 := by
  have h := S.alpha_right_inv (fun _ => 1)
  rw [realCirculant_const, circulant_const, S.sum_eq_two] at h
  have h0 := congrFun h 0
  simp only [Int.cast_ofNat, mul_one] at h0
  linarith

/-- **`Γ⁻¹ 𝟏 = (1/2) 𝟏`** (write-up: `eq:inversesum`, circulants.tex). -/
theorem realCirculant_alpha_one :
    realCirculant S.alpha (fun _ => 1) = fun _ => 1 / 2 := by
  rw [realCirculant_const, S.sum_alpha, mul_one]

end InvertibleCirculantSetting

end DembowskiOstrom
