module

public import Mathlib.Data.Set.Card
public import DembowskiOstrom.Configurations.Graph
public import DembowskiOstrom.Strip.Copy

@[expose] public section

/-!
# Transfer: elements of `𝐔` are close to the graph of `d`

Write-up: `strip.tex`, Section "Transfer" (`sec:striptransfer`): `prop:striptransfer`
(with its two proof steps).  The group `𝐔̄_T` and `cor:stripdefect` are in
`Strip/Defect.lean`.

* `S.goodSites W J` is the set `I_J = {i : W ≤ r(i) ≤ h - 1 - W - e(J-1)}`.

Proofs use `lem:cyclic`, `lem:pullback`, `prop:graph`(b)(d) (digits.tex; files
`Configurations/Cyclic`, `Groups`, `Graph`).
-/

namespace DembowskiOstrom

open CyclicPoly

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The set `I_J = {i ∈ ℤ/nℤ : W ≤ r(i) ≤ h - 1 - W - e(J-1)}` (write-up:
`prop:striptransfer`). -/
def goodSites (W J : ℕ) : Set (ZMod n) :=
  {i | (W : ℤ) ≤ S.r i ∧ S.r i ≤ (S.h : ℤ) - 1 - W - (S.e : ℤ) * ((J : ℤ) - 1)}

/-- **Copying and lifts** (write-up: proof of `prop:striptransfer`, the estimate for the pair
`(A^* x₀, B^* x₀)`).  If `x(z₀) = x̃₀` is the copy of `x₀ ∈ 𝐇` along the chart translated by
`g`, the exponents `b` of `C ∈ ℛ_n` satisfy `|[e b]_h| ≤ W` and `i ∈ I_J`, then
`‖x(C(p) z₀)_i - (C^* x₀)_{κ(i)+g}‖ ≤ ‖C‖₁ p^{-J}`. -/
theorem norm_toConfig_evalAtP_mul_sub_le {p : ℕ} (hp : p.Prime) {C : CyclicPoly n} {W : ℕ}
    (hW : ∀ b ∈ supp C, |centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))| ≤ W)
    {J : ℕ} (hJ : 1 ≤ J) {x₀ : Strip S.m → UnitAddCircle} (hx₀ : x₀ ∈ S.configs p)
    (g : Strip S.m) {z₀ : ZMod (p ^ n - 1)} (hz₀ : toConfig p n z₀ = S.copy p x₀ g)
    {i : ZMod n} (hi : i ∈ S.goodSites W J) :
    ‖toConfig p n (evalAtP p n C * z₀) i - ShiftPoly.act (S.liftPoly C) x₀ (S.chart i + g)‖
      ≤ (l1Norm C : ℝ) / (p : ℝ) ^ J := by
  have hp2 := hp.two_le
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hev : evalAtP p n C = ∑ a : ZMod n,
      (C.coeff a : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ a.val := by
    rw [evalAtP, Finsupp.sum_fintype _ _ (by simp)]
  have h1 : toConfig p n (evalAtP p n C * z₀) i =
      ∑ a ∈ supp C, C.coeff a • S.copy p x₀ g (i + a) := by
    rw [hev, toConfig_sum_mul hp2, hz₀]
    show ∑ a, C.coeff a • S.copy p x₀ g (i + a) = _
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    rw [supp, Finsupp.mem_support_iff, not_not] at ha
    rw [ha, zero_smul]
  have h2 : ShiftPoly.act (S.liftPoly C) x₀ (S.chart i + g) =
      ∑ a ∈ supp C, C.coeff a • x₀ (S.chart i + g + S.centredLift a) := by
    rw [ShiftPoly.act, liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index_inj S.centredLift_injective, Finsupp.sum, Finset.sum_apply]
    rfl
  rw [h1, h2, ← Finset.sum_sub_distrib]
  obtain ⟨hlo, hhi⟩ := hi
  calc ‖∑ a ∈ supp C, (C.coeff a • S.copy p x₀ g (i + a) -
          C.coeff a • x₀ (S.chart i + g + S.centredLift a))‖
      ≤ ∑ a ∈ supp C, ‖C.coeff a • S.copy p x₀ g (i + a) -
          C.coeff a • x₀ (S.chart i + g + S.centredLift a)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ supp C, ((C.coeff a).natAbs : ℝ) * ((p : ℝ) ^ J)⁻¹ := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← smul_sub]
      refine (norm_zsmul_le _ _).trans ?_
      rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hWa := abs_le.1 (hW a ha)
      exact S.norm_copy_sub_le hp hx₀ g hJ i a (by linarith [hWa.1]) (by linarith [hWa.2])
    _ = (l1Norm C : ℝ) / (p : ℝ) ^ J := by
      rw [← Finset.sum_mul, div_eq_mul_inv, l1Norm, Finsupp.sum, Nat.cast_sum]
      rfl

/-- **Transfer of the pairs `(A^* x₀, B^* x₀)`** (write-up: step "The pair `(A^*x₀, B^*x₀)`"
in the proof of `prop:striptransfer`).  Uses `lem:copy`, `lem:cyclic`(a)(b) and `eq:AS`. -/
theorem transfer_relPair {p : ℕ} (hp : p.Prime) {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n}
    (hrel : IsRelation p n d A B) {W : ℕ}
    (hW : ∀ b ∈ supp A ∪ supp B, |centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))| ≤ W)
    {J : ℕ} (hJ : 1 ≤ J) {x₀ : Strip S.m → UnitAddCircle} (hx₀ : x₀ ∈ S.configs p)
    (g : Strip S.m) :
    ∃ z : ZMod (p ^ n - 1), ∀ i ∈ S.goodSites W J,
      ‖toConfig p n z i - ShiftPoly.act (S.liftPoly A) x₀ (S.chart i + g)‖
          ≤ (l1Norm A : ℝ) / (p : ℝ) ^ J ∧
        ‖toConfig p n (d * z) i - ShiftPoly.act (S.liftPoly B) x₀ (S.chart i + g)‖
          ≤ (l1Norm B : ℝ) / (p : ℝ) ^ J := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  obtain ⟨z₀, hz₀⟩ := toConfig_surjective hp.two_le (S.copy_mem_configurations hp x₀ g)
  refine ⟨evalAtP p n A * z₀, fun i hi => ⟨?_, ?_⟩⟩
  · exact S.norm_toConfig_evalAtP_mul_sub_le hp
      (fun b hb => hW b (Finset.mem_union_left _ hb)) hJ hx₀ g hz₀ hi
  · have hdz : d * (evalAtP p n A * z₀) = evalAtP p n B * z₀ := by
      rw [← mul_assoc, hrel]
    rw [hdz]
    exact S.norm_toConfig_evalAtP_mul_sub_le hp
      (fun b hb => hW b (Finset.mem_union_right _ hb)) hJ hx₀ g hz₀ hi

/-- **Transfer of the pairs `(x_τ, Q_τ^* x_τ)`** (write-up: step "The pairs
`(x_τ, Q_τ^* x_τ)`" in the proof of `prop:striptransfer`).  Uses (T1), (T2), `lem:copy`,
`lem:pullback`(a)(b), `prop:graph`(b)(d) and `lem:cyclic`(a). -/
theorem transfer_triplePair {p : ℕ} (hp : p.Prime) {d : ZMod (p ^ n - 1)}
    {τ : DOTriple S.m n} (hτ : S.IsDOTriple p d τ) {W : ℕ}
    (hb : |centredResidue S.h ((S.e : ℤ) * (τ.b.val : ℤ))| ≤ W)
    (hb' : |centredResidue S.h ((S.e : ℤ) * (τ.b'.val : ℤ))| ≤ W)
    {J : ℕ} (hJ : 1 ≤ J) {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p)
    (hw : shift τ.w x = x) (g : Strip S.m) :
    ∃ z : ZMod (p ^ n - 1), ∀ i ∈ S.goodSites W J,
      ‖toConfig p n z i - x (S.chart i + g)‖ ≤ 1 / (p : ℝ) ^ J ∧
        ‖toConfig p n (d * z) i - ShiftPoly.act (S.liftPoly τ.Q) x (S.chart i + g)‖
          ≤ 2 / (p : ℝ) ^ J := by
  have hp2 := hp.two_le
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hdvd : τ.n' ∣ n := hτ.dvd
  have : NeZero τ.n' := ⟨hτ.pos.ne'⟩
  have hcopymem := S.copy_mem_configurations hp x g
  have hπnat : ∀ k : ℕ, reductionHom hdvd (k : ZMod n) = (k : ZMod τ.n') := fun k =>
    map_natCast (ZMod.castHom hdvd (ZMod τ.n')) k
  have hπsurj : Function.Surjective (reductionHom hdvd) := fun y =>
    ⟨(y.val : ZMod n), by rw [hπnat, ZMod.natCast_zmod_val]⟩
  have hπ1 : reductionHom hdvd 1 = 1 := by simpa using hπnat 1
  have hπb : ∀ b : ZMod n, reductionHom hdvd b = ((b.val : ℕ) : ZMod τ.n') := fun b => by
    rw [← hπnat, ZMod.natCast_zmod_val]
  -- the copy `x̃` has period `n'` (`lem:copy`(b) with (T2))
  have hper : shift (τ.n' : ZMod n) (S.copy p x g) = S.copy p x g :=
    S.shift_copy_eq_self p g hw hτ.T2
  have hc : ∀ g' b : ZMod n, reductionHom hdvd b = 0 → S.copy p x g (g' + b) = S.copy p x g g' := by
    intro g' b hb
    rw [hπb, ZMod.natCast_eq_zero_iff] at hb
    obtain ⟨k, hk⟩ := hb
    have hb' : b = (k : ℤ) • ((τ.n' : ZMod n)) := by
      rw [← ZMod.natCast_zmod_val b, hk, natCast_zsmul, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    rw [hb']
    exact Strip.apply_add_zsmul_of_shift_eq hper g' k
  obtain ⟨x', hx', hx'eq⟩ := exists_pullback_eq_of_mem_configurations hπsurj hcopymem hc
  rw [hπ1] at hx'
  obtain ⟨z', rfl⟩ := toConfig_surjective hp2 hx'
  -- (T1): the image of `d` is `p^b + p^{b'}`
  have hy : toConfig p τ.n' (reduceExponent p n τ.n' d * z') =
      shift (reductionHom hdvd τ.b) (toConfig p τ.n' z') +
        shift (reductionHom hdvd τ.b') (toConfig p τ.n' z') := by
    rw [← toConfig_pow_mul hp2, ← toConfig_pow_mul hp2, hπb, hπb, ZMod.val_natCast,
      ZMod.val_natCast, pow_mod_eq_pow_zmod hp.one_lt.le, pow_mod_eq_pow_zmod hp.one_lt.le,
      hτ.T1, add_mul, toConfig_add hp2]
  have hmem : (toConfig p τ.n' z', toConfig p τ.n' (reduceExponent p n τ.n' d * z')) ∈
      multGraph p τ.n' (reduceExponent p n τ.n' d) := ⟨z', rfl⟩
  have h1 := pullback_mem_multGraph hp2 hdvd d hmem
  rw [hy, pullback_add, ← shift_pullback, ← shift_pullback, hx'eq] at h1
  obtain ⟨z, hz⟩ := h1
  simp only [Prod.mk.injEq] at hz
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨z, fun i hi => ⟨?_, ?_⟩⟩
  · obtain ⟨hlo, hhi⟩ := hi
    have hW0 : (0 : ℤ) ≤ W := by positivity
    have hc0 : centredResidue S.h 0 = 0 := by simp [centredResidue]
    have := S.norm_copy_sub_le hp hx g hJ i 0 (by simp [hc0, S.r_nonneg i])
      (by simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, hc0, add_zero]; linarith)
    rw [add_zero, S.centredLift_zero, add_zero] at this
    rw [hz1, one_div]
    exact this
  · obtain ⟨hlo, hhi⟩ := hi
    have hb1 := abs_le.1 hb
    have hb1' := abs_le.1 hb'
    have e1 := S.norm_copy_sub_le hp hx g hJ i τ.b (by linarith) (by linarith)
    have e2 := S.norm_copy_sub_le hp hx g hJ i τ.b' (by linarith) (by linarith)
    rw [hz2, act_liftPoly_Q]
    show ‖(S.copy p x g (i + τ.b) + S.copy p x g (i + τ.b')) -
        (x (S.chart i + g + S.centredLift τ.b) + x (S.chart i + g + S.centredLift τ.b'))‖ ≤ _
    rw [show (S.copy p x g (i + τ.b) + S.copy p x g (i + τ.b')) -
        (x (S.chart i + g + S.centredLift τ.b) + x (S.chart i + g + S.centredLift τ.b')) =
        (S.copy p x g (i + τ.b) - x (S.chart i + g + S.centredLift τ.b)) +
        (S.copy p x g (i + τ.b') - x (S.chart i + g + S.centredLift τ.b')) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [show (2 : ℝ) / (p : ℝ) ^ J = ((p : ℝ) ^ J)⁻¹ + ((p : ℝ) ^ J)⁻¹ by ring]
    exact add_le_add e1 e2

/-- **Transfer** (write-up: `prop:striptransfer`(a)).  For every `(x, y) ∈ 𝐔` and
every `g ∈ Σ` there is `z ∈ ℤ/N_nℤ` with
`‖x(z)_i - x_{κ(i)+g}‖ ≤ (‖A‖₁ + |𝒯|) p^{-J}` and
`‖x(dz)_i - y_{κ(i)+g}‖ ≤ (‖B‖₁ + 2|𝒯|) p^{-J}` for all `i ∈ I_J`.
(Used in smallradical.tex, `prop:exact`.) -/
theorem exists_toConfig_close_of_mem_groupU {p : ℕ} (hp : p.Prime) {d : ZMod (p ^ n - 1)}
    {A B : CyclicPoly n} (hrel : IsRelation p n d A B) {𝒯 : Finset (DOTriple S.m n)}
    (h𝒯 : ∀ τ ∈ 𝒯, S.IsDOTriple p d τ) {W : ℕ} (hW : S.radius A B 𝒯 ≤ W)
    {J : ℕ} (hJ : 1 ≤ J) {x y : Strip S.m → UnitAddCircle}
    (hxy : (x, y) ∈ S.groupU p A B 𝒯) (g : Strip S.m) :
    ∃ z : ZMod (p ^ n - 1), ∀ i ∈ S.goodSites W J,
      ‖toConfig p n z i - x (S.chart i + g)‖
          ≤ ((l1Norm A + 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J ∧
        ‖toConfig p n (d * z) i - y (S.chart i + g)‖
          ≤ ((l1Norm B + 2 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J := by
  classical
  have hp2 := hp.two_le
  have : NeZero n := ⟨S.n_pos.ne'⟩
  let φ : ZMod (p ^ n - 1) →+ (ZMod n → UnitAddCircle) :=
    { toFun := toConfig p n
      map_zero' := toConfig_zero
      map_add' := toConfig_add hp2 }
  have hφ : ∀ w, φ w = toConfig p n w := fun _ => rfl
  obtain ⟨x₀, hx₀, xτ, hxτ, hxy_eq⟩ := S.exists_eq_of_mem_groupU hxy
  have hWAB : ∀ b ∈ supp A ∪ supp B, |centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))| ≤ W :=
    fun b hb => S.abs_centredResidue_le_of_mem_exponents hW (Finset.mem_union_left _ hb)
  obtain ⟨z₀, hz₀⟩ := S.transfer_relPair hp hrel hWAB hJ hx₀ g
  have hτex : ∀ τ ∈ 𝒯, ∃ z : ZMod (p ^ n - 1), ∀ i ∈ S.goodSites W J,
      ‖toConfig p n z i - xτ τ (S.chart i + g)‖ ≤ 1 / (p : ℝ) ^ J ∧
        ‖toConfig p n (d * z) i - ShiftPoly.act (S.liftPoly τ.Q) (xτ τ) (S.chart i + g)‖
          ≤ 2 / (p : ℝ) ^ J := by
    intro τ hτ
    have hmem : ∀ c ∈ ({τ.b, τ.b'} : Finset (ZMod n)), c ∈ S.exponents A B 𝒯 := fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τ, hτ, hc⟩)
    exact S.transfer_triplePair hp (h𝒯 τ hτ)
      (S.abs_centredResidue_le_of_mem_exponents hW (hmem _ (by simp)))
      (S.abs_centredResidue_le_of_mem_exponents hW (hmem _ (by simp)))
      hJ (hxτ τ hτ).1 (hxτ τ hτ).2 g
  choose! zτ hzτ using hτex
  have hx : x = ShiftPoly.act (S.liftPoly A) x₀ + ∑ τ ∈ 𝒯, xτ τ := by
    have := congrArg Prod.fst hxy_eq
    simpa [Prod.fst_sum] using this
  have hy : y = ShiftPoly.act (S.liftPoly B) x₀ +
      ∑ τ ∈ 𝒯, ShiftPoly.act (S.liftPoly τ.Q) (xτ τ) := by
    have := congrArg Prod.snd hxy_eq
    simpa [Prod.snd_sum] using this
  have hp0 : (0 : ℝ) < (p : ℝ) ^ J := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  refine ⟨z₀ + ∑ τ ∈ 𝒯, zτ τ, fun i hi => ⟨?_, ?_⟩⟩
  · rw [← hφ, map_add, map_sum, hx]
    simp only [hφ, Pi.add_apply, Finset.sum_apply]
    rw [show toConfig p n z₀ i + ∑ τ ∈ 𝒯, toConfig p n (zτ τ) i -
        (ShiftPoly.act (S.liftPoly A) x₀ (S.chart i + g) + ∑ τ ∈ 𝒯, xτ τ (S.chart i + g)) =
        (toConfig p n z₀ i - ShiftPoly.act (S.liftPoly A) x₀ (S.chart i + g)) +
          ∑ τ ∈ 𝒯, (toConfig p n (zτ τ) i - xτ τ (S.chart i + g)) by
      rw [Finset.sum_sub_distrib]; abel]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (hz₀ i hi).1 (norm_sum_le _ _)).trans ?_
    refine (add_le_add le_rfl (Finset.sum_le_sum fun τ hτ => (hzτ τ hτ i hi).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast
    rw [add_div, div_eq_mul_inv (𝒯.card : ℝ), one_div]
  · rw [mul_add, Finset.mul_sum, ← hφ, map_add, map_sum, hy]
    simp only [hφ, Pi.add_apply, Finset.sum_apply]
    rw [show toConfig p n (d * z₀) i + ∑ τ ∈ 𝒯, toConfig p n (d * zτ τ) i -
        (ShiftPoly.act (S.liftPoly B) x₀ (S.chart i + g) +
          ∑ τ ∈ 𝒯, ShiftPoly.act (S.liftPoly τ.Q) (xτ τ) (S.chart i + g)) =
        (toConfig p n (d * z₀) i - ShiftPoly.act (S.liftPoly B) x₀ (S.chart i + g)) +
          ∑ τ ∈ 𝒯, (toConfig p n (d * zτ τ) i -
            ShiftPoly.act (S.liftPoly τ.Q) (xτ τ) (S.chart i + g)) by
      rw [Finset.sum_sub_distrib]; abel]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (hz₀ i hi).2 (norm_sum_le _ _)).trans ?_
    refine (add_le_add le_rfl (Finset.sum_le_sum fun τ hτ => (hzτ τ hτ i hi).2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring_nf
    rfl

/-- **Size of `I_J`** (write-up: `prop:striptransfer`(b)):
`|I_J| = m · max{0, h - 2W - e(J-1)}` (truncated subtraction in `ℕ`).  Uses `lem:chart`(b).
(Used in smallradical.tex, `prop:exact`.) -/
theorem ncard_goodSites (W : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    (S.goodSites W J).ncard = S.m * (S.h - 2 * W - S.e * (J - 1)) := by
  classical
  have : NeZero n := ⟨S.n_pos.ne'⟩
  set U : ℤ := (S.h : ℤ) - 1 - W - (S.e : ℤ) * ((J : ℤ) - 1) with hU
  have heJ : (0 : ℤ) ≤ (S.e : ℤ) * ((J : ℤ) - 1) :=
    mul_nonneg (by positivity) (by omega)
  have hgs : S.goodSites W J =
      ↑(Finset.univ.filter fun i => (W : ℤ) ≤ S.r i ∧ S.r i ≤ U) := by
    ext i
    simp [goodSites, hU]
  rw [hgs, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := S.r) (t := Finset.Icc (W : ℤ) U)]
  · have hfib : ∀ r ∈ Finset.Icc (W : ℤ) U,
        ((Finset.univ.filter fun i => (W : ℤ) ≤ S.r i ∧ S.r i ≤ U).filter
          fun i => S.r i = r).card = S.m := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have h0 : 0 ≤ r := le_trans (by positivity) hr.1
      have h1 : r < S.h := by linarith [hr.2]
      rw [← S.card_r_eq r h0 h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨⟨h ▸ hr.1, h ▸ hr.2⟩, h⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Int.card_Icc, smul_eq_mul, mul_comm]
    congr 1
    have hE : (S.e : ℤ) * ((J : ℤ) - 1) = ((S.e * (J - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hJ]
      ring
    rw [hU, hE]
    omega
  · intro i hi
    have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 hi')

end StripDatum

end DembowskiOstrom
