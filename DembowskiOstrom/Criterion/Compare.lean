module

public import DembowskiOstrom.Criterion.Tripling

@[expose] public section

/-!
# Return to the cycle

Write-up: `criterion.tex`, Section "Return to the cycle" (`sec:return`): `lem:compare` and
`prop:stripcriterion`.

The proof of `lem:compare` is split into three steps: the choice of a block of length `T`
(`exists_block`), the periodic approximation `x♭` of `x♮ = ρ^* x(1)` (`exists_periodic_close`,
including `eq:blockclose`), and the conclusion from `eq:approxidentity`
(`shiftValue_eq_zero_of_norm_act_lt`).

In `lem:compare` and `prop:stripcriterion` the integer `c` is `S.countConst p A W`, the
integer of `prop:count`; `p^i` for `i ∈ ℤ/nℤ` is `(p : ZMod (p^n-1)) ^ i.val`.
-/

namespace DembowskiOstrom

open CyclicPoly

namespace ShiftPoly

variable {m : ℕ}

/-- The coordinate of `F x` at `g` is `∑_b F_b x_{g+b}` (write-up: `def:shiftpol`). -/
theorem act_apply {M : Type*} [AddCommGroup M] (F : ShiftPoly m) (x : Strip m → M)
    (g : Strip m) : act F x g = ∑ b ∈ F.coeff.support, F.coeff b • x (g + b) := by
  simp [act, Finsupp.sum, Finset.sum_apply, shift]

/-- The action of shift polynomials is subtractive in the shift polynomial (write-up: after
`def:shiftpol`). -/
theorem act_sub {M : Type*} [AddCommGroup M] (F G : ShiftPoly m) (x : Strip m → M) :
    act (F - G) x = act F x - act G x := by
  have h := act_add (F - G) G x
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The shift polynomial `S^g` acts as the shift by `g` (write-up: `def:shiftpol`). -/
theorem act_ofShift {M : Type*} [AddCommGroup M] (g : Strip m) (x : Strip m → M) :
    act (ofShift g) x = shift g x := by
  rw [ofShift, act_single, one_smul]

/-- **Close families have close images** (write-up: proof of `lem:compare`, derivation of
`eq:approxidentity`): if `‖x_{g+b} - y_{g+b}‖ ≤ δ` for all `b ∈ supp F`, then
`‖(F x)_g - (F y)_g‖ ≤ ‖F‖₁ δ`. -/
theorem norm_act_sub_act_le (F : ShiftPoly m) (x y : Strip m → UnitAddCircle) (g : Strip m)
    {δ : ℝ} (h : ∀ b ∈ F.coeff.support, ‖x (g + b) - y (g + b)‖ ≤ δ) :
    ‖act F x g - act F y g‖ ≤ (l1Norm F : ℝ) * δ := by
  rw [act_apply, act_apply, ← Finset.sum_sub_distrib]
  have hl : (l1Norm F : ℝ) = ∑ b ∈ F.coeff.support, ‖F.coeff b‖ := by
    rw [l1Norm, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  rw [hl, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [← smul_sub]
  exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left (h b hb) (norm_nonneg _))

/-- The first coordinates of the elements of the support of `F` lie in `[a, b]` (write-up:
proof of `lem:compare`, "the first coordinates of the elements of the support of `Φ` lie
between `0` and `2W`"). -/
def FstSupportIn (F : ShiftPoly m) (a b : ℤ) : Prop :=
  ∀ g ∈ F.coeff.support, a ≤ g.1 ∧ g.1 ≤ b

/-- `FstSupportIn` is preserved by sums. -/
theorem FstSupportIn.add {F G : ShiftPoly m} {a b : ℤ} (hF : FstSupportIn F a b)
    (hG : FstSupportIn G a b) : FstSupportIn (F + G) a b := by
  classical
  intro g hg
  rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
  · exact hF g h
  · exact hG g h

/-- The support of a product lies in the sum of the supports: `[a, b] + [a', b']`. -/
theorem FstSupportIn.mul {F G : ShiftPoly m} {a b a' b' : ℤ} (hF : FstSupportIn F a b)
    (hG : FstSupportIn G a' b') : FstSupportIn (F * G) (a + a') (b + b') := by
  classical
  intro g hg
  obtain ⟨c, hc, c', hc', rfl⟩ :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset F G hg)
  have := hF c hc
  have := hG c' hc'
  simp only [Prod.fst_add]
  constructor <;> linarith

/-- `FstSupportIn` is preserved by integer multiples. -/
theorem FstSupportIn.zsmul {F : ShiftPoly m} {a b : ℤ} (hF : FstSupportIn F a b) (k : ℤ) :
    FstSupportIn (k • F) a b :=
  fun g hg => hF g (Finsupp.support_smul hg)

/-- `FstSupportIn` is monotone in the interval. -/
theorem FstSupportIn.mono {F : ShiftPoly m} {a b a' b' : ℤ} (hF : FstSupportIn F a b)
    (ha : a' ≤ a) (hb : b ≤ b') : FstSupportIn F a' b' :=
  fun g hg => ⟨ha.trans (hF g hg).1, (hF g hg).2.trans hb⟩

/-- The support of `S^g` is `{g}`. -/
theorem fstSupportIn_ofShift (g : Strip m) : FstSupportIn (ofShift g) g.1 g.1 := by
  intro g' hg'
  rw [ofShift, AddMonoidAlgebra.coeff_single] at hg'
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]
  exact ⟨le_rfl, le_rfl⟩

/-- `FstSupportIn` is preserved by finite sums. -/
theorem fstSupportIn_sum {ι : Type*} (s : Finset ι) (F : ι → ShiftPoly m) {a b : ℤ}
    (h : ∀ i ∈ s, FstSupportIn (F i) a b) : FstSupportIn (∑ i ∈ s, F i) a b :=
  Finset.sum_induction _ (fun G => FstSupportIn G a b) (fun _ _ hF hG => hF.add hG)
    (fun g hg => by simp at hg) h

end ShiftPoly

/-- **Shifts on configurations of period `T`** (write-up: proof of `lem:compare`, "the maps
`S^{g₁}` and `S^{g₂}` on `𝐇_T` do not change when multiples of `(T, 0)` are added"): if
`S^{(T,0)} x = x` and `g' ≡ g` (first coordinates modulo `T`, same second coordinate), then
`S^{g'} x = S^g x`. -/
theorem Strip.shift_eq_shift_of_fst_modEq {m : ℕ} {α : Type*} {T : ℕ} {x : Strip m → α}
    (hx : shift (((T : ℤ), (0 : ZMod m)) : Strip m) x = x) {g g' : Strip m}
    (h1 : g'.1 ≡ g.1 [ZMOD T]) (h2 : g'.2 = g.2) : shift g' x = shift g x := by
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd h1.symm)
  funext g₀
  show x (g₀ + g') = x (g₀ + g)
  have : g₀ + g' = (g₀ + g) + k • (((T : ℤ), (0 : ZMod m)) : Strip m) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · simp [h2]
  rw [this, Strip.apply_add_zsmul_of_shift_eq hx]

/-- The exponents of `Q = X^b + X^{b'}` are among `b`, `b'` (write-up: `def:DOtriple`). -/
theorem DOTriple.supp_Q_subset {m n : ℕ} (τ : DOTriple m n) : supp τ.Q ⊆ {τ.b, τ.b'} := by
  classical
  intro a ha
  rw [supp, DOTriple.Q, AddMonoidAlgebra.coeff_add] at ha
  rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
  · rw [CyclicPoly.monomial, AddMonoidAlgebra.coeff_single] at h
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exact Finset.mem_insert_self _ _
  · rw [CyclicPoly.monomial, AddMonoidAlgebra.coeff_single] at h
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- **A block of length `T` avoiding three windows** (write-up: step "A block of length `T`"
in the proof of `lem:compare`).  If `T > 3(Δ + 1)` and `u₁, u₂ ∈ ℤ`, there are `u₀` with
`-T < u₀ ≤ 0` and `u₁' ≡ u₁`, `u₂' ≡ u₂ (mod T)` such that the windows
`𝒲(u) = {u, …, u + Δ}` for `u ∈ {0, u₁', u₂'}` lie in the block `{u₀, …, u₀ + T - 1}`. -/
theorem exists_block {T Δ : ℕ} (hT : 3 * (Δ + 1) < T) (u₁ u₂ : ℤ) :
    ∃ u₀ u₁' u₂' : ℤ, -(T : ℤ) < u₀ ∧ u₀ ≤ 0 ∧ u₁' ≡ u₁ [ZMOD T] ∧ u₂' ≡ u₂ [ZMOD T] ∧
      ∀ u ∈ ({0, u₁', u₂'} : Set ℤ), u₀ ≤ u ∧ u + Δ ≤ u₀ + T - 1 := by
  classical
  set bad : Finset ℤ := ((Finset.range (Δ + 1)).image fun j : ℕ => ((0 : ℤ) + j) % T) ∪
    ((Finset.range (Δ + 1)).image fun j : ℕ => (u₁ + j) % T) ∪
    ((Finset.range (Δ + 1)).image fun j : ℕ => (u₂ + j) % T) with hbad
  have hcard : bad.card < (Finset.Ico (0 : ℤ) T).card := by
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
    calc bad.card ≤ (Δ + 1) + (Δ + 1) + (Δ + 1) := by
          refine (Finset.card_union_le _ _).trans ?_
          refine add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_ <;>
            exact Finset.card_image_le.trans (by simp)
      _ < T := by omega
  obtain ⟨r, hr, hrbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_Ico] at hr
  have hT0 : (0 : ℤ) < T := by omega
  have key : ∀ u : ℤ, (∀ j : ℕ, j < Δ + 1 → (u + j) % T ≠ r) →
      r - T ≤ (r - T) + (u - (r - T)) % T ∧
        (r - T) + (u - (r - T)) % T + Δ ≤ (r - T) + T - 1 := by
    intro u hu
    have h0 := Int.emod_nonneg (u - (r - T)) hT0.ne'
    have h1 := Int.emod_lt_of_pos (u - (r - T)) hT0
    refine ⟨by omega, ?_⟩
    by_contra hcon
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = T - (u - (r - T)) % T :=
      ⟨(T - (u - (r - T)) % T).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine hu j (by omega) ?_
    have hdiv := Int.emod_add_mul_ediv (u - (r - T)) T
    have : u + (j : ℤ) = r + T * ((u - (r - T)) / T) := by rw [hj]; linarith
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hrbad (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨0, by simp, by simp⟩)))
  have h00 : (r - T) + (0 - (r - T)) % T = 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  refine ⟨r - T, (r - T) + (u₁ - (r - T)) % T, (r - T) + (u₂ - (r - T)) % T, by omega, by omega,
    ?_, ?_, ?_⟩
  · have := (Int.mod_modEq (u₁ - (r - T)) T).add_left (r - T)
    rwa [add_sub_cancel] at this
  · have := (Int.mod_modEq (u₂ - (r - T)) T).add_left (r - T)
    rwa [add_sub_cancel] at this
  · intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · have := key 0 fun j hj h => hrbad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, h⟩)))
      rwa [h00] at this
    · exact key u₁ fun j hj h => hrbad (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, h⟩)))
    · exact key u₂ fun j hj h => hrbad (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, h⟩))

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The lift of an element `A'` with `|[e a]_h| ≤ W` for all `a ∈ supp A'` has the first
coordinates of its support in `[-W, W]` (write-up: after `def:shiftpol`). -/
theorem fstSupportIn_liftPoly {A' : CyclicPoly n} {W : ℕ}
    (h : ∀ a ∈ supp A', |centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| ≤ W) :
    ShiftPoly.FstSupportIn (S.liftPoly A') (-W) W := by
  intro g hg
  rw [S.support_liftPoly, Finset.mem_image] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  rw [centredLift_fst]
  exact abs_le.1 (h a ha)

/-- `Θ_ℓ` is supported on `{0} × ℤ/mℤ` (write-up: before `prop:count`). -/
theorem fstSupportIn_Theta (ℓ : ℕ) : ShiftPoly.FstSupportIn (S.Theta ℓ) 0 0 :=
  ShiftPoly.fstSupportIn_sum _ _ fun _ _ => ShiftPoly.fstSupportIn_ofShift _

/-- **A periodic configuration with the same digits on a block** (write-up: step "A
configuration of period `T`" in the proof of `lem:compare`, including `eq:blockclose`).  For
`x ∈ 𝐇`, `T ≥ 1`, `u₀ ∈ ℤ` and `k₀ ≥ 0` there is `x♭ ∈ 𝐇_T` (the value of the digits of `x`
read on the block `ℬ = {u₀, …, u₀ + T - 1}` and repeated with period `T`) such that
`‖x♭_g - x_g‖ ≤ p^{-k₀}` for every `g = (u, v)` with `u + e k ∈ ℬ` for `0 ≤ k < k₀`.
Uses `lem:digits`(a)(b), `lem:reading`(a)(b), `eq:digitagree`. -/
theorem exists_periodic_close {p : ℕ} (hp : p.Prime) {x : Strip S.m → UnitAddCircle}
    (hx : x ∈ S.configs p) {T : ℕ} (hT : 1 ≤ T) (u₀ : ℤ) (k₀ : ℕ) :
    ∃ x' ∈ S.periodicConfigs p T, ∀ g : Strip S.m,
      (∀ k < k₀, u₀ ≤ g.1 + (S.e : ℤ) * k ∧ g.1 + (S.e : ℤ) * k ≤ u₀ + T - 1) →
        ‖x' g - x g‖ ≤ ((p : ℝ) ^ k₀)⁻¹ := by
  have hp2 := hp.two_le
  have hT0 : (0 : ℤ) < T := by omega
  set a : Strip S.m → ℤ := fun g => digit p x ((u₀ + (g.1 - u₀) % T, g.2)) with ha
  have hab : ∃ B : ℤ, ∀ g, |a g| ≤ B := ⟨(p : ℤ) - 1, fun g => abs_le.2
    ⟨by linarith [digit_nonneg hp2 x ((u₀ + (g.1 - u₀) % T, g.2))], digit_le hp2 x _⟩⟩
  refine ⟨value p S.σ a, (S.mem_periodicConfigs_iff).2 ⟨value_mem_configurations hp2 hab, ?_⟩,
    fun g hg => ?_⟩
  · rw [shift_value]
    congr 1
    funext g
    simp only [ha, shift, Prod.fst_add, Prod.snd_add, add_zero]
    rw [show g.1 + (T : ℤ) - u₀ = (g.1 - u₀) + T by ring, Int.add_emod_right]
  · have hxg : x g = ((∑' k : ℕ, (digit p x (g + k • S.σ) : ℝ) *
        ((p : ℝ) ^ (k + 1))⁻¹ : ℝ) : UnitAddCircle) := by
      rw [(hasSum_digit hp2 hx _).tsum_eq, coe_frac]
    have hval : value p S.σ a g = ((∑' k : ℕ, (a (g + k • S.σ) : ℝ) *
        ((p : ℝ) ^ (k + 1))⁻¹ : ℝ) : UnitAddCircle) := rfl
    rw [hval, hxg, ← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
    rw [Real.norm_eq_abs]
    apply abs_tsum_digits_sub_le hp2 k₀
    · intro k
      exact ⟨digit_nonneg hp2 _ _, digit_le hp2 _ _⟩
    · intro k
      exact ⟨digit_nonneg hp2 _ _, digit_le hp2 _ _⟩
    · intro k hk
      obtain ⟨h1, h2⟩ := hg k hk
      simp only [ha]
      congr 1
      have hfst : (g + k • S.σ).1 = g.1 + (S.e : ℤ) * k := by
        simp [σ, mul_comm]
      refine Prod.ext ?_ rfl
      simp only
      rw [hfst, Int.emod_eq_of_lt (by omega) (by omega)]
      ring

/-- **Small values at `x♮` force `E(p) = 0`** (write-up: step "Conclusion" in the proof of
`lem:compare`).  For a shift polynomial `E`, the coordinate at `0` of `E ρ^* x(1)` is the
class of `⟨E(p)⟩/N`; hence if its distance to `0` is `< 1/N`, then `E(p) = 0`.  Uses
`lem:shiftpol`(a). -/
theorem shiftValue_eq_zero_of_norm_act_lt {p : ℕ} (hp : p.Prime) (E : ShiftPoly S.m)
    (hE : ‖ShiftPoly.act E (pullback S.ρ (toConfig p n 1)) 0‖ < 1 / ((p ^ n - 1 : ℕ) : ℝ)) :
    S.shiftValue p E = 0 := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero hp.two_le
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  rw [S.act_pullback_rho_toConfig hp, mul_one] at hE
  set z := S.shiftValue p E with hz
  have h0 : pullback S.ρ (toConfig p n z) 0 =
      (((z.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) := by
    simp [pullback, toConfig, map_zero]
  rw [h0, UnitAddCircle.norm_eq] at hE
  by_contra hz0
  have hz1 : 1 ≤ z.val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero z).2 hz0)
  have hz2 : z.val + 1 ≤ p ^ n - 1 := ZMod.val_lt z
  have hN0 : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hz1' : (1 : ℝ) ≤ z.val := by exact_mod_cast hz1
  have hz2' : (z.val : ℝ) + 1 ≤ ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hz2
  set N : ℝ := ((p ^ n - 1 : ℕ) : ℝ) with hNdef
  have hN1 : 0 < 1 / N := by positivity
  have hlow : 1 / N ≤ |(z.val : ℝ) / N - round ((z.val : ℝ) / N)| := by
    rcases le_or_gt (round ((z.val : ℝ) / N)) 0 with h | h
    · have h' : (round ((z.val : ℝ) / N) : ℝ) ≤ 0 := by exact_mod_cast h
      have : 1 / N ≤ (z.val : ℝ) / N := div_le_div_of_nonneg_right hz1' hN0.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : (1 : ℝ) ≤ round ((z.val : ℝ) / N) := by exact_mod_cast h
      have : (z.val : ℝ) / N ≤ 1 - 1 / N := by
        rw [div_le_iff₀ hN0, sub_mul, one_div, inv_mul_cancel₀ hN0.ne']
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
  linarith

variable {S} {p : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
  {τℓ : ℕ → DOTriple S.m n} {W : ℕ}

/-- The first coordinates of the support of `Φ` lie in `[0, 2W]` (write-up: proof of
`lem:compare`, after `eq:exactidentity`, by `eq:PhiPsi` and the definition of the radius). -/
theorem fstSupportIn_Phi (hW : S.radius A B 𝒯 ≤ W) :
    ShiftPoly.FstSupportIn (S.Phi A W) 0 (2 * W) := by
  have hA : ShiftPoly.FstSupportIn (S.liftPoly A) (-W) W := S.fstSupportIn_liftPoly fun a ha =>
    S.abs_centredResidue_le_of_mem_exponents hW
      (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  refine ShiftPoly.FstSupportIn.add ?_ (ShiftPoly.FstSupportIn.zsmul ?_ _)
  · exact ((ShiftPoly.fstSupportIn_ofShift _).mul hA).mono (by dsimp only; omega)
      (by dsimp only; omega)
  · refine ((ShiftPoly.fstSupportIn_ofShift _).mul
      (ShiftPoly.fstSupportIn_sum _ _ fun ℓ _ => S.fstSupportIn_Theta ℓ)).mono
      (by dsimp only; omega) (by dsimp only; omega)

/-- The first coordinates of the support of `Ψ` lie in `[0, 3W]` (write-up: proof of
`lem:compare`, after `eq:exactidentity`, by `eq:PhiPsi` and the definition of the radius). -/
theorem fstSupportIn_Psi (hτ : S.HasPrimeTriples 𝒯 τℓ) (hW : S.radius A B 𝒯 ≤ W) :
    ShiftPoly.FstSupportIn (S.Psi A B τℓ W) 0 (3 * W) := by
  have hB : ShiftPoly.FstSupportIn (S.liftPoly B) (-W) W := S.fstSupportIn_liftPoly fun a ha =>
    S.abs_centredResidue_le_of_mem_exponents hW
      (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have hQ : ∀ ℓ ∈ S.m.primeFactors, ShiftPoly.FstSupportIn (S.liftPoly (τℓ ℓ).Q) (-W) W := by
    intro ℓ hℓ
    refine S.fstSupportIn_liftPoly fun a ha => S.abs_centredResidue_le_of_mem_exponents hW ?_
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τℓ ℓ, (hτ ℓ hℓ).1, ?_⟩)
    exact (τℓ ℓ).supp_Q_subset ha
  refine ShiftPoly.FstSupportIn.add ?_ (ShiftPoly.FstSupportIn.zsmul ?_ _)
  · exact ((ShiftPoly.fstSupportIn_ofShift _).mul hB).mono (by dsimp only; omega)
      (by dsimp only; omega)
  · refine ((ShiftPoly.fstSupportIn_ofShift _).mul
      (ShiftPoly.fstSupportIn_sum _ _ fun ℓ hℓ => (hQ ℓ hℓ).mul (S.fstSupportIn_Theta ℓ))).mono
      (by dsimp only; omega) (by dsimp only; omega)

/-- **Comparison with the cycle** (write-up: `lem:compare`).  Under (H1)–(H3), let `k₀ ≥ 1`
with `(‖Ψ‖₁ + 2‖Φ‖₁) p^{-k₀} < 1/N`, `Δ = 3W + e(k₀ - 1)`, `T > 3(Δ + 1)`, and suppose
`𝐔_T = {(x, S^{g₁} x + S^{g₂} x) : x ∈ 𝐇_T}`.  Then `c (d - p^i - p^j) = 0` in `ℤ/N_nℤ` for
some `i, j ∈ ℤ/nℤ`, where `c` is the integer of `prop:count`.  Uses `prop:count`(a)(b),
`lem:shiftpol`(a). -/
theorem exists_countConst_mul_eq_zero_of_UT_eq (hH : S.StripHyp p d A B 𝒯 τℓ W) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀)
    (hk₀N : ((ShiftPoly.l1Norm (S.Psi A B τℓ W) + 2 * ShiftPoly.l1Norm (S.Phi A W) : ℕ) : ℝ) /
      (p : ℝ) ^ k₀ < 1 / ((p ^ n - 1 : ℕ) : ℝ))
    {T : ℕ} (hT : 3 * (3 * W + S.e * (k₀ - 1) + 1) < T) {g₁ g₂ : Strip S.m}
    (hUT : (S.UT p A B 𝒯 T : Set (FamilyPair (Strip S.m))) = S.periodicGraph p T g₁ g₂) :
    ∃ i j : ZMod n, ((S.countConst p A W : ℤ) : ZMod (p ^ n - 1)) *
      (d - (p : ZMod (p ^ n - 1)) ^ i.val - (p : ZMod (p ^ n - 1)) ^ j.val) = 0 := by
  have hp := hH.prime
  have hp2 := hp.two_le
  have : NeZero n := ⟨S.n_pos.ne'⟩
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k₀ = k₁ + 1 := ⟨k₀ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hT
  -- the block `ℬ = {u₀, …, u₀ + T - 1}`
  obtain ⟨u₀, u₁', u₂', -, -, hu₁, hu₂, hwin⟩ := exists_block hT g₁.1 g₂.1
  have hΔ : ((3 * W + S.e * k₁ : ℕ) : ℤ) = 3 * (W : ℤ) + (S.e : ℤ) * k₁ := by push_cast; ring
  rw [hΔ] at hwin
  obtain ⟨hw00, hw0⟩ := hwin 0 (by simp)
  obtain ⟨hw1, hw1'⟩ := hwin u₁' (by simp)
  obtain ⟨hw2, hw2'⟩ := hwin u₂' (by simp)
  set g₁' : Strip S.m := (u₁', g₁.2) with hg₁'
  set g₂' : Strip S.m := (u₂', g₂.2) with hg₂'
  -- `x♮ = ρ^* x(1)` and its periodic approximation `x♭`
  set xn : Strip S.m → UnitAddCircle := pullback S.ρ (toConfig p n 1) with hxn
  have hxn_mem : xn ∈ S.configs p :=
    S.pullback_rho_mem_configs p (toConfig_mem_configurations hp2 1)
  obtain ⟨xb, hxb, hclose⟩ := S.exists_periodic_close hp hxn_mem (T := T) (by omega) u₀ (k₁ + 1)
  have hxbT := (S.mem_periodicConfigs_iff).1 hxb
  have hper : ∀ F : ShiftPoly S.m, ShiftPoly.act F xb ∈ S.periodicConfigs p T := fun F =>
    (S.mem_periodicConfigs_iff).2 ⟨ShiftPoly.act_mem_configurations F hxbT.1,
      by rw [← ShiftPoly.act_shift, hxbT.2]⟩
  -- `eq:exactidentity`
  have hmem : (ShiftPoly.act (S.Phi A W) xb, ShiftPoly.act (S.Psi A B τℓ W) xb) ∈
      (S.UT p A B 𝒯 T : Set (FamilyPair (Strip S.m))) :=
    AddSubgroup.mem_inf.2 ⟨S.act_Phi_Psi_mem_groupU hH.primeTriples W hxbT.1,
      AddSubgroup.mem_prod.2 ⟨hper _, hper _⟩⟩
  rw [hUT] at hmem
  obtain ⟨-, hexact⟩ := hmem
  have hΦT := ((S.mem_periodicConfigs_iff).1 (hper (S.Phi A W))).2
  rw [← Strip.shift_eq_shift_of_fst_modEq hΦT (g' := g₁') hu₁ rfl,
    ← Strip.shift_eq_shift_of_fst_modEq hΦT (g' := g₂') hu₂ rfl] at hexact
  have hzero : ShiftPoly.act (S.Psi A B τℓ W) xb 0 - ShiftPoly.act (S.Phi A W) xb g₁' -
      ShiftPoly.act (S.Phi A W) xb g₂' = 0 := by
    have := congrFun hexact 0
    simp only [Pi.add_apply, shift, zero_add] at this
    rw [this]
    abel
  -- `eq:approxidentity`
  set δ : ℝ := ((p : ℝ) ^ (k₁ + 1))⁻¹ with hδ
  have hΦs := fstSupportIn_Phi hH.radius_le
  have hΨs := fstSupportIn_Psi hH.primeTriples hH.radius_le
  have hek : ∀ k < k₁ + 1, 0 ≤ (S.e : ℤ) * k ∧ (S.e : ℤ) * k ≤ (S.e : ℤ) * k₁ := by
    intro k hk
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k ≤ k₁))
      (by positivity)⟩
  have hW0 : (0 : ℤ) ≤ W := by positivity
  have hΨ : ‖ShiftPoly.act (S.Psi A B τℓ W) xb 0 - ShiftPoly.act (S.Psi A B τℓ W) xn 0‖ ≤
      (ShiftPoly.l1Norm (S.Psi A B τℓ W) : ℝ) * δ := by
    refine ShiftPoly.norm_act_sub_act_le _ _ _ _ fun b hb => hclose _ fun k hk => ?_
    obtain ⟨hb0, hb1⟩ := hΨs b hb
    obtain ⟨hk0, hk1⟩ := hek k hk
    simp only [zero_add]
    constructor <;> linarith
  have hΦ : ∀ g ∈ ({g₁', g₂'} : Set (Strip S.m)),
      ‖ShiftPoly.act (S.Phi A W) xb g - ShiftPoly.act (S.Phi A W) xn g‖ ≤
        (ShiftPoly.l1Norm (S.Phi A W) : ℝ) * δ := by
    intro g hg
    have hgw : u₀ ≤ g.1 ∧ g.1 + (3 * (W : ℤ) + (S.e : ℤ) * k₁) ≤ u₀ + T - 1 := by
      rcases hg with rfl | rfl
      · exact ⟨hw1, hw1'⟩
      · exact ⟨hw2, hw2'⟩
    refine ShiftPoly.norm_act_sub_act_le _ _ _ _ fun b hb => hclose _ fun k hk => ?_
    obtain ⟨hb0, hb1⟩ := hΦs b hb
    obtain ⟨hk0, hk1⟩ := hek k hk
    simp only [Prod.fst_add]
    constructor <;> linarith [hgw.1, hgw.2]
  have hΦ1 := hΦ g₁' (by simp)
  have hΦ2 := hΦ g₂' (by simp)
  set E : ShiftPoly S.m := S.Psi A B τℓ W - ShiftPoly.ofShift g₁' * S.Phi A W -
    ShiftPoly.ofShift g₂' * S.Phi A W with hE
  have hactE : ShiftPoly.act E xn 0 = ShiftPoly.act (S.Psi A B τℓ W) xn 0 -
      ShiftPoly.act (S.Phi A W) xn g₁' - ShiftPoly.act (S.Phi A W) xn g₂' := by
    rw [hE, ShiftPoly.act_sub, ShiftPoly.act_sub, ShiftPoly.act_mul, ShiftPoly.act_mul,
      ShiftPoly.act_ofShift, ShiftPoly.act_ofShift]
    simp only [Pi.sub_apply, shift, zero_add]
  have hEsmall : ‖ShiftPoly.act E xn 0‖ < 1 / ((p ^ n - 1 : ℕ) : ℝ) := by
    rw [hactE]
    have hsplit : ShiftPoly.act (S.Psi A B τℓ W) xn 0 - ShiftPoly.act (S.Phi A W) xn g₁' -
        ShiftPoly.act (S.Phi A W) xn g₂' =
        -((ShiftPoly.act (S.Psi A B τℓ W) xb 0 - ShiftPoly.act (S.Psi A B τℓ W) xn 0) -
          (ShiftPoly.act (S.Phi A W) xb g₁' - ShiftPoly.act (S.Phi A W) xn g₁') -
          (ShiftPoly.act (S.Phi A W) xb g₂' - ShiftPoly.act (S.Phi A W) xn g₂')) +
        (ShiftPoly.act (S.Psi A B τℓ W) xb 0 - ShiftPoly.act (S.Phi A W) xb g₁' -
          ShiftPoly.act (S.Phi A W) xb g₂') := by abel
    rw [hsplit, hzero, add_zero, norm_neg]
    refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
    refine lt_of_le_of_lt (add_le_add (add_le_add hΨ hΦ1) hΦ2) ?_
    convert hk₀N using 1
    rw [hδ, div_eq_mul_inv]
    push_cast
    ring
  -- conclusion
  have hE0 := S.shiftValue_eq_zero_of_norm_act_lt hp E hEsmall
  have hval : ∀ g : Strip S.m, S.shiftValue p (ShiftPoly.ofShift g) =
      (p : ZMod (p ^ n - 1)) ^ (S.ρ g).val := fun g => by
    rw [ShiftPoly.ofShift, S.shiftValue_single, Int.cast_one, one_mul]
  have hE0' : S.shiftValue p (S.Psi A B τℓ W) -
      (p : ZMod (p ^ n - 1)) ^ (S.ρ g₁').val * S.shiftValue p (S.Phi A W) -
      (p : ZMod (p ^ n - 1)) ^ (S.ρ g₂').val * S.shiftValue p (S.Phi A W) = 0 := by
    rw [← hE0, hE]
    change _ = S.shiftValueHom hp _
    rw [map_sub, map_sub, map_mul, map_mul]
    change _ = S.shiftValue p _ - S.shiftValue p (ShiftPoly.ofShift g₁') * _ -
      S.shiftValue p (ShiftPoly.ofShift g₂') * _
    rw [hval, hval]
    rfl
  rw [S.shiftValue_Psi hp hH.rel hH.triples hH.primeTriples W] at hE0'
  obtain ⟨Φ', -, hΦ'⟩ := S.exists_Phi_inverse hp hH.radius_le
  refine ⟨S.ρ g₁', S.ρ g₂', ?_⟩
  rw [← hΦ']
  linear_combination S.shiftValue p Φ' * hE0'

/-- **Criterion on the strip** (write-up: `prop:stripcriterion`).  Under
(H1)–(H3) and conditions (a), (b), (c) of `lem:tripling` (with constants `p(3)`, `ε(3)` as in
`thm:general`), the integer `c` of `prop:count` satisfies
`1 ≤ |c| ≤ (p^{2W/e} (1 + ‖A‖₁)(1 + m))^{em}`, and `c (d - p^i - p^j) = 0` in `ℤ/N_nℤ` for some
`i, j ∈ ℤ/nℤ`.  (Used in criterion.tex, proof of `thm:criterion`, and in smallradical.tex,
`prop:twisted`.) -/
theorem stripCriterion (hH : S.StripHyp p d A B 𝒯 τℓ W) {pr : ℕ} {ε : ℝ}
    (hconst : HasOddLiftingConstants 3 pr ε) (hm6 : Nat.Coprime S.m 6) (hpr : pr ≤ p)
    (hb : ∃ g g' : Strip S.m, ∀ x ∈ S.periodicConfigs p 1,
      (x, shift g x + shift g' x) ∈ S.groupU p A B 𝒯)
    (hc : ∃ J : ℕ, 1 ≤ J ∧ S.stripDefect p A B 𝒯 W J ≤ ε) :
    S.countConst p A W ≠ 0 ∧
      |(S.countConst p A W : ℝ)| ≤
        ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m)) ^ (S.e * S.m) ∧
      ∃ i j : ZMod n, ((S.countConst p A W : ℤ) : ZMod (p ^ n - 1)) *
        (d - (p : ZMod (p ^ n - 1)) ^ i.val - (p : ZMod (p ^ n - 1)) ^ j.val) = 0 := by
  have hp := hH.prime
  refine ⟨S.countConst_ne_zero hp hH.radius_le hH.nonvanishing,
    S.abs_countConst_le hp hH.radius_le, ?_⟩
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero hp.two_le
  set C := ShiftPoly.l1Norm (S.Psi A B τℓ W) + 2 * ShiftPoly.l1Norm (S.Phi A W) with hC
  -- `eq:kzero`
  set k₀ := C * (p ^ n - 1) + 1 with hk₀
  have hk₀lt : C * (p ^ n - 1) < p ^ k₀ := (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  have hk₀N : (C : ℝ) / (p : ℝ) ^ k₀ < 1 / ((p ^ n - 1 : ℕ) : ℝ) := by
    have hp0 : (0 : ℝ) < (p : ℝ) ^ k₀ := by have := hp.pos; positivity
    have hN0 : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hN
    rw [div_lt_div_iff₀ hp0 hN0, one_mul]
    exact_mod_cast hk₀lt
  -- `s` with `3^s > 3 (Δ + 1)`
  set Δ := 3 * W + S.e * (k₀ - 1) with hΔ
  have hs : 3 * (Δ + 1) < 3 ^ (Δ + 2) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (by norm_num)) (by norm_num)
  obtain ⟨g₁, g₂, hg⟩ := S.exists_UT_eq_periodicGraph hH hconst hm6 hpr hb hc (Δ + 2) (by omega)
  exact exists_countConst_mul_eq_zero_of_UT_eq hH (by omega) hk₀N hs hg

end StripDatum

end DembowskiOstrom
