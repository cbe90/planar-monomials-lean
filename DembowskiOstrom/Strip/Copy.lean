module

public import DembowskiOstrom.Strip.GroupU
public import DembowskiOstrom.Configurations.Digits

@[expose] public section

/-!
# Copying expansions along the chart

Write-up: `strip.tex`, Section "Transfer" (`sec:striptransfer`): the estimate
`eq:digitagree` and `lem:copy`.

For `x ∈ 𝐇` and `g ∈ Σ`, `S.copy p x g ∈ H_n` is the configuration `x̃ = Λ(a)` on the cycle
whose representation `a_i = D_{κ(i)+g}(x)` consists of the digits of `x` along the translate
of the chart by `g` (`Λ` is `value p (1 : ZMod n)`, `D` is `digit p`).

Proofs use `lem:digits`, `lem:reading` (digits.tex).
-/

namespace DembowskiOstrom

open CyclicPoly

/-- **Agreeing digit expansions are close** (write-up: `eq:digitagree`).  If `a, a'` are
sequences of integers in `[0, p-1]` with `a_k = a'_k` for `k < k₀`, then
`|∑ a_k p^{-k-1} - ∑ a'_k p^{-k-1}| ≤ p^{-k₀}`. -/
theorem abs_tsum_digits_sub_le {p : ℕ} (hp : 2 ≤ p) (k₀ : ℕ) {a a' : ℕ → ℤ}
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ p - 1) (ha' : ∀ k, 0 ≤ a' k ∧ a' k ≤ p - 1)
    (hagree : ∀ k < k₀, a k = a' k) :
    |∑' k : ℕ, (a k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ - ∑' k : ℕ, (a' k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹|
      ≤ ((p : ℝ) ^ k₀)⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  -- a digit sequence gives a summable series with sum in `[0, 1]`
  have key : ∀ b : ℕ → ℤ, (∀ k, 0 ≤ b k ∧ b k ≤ p - 1) →
      Summable (fun k : ℕ => (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) ∧
      0 ≤ ∑' k : ℕ, (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ ∧
      ∑' k : ℕ, (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
    intro b hb
    have hG := hasSum_mul_inv_pow_succ hp ((p : ℝ) - 1)
    have h0 : ∀ k, 0 ≤ (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ := fun k =>
      mul_nonneg (by exact_mod_cast (hb k).1) (by positivity)
    have hle : ∀ k, (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ ≤ ((p : ℝ) - 1) * ((p : ℝ) ^ (k + 1))⁻¹ := by
      intro k
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := (hb k).2
      have h' : ((b k : ℤ) : ℝ) ≤ (((p : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h'
    have hs : Summable fun k : ℕ => (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ :=
      Summable.of_nonneg_of_le h0 hle hG.summable
    refine ⟨hs, tsum_nonneg h0, ?_⟩
    calc ∑' k : ℕ, (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹
        ≤ ∑' k : ℕ, ((p : ℝ) - 1) * ((p : ℝ) ^ (k + 1))⁻¹ := hs.tsum_le_tsum hle hG.summable
      _ = 1 := by rw [hG.tsum_eq, div_self (by linarith)]
  -- splitting off the first `k₀` terms
  have hsplit : ∀ b : ℕ → ℤ, Summable (fun k : ℕ => (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) →
      ∑' k : ℕ, (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ =
        ∑ k ∈ Finset.range k₀, (b k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ +
          ((p : ℝ) ^ k₀)⁻¹ * ∑' j : ℕ, (b (j + k₀) : ℝ) * ((p : ℝ) ^ (j + 1))⁻¹ := by
    intro b hb
    rw [← hb.sum_add_tsum_nat_add k₀, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    rw [show j + k₀ + 1 = (j + 1) + k₀ by ring, pow_add, mul_inv]
    ring
  obtain ⟨hs, -, -⟩ := key a ha
  obtain ⟨hs', -, -⟩ := key a' ha'
  obtain ⟨-, hT0, hT1⟩ := key (fun j => a (j + k₀)) (fun k => ha (k + k₀))
  obtain ⟨-, hT0', hT1'⟩ := key (fun j => a' (j + k₀)) (fun k => ha' (k + k₀))
  have hfin : ∑ k ∈ Finset.range k₀, (a k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ =
      ∑ k ∈ Finset.range k₀, (a' k : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ :=
    Finset.sum_congr rfl fun k hk => by rw [hagree k (Finset.mem_range.1 hk)]
  rw [hsplit a hs, hsplit a' hs', hfin, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [abs_le]
  constructor <;> linarith

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The digits `a_i = D_{κ(i)+g}(x)` of `x` along the translate of the chart by `g`
(write-up: `lem:copy`). -/
noncomputable def copyDigits (p : ℕ) (x : Strip S.m → UnitAddCircle) (g : Strip S.m) :
    ZMod n → ℤ :=
  fun i => digit p x (S.chart i + g)

/-- The configuration `x̃ = Λ(a) ∈ H_n` with the representation `a_i = D_{κ(i)+g}(x)`
(write-up: `lem:copy`). -/
noncomputable def copy (p : ℕ) (x : Strip S.m → UnitAddCircle) (g : Strip S.m) :
    ZMod n → UnitAddCircle :=
  value p (1 : ZMod n) (S.copyDigits p x g)

/-- **`x̃` is a configuration on the cycle** (write-up: after `lem:copy`; uses
`lem:digits`(a) and `lem:reading`(a)). -/
theorem copy_mem_configurations {p : ℕ} (hp : p.Prime) (x : Strip S.m → UnitAddCircle)
    (g : Strip S.m) : S.copy p x g ∈ configurations p (1 : ZMod n) := by
  have hp2 := hp.two_le
  refine value_mem_configurations hp2 ⟨(p : ℤ) - 1, fun i => ?_⟩
  show |digit p x (S.chart i + g)| ≤ (p : ℤ) - 1
  exact abs_le.2 ⟨by linarith [digit_nonneg hp2 x (S.chart i + g)], digit_le hp2 x _⟩

/-- **Copying is accurate away from the seam** (write-up: `lem:copy`(a)).  Let `x ∈ 𝐇`,
`J ≥ 1`, and `i, b ∈ ℤ/nℤ` with `0 ≤ r(i) + [e b]_h` and `r(i) + [e b]_h + e (J-1) ≤ h - 1`.
Then `‖x̃_{i+b} - x_{κ(i)+g+b^*}‖ ≤ p^{-J}`. -/
theorem norm_copy_sub_le {p : ℕ} (hp : p.Prime) {x : Strip S.m → UnitAddCircle}
    (hx : x ∈ S.configs p) (g : Strip S.m) {J : ℕ} (_hJ : 1 ≤ J) (i b : ZMod n)
    (h0 : 0 ≤ S.r i + centredResidue S.h ((S.e : ℤ) * (b.val : ℤ)))
    (h1 : S.r i + centredResidue S.h ((S.e : ℤ) * (b.val : ℤ)) + (S.e : ℤ) * ((J : ℤ) - 1)
      ≤ (S.h : ℤ) - 1) :
    ‖S.copy p x g (i + b) - x (S.chart i + g + S.centredLift b)‖ ≤ ((p : ℝ) ^ J)⁻¹ := by
  have hp2 := hp.two_le
  have hxg : x (S.chart i + g + S.centredLift b) =
      ((∑' k : ℕ, (digit p x (S.chart i + g + S.centredLift b + k • S.σ) : ℝ) *
        ((p : ℝ) ^ (k + 1))⁻¹ : ℝ) : UnitAddCircle) := by
    rw [(hasSum_digit hp2 hx _).tsum_eq, coe_frac]
  have hcopy : S.copy p x g (i + b) =
      ((∑' k : ℕ, (S.copyDigits p x g (i + b + k • (1 : ZMod n)) : ℝ) *
        ((p : ℝ) ^ (k + 1))⁻¹ : ℝ) : UnitAddCircle) := rfl
  rw [hcopy, hxg, ← AddCircle.coe_sub]
  refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
  rw [Real.norm_eq_abs]
  apply abs_tsum_digits_sub_le hp2 J
  · intro k
    exact ⟨digit_nonneg hp2 _ _, digit_le hp2 _ _⟩
  · intro k
    exact ⟨digit_nonneg hp2 _ _, digit_le hp2 _ _⟩
  · intro k hk
    have hk' : (k : ℤ) ≤ (J : ℤ) - 1 := by omega
    have he : (0 : ℤ) ≤ S.e := by positivity
    have hκ := S.chart_add_add i b k (by positivity) (by nlinarith)
    simp only [copyDigits]
    rw [nsmul_eq_mul, mul_one, hκ, natCast_zsmul]
    congr 1
    abel

/-- **Copying preserves periods** (write-up: `lem:copy`(b)).  If `S^w x = x` and
`κ(i + n') - κ(i) ∈ ℤ w` for all `i`, then `S^{n'} x̃ = x̃`.  (The write-up also assumes
`x ∈ 𝐇` and `0 < n' ∣ n`; these are not needed.) -/
theorem shift_copy_eq_self (p : ℕ) {x : Strip S.m → UnitAddCircle} (g : Strip S.m)
    {n' : ℕ} {w : Strip S.m} (hw : shift w x = x)
    (hκ : ∀ i : ZMod n, ∃ k : ℤ, S.chart (i + (n' : ZMod n)) - S.chart i = k • w) :
    shift (n' : ZMod n) (S.copy p x g) = S.copy p x g := by
  unfold copy
  rw [shift_value]
  congr 1
  funext i
  obtain ⟨k, hk⟩ := hκ i
  show digit p x (S.chart (i + (n' : ZMod n)) + g) = digit p x (S.chart i + g)
  rw [sub_eq_iff_eq_add] at hk
  rw [hk]
  unfold digit
  rw [show k • w + S.chart i + g = (S.chart i + g) + k • w by abel,
    Strip.apply_add_zsmul_of_shift_eq hw]

end StripDatum

end DembowskiOstrom
