module

public import DembowskiOstrom.PrimeFactors.DigitsProduct
public import DembowskiOstrom.Fourier.Bonferroni

@[expose] public section

/-!
# No large digit at up to `2p` places

Write-up: `primefactors.tex`, Section "Random elements with small Fourier coefficients",
`prop:digits`(c) and its proof, split into:

* the first Bonferroni inequality of `eq:bonferroni` (odd order), applied to the indicator
  functions of events and integrated (a statement about arbitrary `FinDist`);
* the second Bonferroni inequality (even order) for `k'` equal numbers `3/p`, together with
  `C(k', ν+1) ≤ (2p)^{ν+1}/(ν+1)!` (a purely numerical bound);
* `prop:digits`(c).

The Bonferroni inequalities themselves are `bonferroniSum_le_prod_of_odd` and
`prod_le_bonferroniSum_of_even` (`Fourier/Bonferroni.lean`).
-/

namespace DembowskiOstrom

variable {p n : ℕ}

/-- `ℙ(P) = ℙ(Q)` for equivalent events. -/
theorem FinDist.prob_congr {α : Type*} (X : FinDist α) {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    X.prob P = X.prob Q := by
  have : P = Q := funext fun a => propext (h a)
  rw [this]

/-- **Bonferroni inequality for probabilities** (write-up: proof of `prop:digits`(c), first
inequality of `eq:bonferroni` applied to the values of the indicator variables `v_i` and
integrated).  For events `E_i`, `i ∈ G`, and odd `ν`:
`∑_{j=0}^{ν} (-1)^j ∑_{J ⊆ G, |J| = j} ℙ(E_i for all i ∈ J) ≤ ℙ(no E_i, i ∈ G)`. -/
theorem FinDist.sum_neg_one_pow_mul_sum_prob_le {α ι : Type*} [DecidableEq ι] (X : FinDist α)
    (G : Finset ι) (E : ι → α → Prop) {ν : ℕ} (hν : Odd ν) :
    ∑ j ∈ Finset.range (ν + 1), (-1 : ℝ) ^ j *
        ∑ J ∈ G.powersetCard j, X.prob (fun a => ∀ i ∈ J, E i a) ≤
      X.prob (fun a => ∀ i ∈ G, ¬ E i a) := by
  classical
  set v : ι → α → ℝ := fun i a => if E i a then 1 else 0 with hv
  have hv01 : ∀ i a, 0 ≤ v i a ∧ v i a ≤ 1 := fun i a => by
    simp only [hv]; split_ifs <;> norm_num
  have hJ : ∀ J : Finset ι, X.prob (fun a => ∀ i ∈ J, E i a) =
      X.expect (fun a => ∏ l ∈ J, v l a) := by
    intro J
    unfold FinDist.prob
    congr 1
    funext a
    by_cases h : ∀ i ∈ J, E i a
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun i hi => ite_eq_left (h i hi)).symm
    · rw [ite_eq_right h]
      simp only [not_forall] at h
      obtain ⟨i, hi, hni⟩ := h
      exact (Finset.prod_eq_zero hi (ite_eq_right hni)).symm
  have hG : X.prob (fun a => ∀ i ∈ G, ¬ E i a) = X.expect (fun a => ∏ l ∈ G, (1 - v l a)) := by
    unfold FinDist.prob
    congr 1
    funext a
    by_cases h : ∀ i ∈ G, ¬ E i a
    · rw [ite_eq_left h]
      refine (Finset.prod_eq_one fun i hi => ?_).symm
      rw [show v i a = 0 from ite_eq_right (h i hi), sub_zero]
    · rw [ite_eq_right h]
      simp only [not_forall, not_not] at h
      obtain ⟨i, hi, hEi⟩ := h
      refine (Finset.prod_eq_zero hi ?_).symm
      rw [show v i a = 1 from ite_eq_left hEi, sub_self]
  rw [hG]
  simp_rw [hJ]
  have hlin : ∑ j ∈ Finset.range (ν + 1), (-1 : ℝ) ^ j *
      ∑ J ∈ G.powersetCard j, X.expect (fun a => ∏ l ∈ J, v l a) =
      X.expect (fun a => bonferroniSum G (fun i => v i a) ν) := by
    unfold bonferroniSum
    rw [FinDist.expect_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FinDist.expect_const_mul, FinDist.expect_sum]
  rw [hlin]
  exact FinDist.expect_mono X fun a _ =>
    bonferroniSum_le_prod_of_odd G _ (fun l _ => hv01 l a) hν

/-- `σ_j` for a constant family: `∑_{J ⊆ I, |J| = j} ∏_{l ∈ J} v = C(|I|, j) v^j`. -/
theorem sum_powersetCard_prod_const {α : Type*} (I : Finset α) (v : ℝ) (j : ℕ) :
    ∑ J ∈ I.powersetCard j, ∏ _l ∈ J, v = (I.card.choose j : ℝ) * v ^ j := by
  rw [Finset.sum_congr rfl fun J hJ => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Truncated binomial expansion of `(1 - 3/p)^{k'}`** (write-up: proof of
`prop:digits`(c), second inequality of `eq:bonferroni` with `v_l = 3/p` on a set of `k'`
elements, and `C(k', ν+1) ≤ (2p)^{ν+1}/(ν+1)!`).  For `k' ≤ 2p` and odd `ν`:
`∑_{j=0}^{ν} (-1)^j C(k', j) (3/p)^j ≥ (1 - 3/p)^{2p} - 6^{ν+1}/(ν+1)!`. -/
theorem sub_le_sum_neg_one_pow_mul_choose (hp : 4 ≤ p) {k' ν : ℕ} (hk' : k' ≤ 2 * p)
    (hν : Odd ν) :
    (1 - 3 / (p : ℝ)) ^ (2 * p) - 6 ^ (ν + 1) / ((ν + 1).factorial : ℝ) ≤
      ∑ j ∈ Finset.range (ν + 1), (-1 : ℝ) ^ j * (k'.choose j : ℝ) * (3 / (p : ℝ)) ^ j := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hv0 : (0 : ℝ) ≤ 3 / p := by positivity
  have hv1 : (3 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hB := prod_le_bonferroniSum_of_even (Finset.range k') (fun _ => (3 : ℝ) / p)
    (fun _ _ => ⟨hv0, hv1⟩) (r := ν + 1) (by rcases hν with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩)
  unfold bonferroniSum at hB
  simp only [sum_powersetCard_prod_const, Finset.card_range] at hB
  rw [Finset.prod_const, Finset.card_range] at hB
  rw [Finset.sum_range_succ] at hB
  have hodd : (-1 : ℝ) ^ (ν + 1) = 1 := by
    rcases hν with ⟨m, rfl⟩
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
  rw [hodd, one_mul] at hB
  -- `(1 - 3/p)^{k'} ≥ (1 - 3/p)^{2p}`
  have h1 : (1 - 3 / (p : ℝ)) ^ (2 * p) ≤ (1 - 3 / (p : ℝ)) ^ k' :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hk'
  -- `C(k', ν+1) (3/p)^{ν+1} ≤ 6^{ν+1}/(ν+1)!`
  have h2 : (k'.choose (ν + 1) : ℝ) * (3 / (p : ℝ)) ^ (ν + 1) ≤
      6 ^ (ν + 1) / ((ν + 1).factorial : ℝ) := by
    have hc : (k'.choose (ν + 1) : ℝ) ≤ (k' : ℝ) ^ (ν + 1) / ((ν + 1).factorial : ℝ) :=
      Nat.choose_le_pow_div (ν + 1) k'
    have hk2 : (k' : ℝ) ≤ 2 * p := by exact_mod_cast hk'
    have hf : (0 : ℝ) < ((ν + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc (k'.choose (ν + 1) : ℝ) * (3 / (p : ℝ)) ^ (ν + 1)
        ≤ (k' : ℝ) ^ (ν + 1) / ((ν + 1).factorial : ℝ) * (3 / (p : ℝ)) ^ (ν + 1) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (2 * p : ℝ) ^ (ν + 1) / ((ν + 1).factorial : ℝ) * (3 / (p : ℝ)) ^ (ν + 1) := by
          gcongr
      _ = 6 ^ (ν + 1) / ((ν + 1).factorial : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]
          congr 2
          field_simp
          ring
  have h3 : ∑ j ∈ Finset.range (ν + 1), (-1 : ℝ) ^ j * ((k'.choose j : ℝ) * (3 / (p : ℝ)) ^ j) =
      ∑ j ∈ Finset.range (ν + 1), (-1 : ℝ) ^ j * (k'.choose j : ℝ) * (3 / (p : ℝ)) ^ j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h3] at hB
  linarith

/-- `∑_{j=1}^{ν} C(k', j) ≤ (k'+1)^ν` (write-up: proof of `prop:digits`(c)). -/
theorem sum_choose_le_add_one_pow (k' ν : ℕ) :
    ∑ j ∈ Finset.range (ν + 1), (if j = 0 then 0 else k'.choose j) ≤ (k' + 1) ^ ν := by
  rw [add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  split_ifs with h0
  · positivity
  · rw [one_pow, mul_one]
    have h1 := Nat.choose_le_pow k' j
    have h2 : 1 ≤ ν.choose j := Nat.choose_pos (by rw [Finset.mem_range] at hj; omega)
    nlinarith

namespace DigitsSetup

variable {α : Type*} (S : DigitsSetup p n α)

/-- `δ_j ≤ δ_ν` for `j ≤ ν` (write-up: proof of `prop:digits`(c), "because `M ≥ 1`"). -/
theorem δ_mono {j ν : ℕ} (hj : j ≤ ν) : S.δ j ≤ S.δ ν := by
  have hM : (1 : ℝ) ≤ S.M := le_trans (by norm_num) S.nine_le_M
  have hκ := S.κ_nonneg
  have hr : (0 : ℝ) < (S.r : ℝ) + 1 := by positivity
  unfold δ
  have hjR : (j : ℝ) ≤ ν := by exact_mod_cast hj
  have hp1 : S.M ^ (j - 1) ≤ S.M ^ (ν - 1) := pow_le_pow_right₀ hM (by omega)
  have hp2 : S.M ^ j ≤ S.M ^ ν := pow_le_pow_right₀ hM hj
  have hM0 : (0 : ℝ) ≤ S.M ^ (j - 1) := by positivity
  have hM0' : (0 : ℝ) ≤ S.M ^ j := by positivity
  have e1 : 4 * (j : ℝ) * S.M ^ (j - 1) ≤ 4 * ν * S.M ^ (ν - 1) := by
    have := mul_le_mul hjR hp1 hM0 (by positivity)
    linarith
  have e2 : (2 * (j : ℝ) + 1) * S.M ^ j * S.κ ≤ (2 * ν + 1) * S.M ^ ν * S.κ := by
    have := mul_le_mul (show 2 * (j : ℝ) + 1 ≤ 2 * ν + 1 by linarith) hp2 hM0' (by positivity)
    exact mul_le_mul_of_nonneg_right this hκ
  have e3 : 4 * (j : ℝ) * S.M ^ (j - 1) / ((S.r : ℝ) + 1) ≤
      4 * ν * S.M ^ (ν - 1) / ((S.r : ℝ) + 1) := div_le_div_of_nonneg_right e1 hr.le
  linarith

/-- `δ_ν ≥ 0`. -/
theorem δ_nonneg (ν : ℕ) : 0 ≤ S.δ ν := by
  have hM : (0 : ℝ) ≤ S.M := le_trans (by norm_num) S.nine_le_M
  have hκ := S.κ_nonneg
  unfold δ
  positivity

/-- **No large digit at up to `2p` places** (write-up: `prop:digits`(c)).
Let `ν` be odd with `1 ≤ ν ≤ k` and let `𝒢 ⊆ ℤ/nℤ` have at most `2p` elements.  Then
`ℙ(Y_i ≤ p - 4 for all i ∈ 𝒢) ≥ (1 - 3/p)^{2p} - 6^{ν+1}/(ν+1)! - (2p+1)^ν δ_ν`. -/
theorem prob_le_digits_ge [NeZero n] [NeZero (p ^ n - 1)] {ν : ℕ} (hν : Odd ν)
    (hνk : ν ≤ S.k) (G : Finset (ZMod n)) (hG : G.card ≤ 2 * p) :
    (1 - 3 / (p : ℝ)) ^ (2 * p) - 6 ^ (ν + 1) / ((ν + 1).factorial : ℝ) -
        (2 * (p : ℝ) + 1) ^ ν * S.δ ν ≤
      S.Xi.prob (fun X => ∀ i ∈ G, residueDigit p n (S.Y X) i ≤ p - 4) := by
  have hp : 4 ≤ p := by have := S.eleven_le; omega
  set E : ZMod n → α → Prop := fun i X => p - 3 ≤ residueDigit p n (S.Y X) i with hE
  rw [S.Xi.prob_congr (Q := fun X => ∀ i ∈ G, ¬ E i X) (fun X => by
    simp only [hE]; constructor <;> intro h i hi <;> have := h i hi <;> omega)]
  refine le_trans ?_ (FinDist.sum_neg_one_pow_mul_sum_prob_le S.Xi G E hν)
  set k' := G.card with hk'
  have hδ0 := S.δ_nonneg ν
  -- termwise comparison
  have hterm : ∀ j ∈ Finset.range (ν + 1),
      (-1 : ℝ) ^ j * (k'.choose j : ℝ) * (3 / (p : ℝ)) ^ j -
        ((if j = 0 then 0 else k'.choose j : ℕ) : ℝ) * S.δ ν ≤
      (-1 : ℝ) ^ j * ∑ J ∈ G.powersetCard j, S.Xi.prob (fun a => ∀ i ∈ J, E i a) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiff : |∑ J ∈ G.powersetCard j, S.Xi.prob (fun a => ∀ i ∈ J, E i a) -
        (k'.choose j : ℝ) * (3 / (p : ℝ)) ^ j| ≤
        ((if j = 0 then 0 else k'.choose j : ℕ) : ℝ) * S.δ ν := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          mul_one, ↓reduceIte, Nat.cast_zero, zero_mul]
        unfold FinDist.prob
        simp [FinDist.expect_const]
      · rw [ite_eq_right (by omega)]
        rw [← sum_powersetCard_prod_const G ((3 : ℝ) / p) j, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ J ∈ G.powersetCard j, |S.Xi.prob (fun a => ∀ i ∈ J, E i a) -
            ∏ _l ∈ J, (3 : ℝ) / p| ≤ S.δ ν := by
          intro J hJ
          obtain ⟨hJG, hJc⟩ := Finset.mem_powersetCard.mp hJ
          rw [Finset.prod_const]
          have h1 := S.abs_prob_top_digits_sub_le J (by omega) (by omega)
          rw [hJc] at h1 ⊢
          exact h1.trans (S.δ_mono (by omega))
        refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [abs_le] at hdiff
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith [hdiff.1, hdiff.2]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have hB := sub_le_sum_neg_one_pow_mul_choose hp hG hν
  have hC : (∑ j ∈ Finset.range (ν + 1), ((if j = 0 then 0 else k'.choose j : ℕ) : ℝ)) ≤
      (2 * (p : ℝ) + 1) ^ ν := by
    have h1 := sum_choose_le_add_one_pow k' ν
    have h2 : ((k' + 1) ^ ν : ℕ) ≤ (2 * p + 1) ^ ν := Nat.pow_le_pow_left (by omega) ν
    have h3 : ((∑ j ∈ Finset.range (ν + 1), (if j = 0 then 0 else k'.choose j) : ℕ) : ℝ) ≤
        ((2 * p + 1) ^ ν : ℕ) := by exact_mod_cast h1.trans h2
    push_cast at h3 ⊢
    exact h3
  have hCδ := mul_le_mul_of_nonneg_right hC hδ0
  linarith

end DigitsSetup

end DembowskiOstrom
