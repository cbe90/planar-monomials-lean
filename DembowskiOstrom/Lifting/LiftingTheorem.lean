module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DembowskiOstrom.Lifting.GeneralForm
public import DembowskiOstrom.Lifting.MultGraphDatum
public import DembowskiOstrom.Lifting.CirculantInvertible
public import DembowskiOstrom.Lifting.Cancellation

@[expose] public section

/-!
# The lifting theorem and the cancellation lemma

Write-up: `overview.tex` `thm:lifting`, `cor:fixed`, `lem:cancellation` (statements);
`lifting.tex` Sections "Proof of the lifting theorem" and "Proof of the
cancellation lemma" (proofs, from `thm:general` and `prop:graph`).
-/

namespace DembowskiOstrom

/-- **Lifting theorem** (write-up: `thm:lifting`).  For every `r ≥ 1`
there is `p(r)` such that: if `p ≥ p(r)` is prime, `n = r h` with `h ≥ 1`, and
`d ∈ ℤ/N_nℤ` is an admissible exponent whose image in `ℤ/N_hℤ` is a DO exponent,
then `d` is a DO exponent. -/
theorem lifting_theorem (r : ℕ) (hr : 1 ≤ r) :
    ∃ pr : ℕ, ∀ p : ℕ, pr ≤ p → p.Prime → ∀ n h : ℕ, 0 < h → n = r * h →
      ∀ d : ZMod (p ^ n - 1), IsAdmissible p n d →
        IsDOExponent p h (reduceExponent p n h d) → IsDOExponent p n d := by
  obtain ⟨pr, M, ε, h5, -, hε, H⟩ := lifting_general r hr
  refine ⟨pr, fun p hp hprime n h hh hn d hd hDO => ?_⟩
  have hp5 : 5 ≤ p := h5.trans hp
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have : NeZero n := ⟨by subst hn; exact (Nat.mul_pos (by omega) hh).ne'⟩
  have hD := (isLiftingDatum_multGraph hprime hodd hn d hd hDO).mono hε.le
  obtain ⟨⟨c, hc⟩, hb⟩ := H p (ZMod n) 1 (multGraphSubgroup p n d) hp hD
  have hU : multGraph p n d = circulantGraph p 1 c := by
    rw [← coe_multGraphSubgroup hprime.two_le d]
    exact hc.2.2.1
  have hdrep := (eq_sum_iff_multGraph_eq hprime.two_le d c).2 hU
  have hinj := injective_circulant_of_satisfiesA2 hprime hp5 hd.a2 c hdrep
  obtain ⟨i, j, hij⟩ := hb (Or.inr (Or.inr ⟨c, hc, hinj⟩))
  rw [coe_multGraphSubgroup hprime.two_le d] at hij
  exact (isDOExponent_iff_exists_multGraph_eq hprime.two_le d).2 ⟨i, j, hij⟩

/-- **Fixed degree** (write-up: `cor:fixed`, first assertion).  For each `n ≥ 1` and
all large primes `p`, every admissible exponent in `ℤ/N_nℤ` is a DO exponent.
(Not needed for the main theorem; it is the case `h = 1`, `r = n` of
`lifting_theorem`.) -/
theorem isDOExponent_of_isAdmissible_of_fixed_degree (n : ℕ) (hn : 1 ≤ n) :
    ∃ pn : ℕ, ∀ p : ℕ, pn ≤ p → p.Prime →
      ∀ d : ZMod (p ^ n - 1), IsAdmissible p n d → IsDOExponent p n d := by
  obtain ⟨pr, H⟩ := lifting_theorem n hn
  refine ⟨max pr 3, fun p hp hprime d hd => ?_⟩
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  exact H p (le_of_max_le_left hp) hprime n 1 Nat.one_pos (Nat.mul_one n).symm d hd
    (isDOExponent_reduceExponent_one hprime hodd d hd)

/-- **Choice of `k` in the cancellation lemma** (write-up: proof of `lem:cancellation`):
if `1 ≤ c ≤ p^{η n - 1}` with `p ≥ 2`, `η > 0` and `n ≥ 1`, then `k = ⌈log_p c⌉` satisfies
`k < η n`. -/
theorem clog_lt_of_le_rpow {p c n : ℕ} (hp : 2 ≤ p) {η : ℝ} (hη : 0 < η) (hn : 1 ≤ n)
    (hc : (c : ℝ) ≤ (p : ℝ) ^ (η * n - 1)) : (Nat.clog p c : ℝ) < η * n := by
  have hηn : 0 < η * n := mul_pos hη (by exact_mod_cast hn)
  rcases Nat.eq_zero_or_pos (Nat.clog p c) with hk | hk
  · rw [hk, Nat.cast_zero]; exact hηn
  have hlt : p ^ (Nat.clog p c - 1) < c := Nat.pow_lt_of_lt_clog (by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (p : ℝ) ^ (((Nat.clog p c - 1 : ℕ) : ℝ)) < (p : ℝ) ^ (η * n - 1) := by
    rw [Real.rpow_natCast]
    exact lt_of_lt_of_le (by exact_mod_cast hlt) hc
  rw [Real.rpow_lt_rpow_left_iff hp1, Nat.cast_sub (by omega), Nat.cast_one] at h2
  linarith

/-- **Cancellation lemma** (write-up: `lem:cancellation`).  There are
absolute constants `η > 0` and `p₀` such that: if `p ≥ p₀` is prime, `n ≥ 1`,
`d ∈ ℤ/N_nℤ` is admissible, `Q ∈ ℤ/N_nℤ` is a DO exponent, and `c (d - Q) = 0` for
an integer `1 ≤ c ≤ p^{η n - 1}`, then `d = Q`. -/
theorem cancellation_lemma :
    ∃ (η : ℝ) (p₀ : ℕ), 0 < η ∧ ∀ p : ℕ, p₀ ≤ p → p.Prime → ∀ n : ℕ, 1 ≤ n →
      ∀ d Q : ZMod (p ^ n - 1), IsAdmissible p n d → IsDOExponent p n Q →
        ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ (p : ℝ) ^ (η * n - 1) →
          (c : ZMod (p ^ n - 1)) * (d - Q) = 0 → d = Q := by
  obtain ⟨pr, M, ε, h5, -, hε, H⟩ := lifting_general 1 le_rfl
  refine ⟨min (ε / 3) (1 / 2), pr, lt_min (by positivity) (by norm_num),
    fun p hp hprime n hn d Q hd hQ c hc hcp hcd => ?_⟩
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have : NeZero n := ⟨by omega⟩
  set η := min (ε / 3) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  set k := Nat.clog p c with hkdef
  have hk : (k : ℝ) < η * n := clog_lt_of_le_rpow hprime.two_le hη0 hn hcp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : k < n := by
    have : η * n ≤ (1 / 2) * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hnpos.le
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  have hck : c ≤ p ^ k := Nat.le_pow_clog hprime.one_lt c
  have hdef : (3 * k / n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hnpos]
    have : η * n ≤ (ε / 3) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le
    linarith
  have hD := (isLiftingDatum_cancellationGroup hprime hodd hd hQ hc hck hkn hcd).mono hdef
  obtain ⟨-, hb⟩ := H p (ZMod n) 1 (cancellationGroup p n d Q) hp hD
  obtain ⟨i, j, hij⟩ := hb (Or.inl rfl)
  exact eq_of_cancellationGroup_eq_twoShiftGraph hprime hij

end DembowskiOstrom
