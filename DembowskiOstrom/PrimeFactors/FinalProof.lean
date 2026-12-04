module

public import DembowskiOstrom.PrimeFactors.LargeE
public import DembowskiOstrom.PrimeFactors.DigitsBonferroni
public import DembowskiOstrom.PrimeFactors.Periodic
public import DembowskiOstrom.PrimeFactors.FinalAsymptotics
public import DembowskiOstrom.Sparse.RandomInput
public import DembowskiOstrom.Overview.DigitSums

@[expose] public section

/-!
# Proof of `prop:primefactors`: a minimal counterexample with a small prime factor

Write-up: `primefactors.tex`, Section "Proof of Proposition `prop:primefactors`", the proof
of `prop:primefactors`, split into:

* "The random element": `lem:randominput` with `τ = p`, `α = p^{-3/2}` and the bound
  `eq:Elarge` give a random element `Ξ` with `eq:inputmean` such that `Y = dΞ(p)` satisfies
  `eq:kappa` with `k = 19`, `r = p^{21}`, `κ = exp(-p^{17}/64)`;
* "The elements with periodic digits": `lem:periodic`, applied to the values of `Ξ` and
  integrated, gives `eq:expectation`;
* "The contradiction": for every large prime `p` and every minimal counterexample `(n, d)` at
  `p` such that `n` has a prime factor `q ≤ p`, the inequality `eq:finalineq` holds in the
  form `(1 - 3/p)^{2p} - 6^{20}/20! ≤ finalBound p`.

The final deduction (`eq:finalineq` fails for large `p`, `exists_finalBound_lt`) is the
proof of `lt_of_mem_primeFactors_of_isMinimalCounterexample` in
`PrimeFactors/PrimeFactors.lean`.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- **The random element** (write-up: proof of `prop:primefactors`, "The random element").
Let `p ≥ 11` and suppose `E_p(dA(p)) > p^{19}` for all `A ∈ ℛ_n^*(19, p^{21})` (`eq:Elarge`).
The random element `Ξ` of `lem:randominput` for `τ = p` and `α = p^{-3/2}` is supported in
`ℛ_n^+`, satisfies `𝔼‖Ξ‖₁ ≤ 2 p^{-3/2} n(p-1)` (`eq:inputmean`), and
`|𝔼 e(A(p) dΞ(p)/N)| ≤ exp(-p^{17}/64)` for all `A ∈ ℛ_n^*(19, p^{21})`. -/
theorem exists_randomInput_of_lt_energy [NeZero n] (hp : 11 ≤ p) {d : ZMod (p ^ n - 1)}
    (hE : ∀ A ∈ classRStar p n 19 (p ^ 21), (p : ℝ) ^ 19 < energy p n p (d * evalAtP p n A)) :
    ∃ Ξ : FinDist (CyclicPoly n), (∀ X ∈ Ξ.supp, X.IsNonneg) ∧
      Ξ.expect (fun X => (l1Norm X : ℝ)) ≤
        2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * ((p : ℝ) - 1)) ∧
      ∀ A ∈ classRStar p n 19 (p ^ 21),
        ‖Ξ.expect (fun X => circleExp (divN p n (evalAtP p n A * (d * evalAtP p n X))))‖ ≤
          finalKappa p := by
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hα1 : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
  obtain ⟨Ξ, hnn, hmean, hchar⟩ := exists_randomInput (n := n) (by omega : 2 ≤ p) d
    (τ := p) (α := (p : ℝ) ^ (-(3 / 2 : ℝ))) le_rfl (by positivity) hα1
  refine ⟨Ξ, hnn, ?_, fun A hA => ?_⟩
  · rw [Real.logb_self_eq_one (by linarith)] at hmean
    linarith
  · refine (hchar (evalAtP p n A)).trans ?_
    unfold finalKappa
    refine Real.exp_le_exp.mpr ?_
    have hE' := hE A hA
    have h1 : (p : ℝ) ^ 17 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ 19 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hp0]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have h2 : (p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ 19 ≤
        (p : ℝ) ^ (-(3 / 2 : ℝ)) * energy p n p (d * evalAtP p n A) :=
      mul_le_mul_of_nonneg_left hE'.le (by positivity)
    linarith

/-- **Integrated form of `lem:periodic`** (write-up: `eq:expectation` in proof of
`prop:primefactors`).  Let `p ≥ 5`, `n = q h`, `d` satisfy `eq:upper` with image `p^a + p^b`
in `ℤ/N_hℤ`, and let `Ξ` be a random element of a finite subset of `ℛ_n^+` with
`𝔼‖Ξ‖₁ ≤ 2 p^{-3/2} n(p-1)`.  With `Y = dΞ(p)` and `T_i` the indicator of the event
`Y_j ≤ p - 4` for all `j ∈ 𝒢_i`:
`n(p-1) 𝔼 ht(Y) + q ∑_{i ∈ ℤ/hℤ} ℙ(T_i = 1) ≤ n(p-1) (1/2 + 2 p^{-3/2})`. -/
theorem expect_height_add_sum_prob_le [NeZero n] (hp : 5 ≤ p) {q h : ℕ} [NeZero h]
    (hn : n = q * h) {d : ZMod (p ^ n - 1)} (hd : SatisfiesUpperBound p n d) {a b : ℕ}
    (hab : reduceExponent p n h d = (p : ZMod (p ^ h - 1)) ^ a + (p : ZMod (p ^ h - 1)) ^ b)
    (Ξ : FinDist (CyclicPoly n)) (hΞ : ∀ X ∈ Ξ.supp, X.IsNonneg)
    (hmean : Ξ.expect (fun X => (l1Norm X : ℝ)) ≤
      2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * ((p : ℝ) - 1))) :
    (n : ℝ) * ((p : ℝ) - 1) * Ξ.expect (fun X => height p n (d * evalAtP p n X)) +
        q * ∑ i : ZMod h, Ξ.prob (fun X => ∀ j ∈ periodicPlaces n h a b i,
          residueDigit p n (d * evalAtP p n X) j ≤ p - 4) ≤
      (n : ℝ) * ((p : ℝ) - 1) * (1 / 2 + 2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hK : ((n * (p - 1) : ℕ) : ℝ) = (n : ℝ) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hK0 : (0 : ℝ) < (n : ℝ) * ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  -- pointwise `lem:periodic`
  have hpt : ∀ X ∈ Ξ.supp, (digitSum p n (d * evalAtP p n X) : ℝ) +
      q * ∑ i : ZMod h, (periodicIndicator p n h a b (d * evalAtP p n X) i : ℝ) ≤
      (n : ℝ) * ((p : ℝ) - 1) / 2 + (l1Norm X : ℝ) := by
    intro X hX
    have h1 := two_mul_digitSum_add_le hp hn hd hab (hΞ X hX)
    have h2 : ((2 * digitSum p n (d * evalAtP p n X) +
        2 * q * ∑ i : ZMod h, periodicIndicator p n h a b (d * evalAtP p n X) i : ℕ) : ℝ) ≤
        ((n * (p - 1) + 2 * l1Norm X : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_add, hK] at h2
    push_cast at h2
    linarith
  have hht : ∀ X, (n : ℝ) * ((p : ℝ) - 1) * height p n (d * evalAtP p n X) =
      (digitSum p n (d * evalAtP p n X) : ℝ) := by
    intro X
    unfold height
    rw [hK]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hprob : ∀ i : ZMod h, Ξ.prob (fun X => ∀ j ∈ periodicPlaces n h a b i,
      residueDigit p n (d * evalAtP p n X) j ≤ p - 4) =
      Ξ.expect (fun X => (periodicIndicator p n h a b (d * evalAtP p n X) i : ℝ)) := by
    intro i
    unfold FinDist.prob periodicIndicator
    congr 1
    funext X
    by_cases hc : ∀ j ∈ periodicPlaces n h a b i, residueDigit p n (d * evalAtP p n X) j ≤ p - 4
    · rw [ite_eq_left hc, ite_eq_left hc, Nat.cast_one]
    · rw [ite_eq_right hc, ite_eq_right hc, Nat.cast_zero]
  calc (n : ℝ) * ((p : ℝ) - 1) * Ξ.expect (fun X => height p n (d * evalAtP p n X)) +
        q * ∑ i : ZMod h, Ξ.prob (fun X => ∀ j ∈ periodicPlaces n h a b i,
          residueDigit p n (d * evalAtP p n X) j ≤ p - 4)
      = Ξ.expect (fun X => (digitSum p n (d * evalAtP p n X) : ℝ) +
          q * ∑ i : ZMod h, (periodicIndicator p n h a b (d * evalAtP p n X) i : ℝ)) := by
        rw [FinDist.expect_add, FinDist.expect_const_mul, FinDist.expect_sum,
          ← FinDist.expect_const_mul]
        simp_rw [hht, hprob]
    _ ≤ Ξ.expect (fun X => (n : ℝ) * ((p : ℝ) - 1) / 2 + (l1Norm X : ℝ)) :=
        FinDist.expect_mono Ξ hpt
    _ = (n : ℝ) * ((p : ℝ) - 1) / 2 + Ξ.expect (fun X => (l1Norm X : ℝ)) := by
        rw [FinDist.expect_add, FinDist.expect_const]
    _ ≤ (n : ℝ) * ((p : ℝ) - 1) * (1 / 2 + 2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        linarith

/-- **`eq:finalineq` for a minimal counterexample with a small prime factor** (write-up:
proof of `prop:primefactors`, up to and including `eq:finalineq` and the bound for
`(2p+1)^{19} δ_{19}`).  There is `P` such that for every prime `p ≥ P`, every minimal
counterexample `(n, d)` at `p` and every prime factor `q ≤ p` of `n`:
`(1 - 3/p)^{2p} - 6^{20}/20! ≤ finalBound p`.  (Uses `prop:largeE` with `k = 19`,
`c = 21`, `lem:minimal` for `h = n/q`, `lem:periodic`, and `prop:digits`(a), (c) with
`ν = 19` for the random element `Y = dΞ(p)` of `exists_randomInput_of_lt_energy`.) -/
theorem le_finalBound_of_isMinimalCounterexample :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ (n : ℕ) (d : ZMod (p ^ n - 1)),
      IsMinimalCounterexample p n d → ∀ q ∈ n.primeFactors, q ≤ p →
      (1 - 3 / (p : ℝ)) ^ (2 * p) - (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) ≤ finalBound p := by
  obtain ⟨p₆, hp₆⟩ := lt_energy_of_isMinimalCounterexample 19 21 (by norm_num) (by norm_num)
  obtain ⟨p₆', hp₆'⟩ := pow_lt_of_isMinimalCounterexample 21 (by norm_num)
  refine ⟨max (max p₆ p₆') 11, fun p hp hpp n d hd q hq hqp => ?_⟩
  have hp11 : 11 ≤ p := le_trans (le_max_right _ _) hp
  have hnpos : 0 < n := hd.1.1
  have : NeZero n := ⟨hnpos.ne'⟩
  have hp19 : p ^ 19 < n := hp₆' p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp)
    hpp n d hd
  have hE := hp₆ p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp) hpp n d hd
  -- the random element
  obtain ⟨Ξ, hnn, hmean, hchar⟩ := exists_randomInput_of_lt_energy hp11 hE
  -- `N > p^{21}`
  have h22 : 22 ≤ n := by
    have : 11 ^ 19 ≤ p ^ 19 := Nat.pow_le_pow_left hp11 19
    have : 22 ≤ 11 ^ 19 := by norm_num
    omega
  have hN1 : p ^ 21 < p ^ n - 1 := by
    have h1 : p ^ 22 ≤ p ^ n := Nat.pow_le_pow_right (by omega) h22
    have h2 : p ^ 22 = p * p ^ 21 := by ring
    have h3 : 1 ≤ p ^ 21 := Nat.one_le_pow _ _ (by omega)
    have h4 : 11 * p ^ 21 ≤ p * p ^ 21 := Nat.mul_le_mul_right _ hp11
    omega
  have : NeZero (p ^ n - 1) := ⟨by omega⟩
  -- the setup of `prop:digits`
  obtain ⟨S, hSk, hSr, hSκ, hSXi, hSY⟩ : ∃ S : DigitsSetup p n (CyclicPoly n), S.k = 19 ∧
      S.r = p ^ 21 ∧ S.κ = finalKappa p ∧ S.Xi = Ξ ∧ S.Y = fun X => d * evalAtP p n X :=
    ⟨⟨19, p ^ 21, finalKappa p, Ξ, fun X => d * evalAtP p n X, hp11, by norm_num,
      Nat.one_le_pow _ _ (by omega), hN1, (Real.exp_pos _).le, fun A hA => hchar A hA⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  -- `h = n/q` and `lem:minimal`
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  set h := n / q with hhdef
  have hn : n = q * h := (Nat.mul_div_cancel' hqdvd).symm
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hnpos hqdvd) hqprime.pos
  have : NeZero h := ⟨hhpos.ne'⟩
  have hhlt : h < n := Nat.div_lt_self hnpos hqprime.one_lt
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  obtain ⟨a, b, -, -, hab⟩ :=
    hd.isDOExponent_reduceExponent hpp hodd hhpos (Nat.div_dvd_of_dvd hqdvd) hhlt
  have hupper : SatisfiesUpperBound p n d :=
    (satisfiesA3_iff_satisfiesUpperBound (by omega) hodd hnpos hd.1.2.1.a2).mp hd.1.2.1.a3
  have hexp := expect_height_add_sum_prob_le (by omega) hn hupper hab Ξ hnn hmean
  -- `prop:digits`(a)
  have hM : S.M = finalM p := by
    unfold DigitsSetup.M finalM
    rw [hSr]
    push_cast
    rw [Real.log_pow]
    ring
  have hH := S.expect_height_ge
  rw [hM, hSr, hSκ, hSXi, hSY] at hH
  push_cast at hH
  -- `prop:digits`(c), summed over `i`
  have hT : ∀ i : ZMod h, (1 - 3 / (p : ℝ)) ^ (2 * p) - 6 ^ (19 + 1) / ((19 + 1).factorial : ℝ) -
      (2 * (p : ℝ) + 1) ^ 19 * S.δ 19 ≤
      S.Xi.prob (fun X => ∀ j ∈ periodicPlaces n h a b i, residueDigit p n (S.Y X) j ≤ p - 4) :=
    fun i => S.prob_le_digits_ge (by decide : Odd 19) (by rw [hSk])
      (periodicPlaces n h a b i) ((card_periodicPlaces_le hn a b i).trans (by omega))
  have hTsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod h))) => hT i
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hSXi, hSY] at hTsum
  have hδ : S.δ 19 = 76 * finalM p ^ 18 / ((p : ℝ) ^ 21 + 1) +
      39 * finalM p ^ 19 * finalKappa p + 1 / ((p ^ n - 1 : ℕ) : ℝ) := by
    unfold DigitsSetup.δ
    rw [hM, hSr, hSκ]
    push_cast
    norm_num
  rw [hδ] at hTsum
  have hNR : (p : ℝ) ^ 21 < ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hN1
  exact le_finalBound_of_expectation hp11 hn hqprime.one_lt.le hhpos hNR hexp hH
    (by simpa using hTsum)

end DembowskiOstrom
