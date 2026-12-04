module

public import DembowskiOstrom.Basic.CyclicPoly
public import DembowskiOstrom.Basic.Arith
public import DembowskiOstrom.Criterion.Setup
public import DembowskiOstrom.Criterion.LiftingConstants
public import DembowskiOstrom.Lifting.LiftingTheorem
public import DembowskiOstrom.Overview.DigitSums

@[expose] public section

/-!
# A criterion for DO exponents

Write-up: `overview.tex` `thm:criterion` (statement); `strip.tex` and
`criterion.tex` (proof; the theorem is deduced in `criterion.tex` from
`prop:stripcriterion`, `prop:count`, `prop:primitive` and `lem:cancellation`).

Formalisation notes.
* The write-up's `n = h m` is a hypothesis `n = h * m`.
* The DO representations in hypothesis (iii) are given as functions
  `a b : ℕ → ℕ` (only their values at the primes `ℓ ∣ m` matter); natural numbers
  are used as representatives of the classes `a_ℓ, b_ℓ ∈ ℤ/(n/ℓ)ℤ`.  Their residues
  modulo `h` are well defined because `h ∣ n/ℓ`.
* `W` is any upper bound for `|[e a]_h|` over the set `𝔐`; the write-up takes the
  maximum, which is equivalent because the conclusion is monotone in `W`.
* `J = 3 + ⌈log_p(2 + m + ‖A‖₁ + ‖B‖₁ + 3 ω(m))⌉ = 3 + Nat.clog p (…)`.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- The integer `J` of `thm:criterion`. -/
noncomputable def criterionJ (p m : ℕ) {n : ℕ} (A B : CyclicPoly n) : ℕ :=
  3 + Nat.clog p (2 + m + l1Norm A + l1Norm B + 3 * numPrimeFactors m)

/-- **Criterion for DO exponents** (write-up: `thm:criterion`).
There are absolute constants `ε₀ > 0` and `p₂` with the following property.  Let
`p ≥ p₂` be prime, `n = h m` with `gcd(h, m) = 1`, `d ∈ ℤ/N_nℤ` admissible and
`(A, B)` a relation for `d` with `A(p) ≠ 0`.  If `m > 1` assume (i) `gcd(m, 6p) = 1`,
(ii) `A` has fewer than `P⁻(m)` terms, (iii) the image of `d` in `ℤ/N_mℤ` is a DO
exponent and for every prime `ℓ ∣ m` the image of `d` in `ℤ/N_{n/ℓ}ℤ` is
`p^{a_ℓ} + p^{b_ℓ}`.  Let `e ≥ 1` be prime to `h`, and let `W` bound `|[e a]_h|` for
all `a` in `supp A ∪ supp B` and (if `m > 1`) all `a_ℓ, b_ℓ`.  If
`2W + eJ + 2 ≤ ε₀ h`, then `d` is a DO exponent. -/
theorem criterion :
    ∃ (ε₀ : ℝ) (p₂ : ℕ), 0 < ε₀ ∧ ∀ p : ℕ, p₂ ≤ p → p.Prime →
      ∀ n h m : ℕ, 0 < h → 0 < m → n = h * m → Nat.Coprime h m →
      ∀ d : ZMod (p ^ n - 1), IsAdmissible p n d →
      ∀ A B : CyclicPoly n, IsRelation p n d A B → evalAtP p n A ≠ 0 →
      ∀ a b : ℕ → ℕ,
        (1 < m →
          Nat.Coprime m (6 * p) ∧ numTerms A < m.minFac ∧
          IsDOExponent p m (reduceExponent p n m d) ∧
          ∀ ℓ ∈ m.primeFactors,
            reduceExponent p n (n / ℓ) d =
              (p : ZMod (p ^ (n / ℓ) - 1)) ^ a ℓ + (p : ZMod (p ^ (n / ℓ) - 1)) ^ b ℓ) →
      ∀ e W : ℕ, 1 ≤ e → Nat.Coprime e h →
        (∀ x ∈ supp A ∪ supp B, |centredResidue h (e * x.val)| ≤ W) →
        (1 < m → ∀ ℓ ∈ m.primeFactors,
          |centredResidue h (e * a ℓ)| ≤ W ∧ |centredResidue h (e * b ℓ)| ≤ W) →
        ((2 * W + e * criterionJ p m A B + 2 : ℕ) : ℝ) ≤ ε₀ * h →
        IsDOExponent p n d := by
  obtain ⟨pr, ε, hpr5, hε, hconst⟩ := exists_hasOddLiftingConstants 3 (by norm_num)
  obtain ⟨η, p₀, hη, hcanc⟩ := cancellation_lemma
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / ε)
  refine ⟨min ε η / 2, max (max pr p₀) (K + 1), by positivity, ?_⟩
  intro p hp hprime n h m hh hm hn hhm d hd A B hrel hA a b hiii e W he heh hWAB hWab hcrit
  have hp_pr : pr ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp_p0 : p₀ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hpK : K + 1 ≤ p := le_trans (le_max_right _ _) hp
  have hp5 : 5 ≤ p := hpr5.trans hp_pr
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have hn0 : 0 < n := by rw [hn]; positivity
  -- (iii) for m = 1, and the facts `gcd(m, 6) = 1`, `p ∤ m`
  have hm6 : Nat.Coprime m 6 := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact Nat.Coprime.coprime_dvd_right (dvd_mul_right 6 p) (hiii h1).1
    · obtain rfl : m = 1 := by omega
      norm_num
  have hpm : ¬ p ∣ m := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · intro hpm
      have h6p := (hiii h1).1
      have := Nat.Coprime.coprime_dvd_left hpm h6p
      have hp1 : Nat.Coprime p p := Nat.Coprime.coprime_dvd_right (dvd_mul_left p 6) this
      exact hprime.one_lt.ne' (by simpa using hp1)
    · obtain rfl : m = 1 := by omega
      exact fun h => hprime.one_lt.ne' (Nat.dvd_one.mp h)
  have hDO : IsDOExponent p m (reduceExponent p n m d) := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact (hiii h1).2.2.1
    · obtain rfl : m = 1 := by omega
      exact isDOExponent_one_of_satisfiesA1 hd.a1
  have hterms : m = 1 ∨ numTerms A < m.minFac := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact Or.inr (hiii h1).2.1
    · exact Or.inl (by omega)
  have hab : ∀ ℓ ∈ m.primeFactors, reduceExponent p n (n / ℓ) d =
      (p : ZMod (p ^ (n / ℓ) - 1)) ^ a ℓ + (p : ZMod (p ^ (n / ℓ) - 1)) ^ b ℓ := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact (hiii h1).2.2.2
    · obtain rfl : m = 1 := by omega
      simp
  have hWab' : ∀ ℓ ∈ m.primeFactors,
      |centredResidue h (e * a ℓ)| ≤ W ∧ |centredResidue h (e * b ℓ)| ≤ W := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact hWab h1
    · obtain rfl : m = 1 := by omega
      simp
  -- the strip datum
  obtain ⟨α', γ, hb⟩ := exists_bezout_of_coprime heh hhm
  obtain ⟨S, rfl, rfl, rfl, hα⟩ : ∃ S : StripDatum n, S.m = m ∧ S.h = h ∧ S.e = e ∧
      (S.m : ℤ) ∣ S.α :=
    ⟨criterionDatum α' γ hh hm he hn hb, rfl, rfl, rfl,
      criterionDatum_m_dvd_alpha α' γ hh hm he hn hb⟩
  -- the DO triples
  obtain ⟨𝒯, τℓ, h𝒯, hτ, hcard, hrad, hb1⟩ :=
    S.exists_triples_of_criterion hα A B hDO a b hab hWAB hWab'
  have hH3 : S.LiftNonvanishing p A := fun ω hω hprim =>
    S.chi_liftPoly_ne_zero hprime hA hpm hterms hω hprim
  have hH : S.StripHyp p d A B 𝒯 τℓ W :=
    ⟨hprime, hodd, hd.satisfiesUpperBound (by omega) hodd hn0, hrel, h𝒯, hτ, hH3, hrad⟩
  -- the integer `J`
  have hJ3 : 3 ≤ criterionJ p S.m A B := by simp [criterionJ]
  have hJpow : 2 + S.m + l1Norm A + l1Norm B + 3 * numPrimeFactors S.m ≤
      p ^ (criterionJ p S.m A B - 3) := by
    simp only [criterionJ, Nat.add_sub_cancel_left]
    exact Nat.le_pow_clog (by omega) _
  have hX : l1Norm A + l1Norm B + 3 * 𝒯.card ≤ p ^ (criterionJ p S.m A B - 3) := by
    have := S.m_pos
    omega
  have hp3 : 2 * ((p : ℝ) ^ 3)⁻¹ ≤ ε := by
    have hK' : (2 : ℝ) / ε ≤ K := hK
    have hpK' : (K : ℝ) + 1 ≤ p := by exact_mod_cast hpK
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have hpp : (p : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_right₀ hp1 (by norm_num)
    have h2 : 2 / ε < (p : ℝ) ^ 3 := by linarith
    have hp3pos : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
    rw [div_lt_iff₀ hε] at h2
    rw [← div_eq_mul_inv, div_le_iff₀ hp3pos]
    linarith
  have hc : ∃ J : ℕ, 1 ≤ J ∧ S.stripDefect p A B 𝒯 W J ≤ ε :=
    ⟨criterionJ p S.m A B, by omega,
      S.stripDefect_le_of_criterion (ε₀ := min ε η / 2) (by omega) (by linarith [min_le_left ε η]) hp3 hJ3 hX hcrit⟩
  -- the strip criterion
  obtain ⟨hc0, hcbound, i, j, hij⟩ := S.stripCriterion hH hconst hm6 hp_pr hb1 hc
  have hcle := abs_le_rpow_of_criterion (by omega) S.m_pos S.e_pos hJ3 S.n_eq
    (L := l1Norm A) (ε₀ := min ε η / 2) (η := η) (by omega) (by omega) (by linarith [min_le_right ε η]) hcrit hcbound
  -- the cancellation lemma
  have : NeZero n := ⟨by omega⟩
  have hQ := isDOExponent_pow_val_add_pow_val (p := p) i j
  have hdQ := hcanc p hp_p0 hprime n (by omega) d _ hd hQ (S.countConst p A W).natAbs
    (Int.natAbs_pos.mpr hc0) ?_ ?_
  · rw [hdQ]; exact hQ
  · rw [Nat.cast_natAbs, Int.cast_abs]; exact hcle
  · rw [← sub_sub, ← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice (S.countConst p A W) with h' | h'
    · rw [h']; exact hij
    · rw [h', Int.cast_neg, neg_mul, hij, neg_zero]

end DembowskiOstrom
