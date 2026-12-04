module

public import Mathlib.Algebra.Order.Floor.Semiring
public import DembowskiOstrom.Criterion.Compare
public import DembowskiOstrom.Criterion.Setup
public import DembowskiOstrom.Criterion.LiftingConstants
public import DembowskiOstrom.Lifting.LiftingTheorem
public import DembowskiOstrom.SmallRadical.PeriodOne

@[expose] public section

/-!
# A criterion for strip data with common factors (`prop:twisted`)

Write-up: `smallradical.tex`, Section "A criterion for strip data with common factors"
(`sec:twisted`): `prop:twisted` and its proof.

Formalisation notes.

* The constants `p(3), ε(3)` of `thm:general` enter through `HasOddLiftingConstants 3 pr ε`
  (criterion.tex), the constants `η, p₀` of `lem:cancellation` through
  `HasCancellationConstants η p₀`.  `isTwistedThreshold_of_constants` is `prop:twisted` with
  `p₇ = max{p(3), p₀, ⌈1/ε(3)⌉, ⌈1/η⌉}`; `exists_isTwistedThreshold` packages it.
* `IsTwistedThreshold p₇` is the conclusion of `prop:twisted` for all primes `p ≥ p₇`; its
  hypotheses (everything except `p ≥ p₇`) are `S.TwistedHyp p d A B b b' n' W J₁`.
* The elements `Q_ℓ = X^{b_ℓ} + X^{b'_ℓ}` of (iii) are given by functions `b b' : ℕ → ℤ/nℤ`
  (only the values at primes `ℓ ∣ m` matter).  `S.twistedTriple b b' ℓ` is the DO triple
  `(n/ℓ, (0, m/ℓ), Q_ℓ)` and `S.twistedTriples b b'` the set `𝒯`.
* `W` is any upper bound of the radius, and `J₁` any integer with
  `p^{J₁} ≥ ‖A‖₁ + ‖B‖₁ + 3ω(m)` (the write-up takes the radius and the least such `J₁`; the
  hypothesis `eq:twistedhyp` is monotone in both).

Proof structure: `TwistedHyp.exists_periodOneHyp` (the conditions of `sec:periodone`),
`TwistedHyp.exists_twoShift` (condition (b) of `lem:tripling`, from `prop:periodone`),
`TwistedHyp.stripDefect_le` (condition (c)), `TwistedHyp.abs_le_rpow` (the bound
`|c| ≤ p^{η n - 1}`), then `stripCriterion` and the cancellation lemma.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- The constants `η, p₀` of `lem:cancellation` (the conclusion of `cancellation_lemma` for
given `η, p₀`). -/
def HasCancellationConstants (η : ℝ) (p₀ : ℕ) : Prop :=
  ∀ p : ℕ, p₀ ≤ p → p.Prime → ∀ n : ℕ, 1 ≤ n →
    ∀ d Q : ZMod (p ^ n - 1), IsAdmissible p n d → IsDOExponent p n Q →
      ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ (p : ℝ) ^ (η * n - 1) →
        (c : ZMod (p ^ n - 1)) * (d - Q) = 0 → d = Q

/-- The constants of `lem:cancellation` exist (from `cancellation_lemma`). -/
theorem exists_hasCancellationConstants :
    ∃ (η : ℝ) (p₀ : ℕ), 0 < η ∧ HasCancellationConstants η p₀ :=
  cancellation_lemma

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The DO triple `τ_ℓ = (n/ℓ, (0, m/ℓ), X^{b_ℓ} + X^{b'_ℓ})` (write-up: `prop:twisted`). -/
def twistedTriple (b b' : ℕ → ZMod n) (ℓ : ℕ) : DOTriple S.m n :=
  ⟨n / ℓ, ((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m)), b ℓ, b' ℓ⟩

/-- The set `𝒯 = {τ_ℓ : ℓ prime, ℓ ∣ m}` (write-up: `prop:twisted`). -/
noncomputable def twistedTriples (b b' : ℕ → ZMod n) : Finset (DOTriple S.m n) :=
  S.m.primeFactors.image (S.twistedTriple b b')

/-- The triples `τ_ℓ` belong to `𝒯` and have the shape required by (H2). -/
theorem hasPrimeTriples_twistedTriples (b b' : ℕ → ZMod n) :
    S.HasPrimeTriples (S.twistedTriples b b') (S.twistedTriple b b') :=
  fun _ hℓ => ⟨Finset.mem_image_of_mem _ hℓ, rfl, rfl⟩

/-- `|𝒯| ≤ ω(m)` (write-up: proof of `prop:twisted`, "`𝒯` has `ω(m)` elements"). -/
theorem card_twistedTriples_le (b b' : ℕ → ZMod n) :
    (S.twistedTriples b b').card ≤ numPrimeFactors S.m :=
  Finset.card_image_le

/-- **The hypotheses of `prop:twisted`** (all except `p ≥ p₇`): `p` is prime, `n ≥ 2`, every
admissible exponent in `ℤ/N_{n''}ℤ` with `1 ≤ n'' < n` is a DO exponent, `d` is admissible, and
(i) `1 < m < n`, `gcd(m, 6) = 1`, `gcd(γ, m) = 1`;
(ii) `(A, B)` is a relation for `d` and `A^*` does not vanish at any primitive pair;
(iii) for every prime `ℓ ∣ m` the images of `d` and `p^{b_ℓ} + p^{b'_ℓ}` in `ℤ/N_{n/ℓ}ℤ` agree;
(iv) `n'` is a positive divisor of `n` with `n' < n`;
moreover `W` bounds the radius of `(A, B)` and `𝒯`, `p^{J₁} ≥ ‖A‖₁ + ‖B‖₁ + 3ω(m)`, and
`eq:twistedhyp`: `n' ≥ 48 m p (m+2)` and `16 m p (2W + e(n' + J₁ + 1)) ≤ h`. -/
structure TwistedHyp (p : ℕ) (d : ZMod (p ^ n - 1)) (A B : CyclicPoly n) (b b' : ℕ → ZMod n)
    (n' W J₁ : ℕ) : Prop where
  prime : p.Prime
  two_le_n : 2 ≤ n
  minimal : ∀ n'' : ℕ, 0 < n'' → n'' < n → ∀ d'' : ZMod (p ^ n'' - 1),
    IsAdmissible p n'' d'' → IsDOExponent p n'' d''
  admissible : IsAdmissible p n d
  /-- (i) -/
  one_lt_m : 1 < S.m
  /-- (i) -/
  m_lt_n : S.m < n
  /-- (i) -/
  coprime_six : Nat.Coprime S.m 6
  /-- (i) -/
  coprime_gamma : IsCoprime S.γ (S.m : ℤ)
  /-- (ii) -/
  rel : IsRelation p n d A B
  /-- (ii) -/
  nonvanishing : S.LiftNonvanishing p A
  /-- (iii) -/
  image_eq : ∀ ℓ ∈ S.m.primeFactors, reduceExponent p n (n / ℓ) d =
    (p : ZMod (p ^ (n / ℓ) - 1)) ^ (b ℓ).val + (p : ZMod (p ^ (n / ℓ) - 1)) ^ (b' ℓ).val
  /-- (iv) -/
  n'_pos : 0 < n'
  /-- (iv) -/
  n'_dvd : n' ∣ n
  /-- (iv) -/
  n'_lt : n' < n
  radius_le : S.radius A B (S.twistedTriples b b') ≤ W
  J₁_spec : l1Norm A + l1Norm B + 3 * numPrimeFactors S.m ≤ p ^ J₁
  /-- `eq:twistedhyp`, first inequality -/
  n'_large : 48 * S.m * p * (S.m + 2) ≤ n'
  /-- `eq:twistedhyp`, second inequality -/
  h_large : 16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) ≤ S.h

variable {S} {p : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n} {b b' : ℕ → ZMod n}
  {n' W J₁ : ℕ}

/-- `ω(m) ≥ 1` and `|𝒯| ≤ ω(m)` give `‖A‖₁ + ‖B‖₁ + 3|𝒯| ≤ p^{J₁}` (write-up: proof of
`prop:twisted`, "the set `𝒯` has `ω(m)` elements"). -/
theorem TwistedHyp.l1Norm_add_card_le (hT : S.TwistedHyp p d A B b b' n' W J₁) :
    l1Norm A + l1Norm B + 3 * (S.twistedTriples b b').card ≤ p ^ J₁ := by
  have := S.card_twistedTriples_le b b'
  have := hT.J₁_spec
  omega

/-- `p` is odd (prime and `p ≥ 5`; write-up: proof of `prop:twisted`). -/
theorem odd_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Odd p :=
  hp.odd_of_ne_two (by omega)

/-- **The conditions of `sec:periodone`** (write-up: step "The conditions of Section
`sec:periodone`" in the proof of `prop:twisted`).  If `p ≥ 5`, then (H1)–(H3) and (P1)–(P4)
hold for `𝒯 = {τ_ℓ}`, with the DO representation `p^{i'} + p^{j'}` of the image of `d` in
`ℤ/N_{n'}ℤ` (admissible by `lem:restriction`, DO because `n' < n`).  Uses
`lem:DOtriples`(a) (`isDOTriple_of_dvd_m`). -/
theorem TwistedHyp.exists_periodOneHyp (hT : S.TwistedHyp p d A B b b' n' W J₁)
    (hp5 : 5 ≤ p) :
    ∃ i' j' : ZMod n', S.PeriodOneHyp p d A B (S.twistedTriples b b') (S.twistedTriple b b')
      W n' J₁ i' j' := by
  have hodd := odd_of_five_le hT.prime hp5
  have hn0 : 0 < n := by have := hT.two_le_n; omega
  -- (P3): the image of `d` modulo `N_{n'}` is a DO exponent
  have hadm' := hT.admissible.reduceExponent hT.prime hodd hT.n'_pos hT.n'_dvd hn0
  obtain ⟨i, j, hij, hj, hdo⟩ := hT.minimal n' hT.n'_pos hT.n'_lt _ hadm'
  have : NeZero n' := ⟨hT.n'_pos.ne'⟩
  refine ⟨(i : ZMod n'), (j : ZMod n'), ?_⟩
  have hoddm : Odd S.m := by
    have h := hT.coprime_six
    rw [Nat.odd_iff]
    by_contra h2
    have h2' : 2 ∣ S.m := by omega
    have := Nat.Coprime.coprime_dvd_left h2' h
    norm_num at this
  exact
    { prime := hT.prime
      odd := hodd
      upper := hT.admissible.satisfiesUpperBound (by omega) hodd hn0
      rel := hT.rel
      triples := by
        intro τ hτ
        obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hτ
        exact S.isDOTriple_of_dvd_m (Nat.prime_of_mem_primeFactors hℓ).pos
          (Nat.dvd_of_mem_primeFactors hℓ) (hT.image_eq ℓ hℓ)
      primeTriples := S.hasPrimeTriples_twistedTriples b b'
      nonvanishing := hT.nonvanishing
      radius_le := hT.radius_le
      five_le := hp5
      admissible := hT.admissible
      one_lt_m := hT.one_lt_m
      odd_m := hoddm
      coprime_gamma := hT.coprime_gamma
      n'_pos := hT.n'_pos
      n'_dvd := hT.n'_dvd
      image_eq := by
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hj]
        exact hdo
      J₁_spec := hT.l1Norm_add_card_le
      n'_large := hT.n'_large
      h_large := hT.h_large }

/-- **Condition (b) of `lem:tripling`** (write-up: step "The conditions of Section
`sec:periodone`" in the proof of `prop:twisted`).  If `p ≥ 5`, then `𝐔` contains
`(x, S^g x + S^{g'} x)` for all `x ∈ 𝐇_1`, where `g = (0, γ i₀)`, `g' = (0, γ j₀)` and
`p^{i₀} + p^{j₀}` is the DO representation of the admissible exponent `d_m` of
`prop:periodone` (a DO exponent because `m < n`). -/
theorem TwistedHyp.exists_twoShift (hT : S.TwistedHyp p d A B b b' n' W J₁) (hp5 : 5 ≤ p) :
    ∃ g g' : Strip S.m, ∀ x ∈ S.periodicConfigs p 1,
      (x, shift g x + shift g' x) ∈ S.groupU p A B (S.twistedTriples b b') := by
  obtain ⟨i', j', hP⟩ := hT.exists_periodOneHyp hp5
  obtain ⟨dm, hdm, hUT⟩ := hP.exists_UT_one_eq_psiGraph
  obtain ⟨i, j, hij, hj, hdo⟩ := hT.minimal S.m S.m_pos hT.m_lt_n dm hdm
  refine ⟨((0 : ℤ), (S.γ : ZMod S.m) * (i : ZMod S.m)),
    ((0 : ℤ), (S.γ : ZMod S.m) * (j : ZMod S.m)), fun x hx => ?_⟩
  apply mem_groupU_of_UT_one_eq_psiGraph (by omega) hT.coprime_gamma hUT _ hx
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj]
  exact hdo

/-- **Condition (c) of `lem:tripling`** (write-up: step "The conditions of `lem:tripling`" in
the proof of `prop:twisted`): with `J = J₁ + 2`, the defect is at most
`1/(16 m p) + 1/p² ≤ 1/p ≤ ε`. -/
theorem TwistedHyp.stripDefect_le (hT : S.TwistedHyp p d A B b b' n' W J₁) {ε : ℝ}
    (hε : 1 / (p : ℝ) ≤ ε) :
    S.stripDefect p A B (S.twistedTriples b b') W (J₁ + 2) ≤ ε := by
  have hp2 := hT.prime.two_le
  have hP0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hP2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.h_pos
  have hm : (1 : ℝ) ≤ S.m := by exact_mod_cast S.m_pos
  -- the first term
  have h1 : min 1 (((2 * W + S.e * (J₁ + 2 - 1) : ℕ) : ℝ) / (S.h : ℝ)) ≤ 1 / (16 * p) := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hh (by positivity), one_mul]
    have hl := hT.h_large
    have h2 : (16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) : ℕ) ≤ S.h := hl
    have h3 : (2 * W + S.e * (J₁ + 2 - 1)) * (16 * p) ≤ 16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) := by
      have : S.e * (J₁ + 2 - 1) ≤ S.e * (n' + J₁ + 1) := Nat.mul_le_mul_left _ (by omega)
      have hm1 : 1 ≤ S.m := S.m_pos
      calc (2 * W + S.e * (J₁ + 2 - 1)) * (16 * p) ≤ (2 * W + S.e * (n' + J₁ + 1)) * (16 * p) := by
            gcongr
        _ = 16 * 1 * p * (2 * W + S.e * (n' + J₁ + 1)) := by ring
        _ ≤ 16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast h3.trans h2
  -- the second term
  have h2 : ((l1Norm A + l1Norm B + 3 * (S.twistedTriples b b').card : ℕ) : ℝ) /
      (p : ℝ) ^ (J₁ + 2) ≤ 1 / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    have := hT.l1Norm_add_card_le
    have h' : ((l1Norm A + l1Norm B + 3 * (S.twistedTriples b b').card : ℕ) : ℝ) ≤
        (p : ℝ) ^ J₁ := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  unfold stripDefect
  have h3 : 1 / (16 * (p : ℝ)) + 1 / (p : ℝ) ^ 2 ≤ 1 / p := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hP0]
    nlinarith
  linarith

/-- **The bound `|c| ≤ p^{η n - 1}`** (write-up: step "Conclusion" in the proof of
`prop:twisted`).  If `|c| ≤ (p^{2W/e} (1 + ‖A‖₁)(1 + m))^{em}` and `1/p ≤ η`, then
`|c| ≤ p^{η n - 1}`: indeed `1 + ‖A‖₁ ≤ p^{J₁}`, `1 + m ≤ p^{n'}`, so
`log_p |c| ≤ m (2W + e(J₁ + n')) ≤ h/(16p) ≤ η h ≤ 2ηh - 1 ≤ η n - 1`. -/
theorem TwistedHyp.abs_le_rpow (hT : S.TwistedHyp p d A B b b' n' W J₁) {η : ℝ}
    (hη : 1 / (p : ℝ) ≤ η) {c : ℝ}
    (hc : |c| ≤ ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m)) ^ (S.e * S.m)) :
    |c| ≤ (p : ℝ) ^ (η * n - 1) := by
  have hp2 := hT.prime.two_le
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hP0 : (0 : ℝ) < p := by linarith
  have he' : (0 : ℝ) < S.e := by exact_mod_cast S.e_pos
  -- `1 + ‖A‖₁ ≤ p^{J₁}` and `1 + m ≤ p^{n'}`
  have hA : (1 + l1Norm A : ℝ) ≤ (p : ℝ) ^ J₁ := by
    have h1 := hT.J₁_spec
    have h2 : 1 ≤ numPrimeFactors S.m := by
      unfold numPrimeFactors
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hT.one_lt_m)
    have : 1 + l1Norm A ≤ p ^ J₁ := by omega
    exact_mod_cast this
  have hm : (1 + S.m : ℝ) ≤ (p : ℝ) ^ n' := by
    have h1 := hT.n'_large
    have h2 : n' < p ^ n' := Nat.lt_pow_self (by omega)
    have h3 : S.m + 2 ≤ 48 * S.m * p * (S.m + 2) := by
      have : 1 ≤ 48 * S.m * p := Nat.mul_pos (Nat.mul_pos (by norm_num) S.m_pos) (by omega)
      nlinarith
    have : 1 + S.m ≤ p ^ n' := by omega
    exact_mod_cast this
  have h1 : ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m)) ^ (S.e * S.m) ≤
      ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (p : ℝ) ^ J₁ * (p : ℝ) ^ n') ^ (S.e * S.m) := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) ^ ((2 * W : ℝ) / S.e) := Real.rpow_nonneg hP0.le _
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA hpos) hm (by positivity) (by positivity)
  have h2 : ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (p : ℝ) ^ J₁ * (p : ℝ) ^ n') ^ (S.e * S.m) =
      (p : ℝ) ^ ((S.m : ℝ) * (2 * W + S.e * (J₁ + n'))) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (p : ℝ) ^ J₁ * (p : ℝ) ^ n'),
      ← Real.rpow_natCast (p : ℝ) J₁, ← Real.rpow_natCast (p : ℝ) n', ← Real.rpow_add hP0,
      ← Real.rpow_add hP0, ← Real.rpow_mul hP0.le]
    congr 1
    push_cast
    field_simp
    ring
  -- the exponent
  have h3 : (S.m : ℝ) * (2 * W + S.e * (J₁ + n')) ≤ η * n - 1 := by
    have hl : ((16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) : ℕ) : ℝ) ≤ (S.h : ℝ) := by
      exact_mod_cast hT.h_large
    push_cast at hl
    have hn' : (n : ℝ) = S.h * S.m := by exact_mod_cast S.n_eq
    have hm2 : (2 : ℝ) ≤ S.m := by exact_mod_cast hT.one_lt_m
    have he1 : (1 : ℝ) ≤ S.e := by exact_mod_cast S.e_pos
    have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
    -- `h ≥ 16 p`, so `η h ≥ 16`
    have hW0 : (0 : ℝ) ≤ W := by positivity
    have hJ0 : (0 : ℝ) ≤ J₁ := by positivity
    have hn'0 : (0 : ℝ) ≤ n' := by positivity
    have hX : (1 : ℝ) ≤ 2 * W + S.e * (n' + J₁ + 1) := by nlinarith
    have hmX : (1 : ℝ) ≤ S.m * (2 * W + S.e * (n' + J₁ + 1)) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hX
    have hh16 : 16 * (p : ℝ) ≤ S.h := by
      calc 16 * (p : ℝ) = 16 * p * 1 := by ring
        _ ≤ 16 * p * (S.m * (2 * W + S.e * (n' + J₁ + 1))) :=
            mul_le_mul_of_nonneg_left hmX (by positivity)
        _ = 16 * S.m * p * (2 * W + S.e * (n' + J₁ + 1)) := by ring
        _ ≤ S.h := hl
    have hηh : 16 ≤ η * S.h := by
      have : η * (16 * p) ≤ η * S.h := mul_le_mul_of_nonneg_left hh16 hη0.le
      have h16 : 16 ≤ η * (16 * p) := by
        rw [div_le_iff₀ hP0] at hη
        linarith
      linarith
    -- `m (2W + e(J₁ + n')) ≤ h/(16p) ≤ η h`
    have hk : (S.m : ℝ) * (2 * W + S.e * (J₁ + n')) * (16 * p) ≤ S.h := by
      have hle : (2 * W + S.e * (J₁ + n') : ℝ) ≤ 2 * W + S.e * (n' + J₁ + 1) := by nlinarith
      calc (S.m : ℝ) * (2 * W + S.e * (J₁ + n')) * (16 * p)
          = (16 * S.m * p) * (2 * W + S.e * (J₁ + n')) := by ring
        _ ≤ (16 * S.m * p) * (2 * W + S.e * (n' + J₁ + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ S.h := hl
    have hk2 : (S.m : ℝ) * (2 * W + S.e * (J₁ + n')) ≤ η * S.h := by
      have : S.h / (16 * (p : ℝ)) ≤ η * S.h := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hP0] at hη
        nlinarith
      calc (S.m : ℝ) * (2 * W + S.e * (J₁ + n')) ≤ S.h / (16 * p) := by
            rw [le_div_iff₀ (by positivity)]; exact hk
        _ ≤ η * S.h := this
    rw [hn']
    nlinarith
  calc |c| ≤ _ := hc
    _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP h3

end StripDatum

/-- The conclusion of `prop:twisted` for all primes `p ≥ p₇`: under `TwistedHyp`, `d` is a DO
exponent. -/
def IsTwistedThreshold (p₇ : ℕ) : Prop :=
  ∀ p : ℕ, p₇ ≤ p → ∀ (n : ℕ) (d : ZMod (p ^ n - 1)) (S : StripDatum n) (A B : CyclicPoly n)
    (b b' : ℕ → ZMod n) (n' W J₁ : ℕ), S.TwistedHyp p d A B b b' n' W J₁ → IsDOExponent p n d

/-- **A criterion for strip data with common factors** (write-up: `prop:twisted`).  Let
`p(3) ≥ 5`, `ε(3) > 0` be constants of `thm:general` for `r = 3`, `η > 0`, `p₀` those of
`lem:cancellation`, and `p₇ = max{p(3), p₀, ⌈1/ε(3)⌉, ⌈1/η⌉}`.  If `p ≥ p₇` and the
hypotheses `TwistedHyp` hold, then `d` is a DO exponent.  Uses `prop:periodone`,
`lem:tripling`, `prop:stripcriterion` and `lem:cancellation`. -/
theorem isTwistedThreshold_of_constants {pr p₀ : ℕ} {ε η : ℝ} (hpr : 5 ≤ pr) (hε : 0 < ε)
    (hconst : HasOddLiftingConstants 3 pr ε) (hη : 0 < η)
    (hcanc : HasCancellationConstants η p₀) :
    IsTwistedThreshold (max (max pr p₀) (max ⌈1 / ε⌉₊ ⌈1 / η⌉₊)) := by
  intro p hp n d S A B b b' n' W J₁ hT
  have hp_pr : pr ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp_p0 : p₀ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp_ε : ⌈1 / ε⌉₊ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hp_η : ⌈1 / η⌉₊ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hp5 : 5 ≤ p := hpr.trans hp_pr
  have hprime := hT.prime
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hinv : ∀ x : ℝ, 0 < x → ⌈1 / x⌉₊ ≤ p → 1 / (p : ℝ) ≤ x := by
    intro x hx h
    have h1 : 1 / x ≤ p := Nat.ceil_le.1 h
    rw [div_le_iff₀ hp0]
    rw [div_le_iff₀ hx] at h1
    linarith
  have hn0 : 0 < n := by have := hT.two_le_n; omega
  -- the conditions of `sec:periodone`, (H1)–(H3), and conditions (b), (c) of `lem:tripling`
  obtain ⟨i', j', hP⟩ := hT.exists_periodOneHyp hp5
  obtain ⟨hc0, hcbound, i, j, hij⟩ := S.stripCriterion hP.toStripHyp hconst hT.coprime_six
    hp_pr (hT.exists_twoShift hp5) ⟨J₁ + 2, by omega, hT.stripDefect_le (hinv ε hε hp_ε)⟩
  -- conclusion: the cancellation lemma
  have hcle := hT.abs_le_rpow (hinv η hη hp_η) hcbound
  have : NeZero n := ⟨by omega⟩
  have hQ := isDOExponent_pow_val_add_pow_val (p := p) i j
  have hdQ := hcanc p hp_p0 hprime n (by omega) d _ hT.admissible hQ
    (S.countConst p A W).natAbs (Int.natAbs_pos.mpr hc0) ?_ ?_
  · rw [hdQ]; exact hQ
  · rw [Nat.cast_natAbs, Int.cast_abs]; exact hcle
  · rw [← sub_sub, ← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice (S.countConst p A W) with h' | h'
    · rw [h']; exact hij
    · rw [h', Int.cast_neg, neg_mul, hij, neg_zero]

/-- **`prop:twisted`, existence of `p₇`** (write-up: `prop:twisted`).  (Used in
the proof of `prop:smallradical`, Step 9.) -/
theorem exists_isTwistedThreshold : ∃ p₇ : ℕ, IsTwistedThreshold p₇ := by
  obtain ⟨pr, ε, h5, hε, hconst⟩ := exists_hasOddLiftingConstants 3 (by norm_num)
  obtain ⟨η, p₀, hη, hcanc⟩ := exists_hasCancellationConstants
  exact ⟨_, isTwistedThreshold_of_constants h5 hε hconst hη hcanc⟩

end DembowskiOstrom
