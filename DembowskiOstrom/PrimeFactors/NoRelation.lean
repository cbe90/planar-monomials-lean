module

public import DembowskiOstrom.PrimeFactors.ClassR
public import DembowskiOstrom.PrimeFactors.SmallPrimes
public import DembowskiOstrom.Criterion.Criterion
public import DembowskiOstrom.Sparse.FewTerms

@[expose] public section

/-!
# No relations with few terms: a lower bound for `E_p(dA(p))`

Write-up: `primefactors.tex`, Section "Relations with few terms" (`sec:shortrelations`),
`prop:norelation` and its proof, split into:

* the case `m = 1` of `thm:criterion` with `ε₀ ≤ 1` ("As in Section `sec:proofmain`, it may
  be assumed that `ε₀ ≤ 1`"), stated for given constants as the `Prop`
  `IsCriterionOneConstant ε₀ p₂` (in the style of `IsConsequenceConstant`), and the
  existence of such constants;
* "A relation": `lem:fewterms` with `K = 1` turns `E_p(dA(p)) < L` into a relation `(A, B)`
  with few exponents and `3 + ‖A‖₁ + ‖B‖₁ ≤ p^{c+1}`;
* "The multiplier" and "Application of `thm:criterion`": `lem:simultaneous` gives `e`, which
  is prime to `n` because all prime factors of `n` are large, and the criterion applies;
* the proposition itself.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- **The case `m = 1` of `thm:criterion` for the constants `ε₀`, `p₂`** (write-up:
`thm:criterion` with `h = n`, `m = 1`; the form in which it is applied in the proof of
`prop:norelation`).  For every prime `p ≥ p₂`, every `n ≥ 1`, every admissible
`d ∈ ℤ/N_nℤ`, every relation `(A, B)` for `d` with `A(p) ≠ 0`, every integer `e ≥ 1` prime
to `n` and every `W` with `|[e a]_n| ≤ W` for all `a ∈ supp A ∪ supp B`: if
`2W + eJ + 2 ≤ ε₀ n` with `J = criterionJ p 1 A B = 3 + ⌈log_p(3 + ‖A‖₁ + ‖B‖₁)⌉`, then `d`
is a DO exponent. -/
def IsCriterionOneConstant (ε₀ : ℝ) (p₂ : ℕ) : Prop :=
  ∀ p : ℕ, p₂ ≤ p → p.Prime → ∀ n : ℕ, 0 < n → ∀ d : ZMod (p ^ n - 1), IsAdmissible p n d →
    ∀ A B : CyclicPoly n, IsRelation p n d A B → evalAtP p n A ≠ 0 →
    ∀ e W : ℕ, 1 ≤ e → Nat.Coprime e n →
      (∀ x ∈ supp A ∪ supp B, |centredResidue n (e * x.val)| ≤ W) →
      ((2 * W + e * criterionJ p 1 A B + 2 : ℕ) : ℝ) ≤ ε₀ * n →
      IsDOExponent p n d

/-- **Constants for the case `m = 1` of the criterion** (write-up: `thm:criterion` with
`m = 1`; proof of `prop:norelation`, "it may be assumed that `ε₀ ≤ 1`"). -/
theorem exists_criterionOneConstant :
    ∃ (ε₀ : ℝ) (p₂ : ℕ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ IsCriterionOneConstant ε₀ p₂ := by
  obtain ⟨ε₀, p₂, hε, hcrit⟩ := criterion
  refine ⟨min ε₀ 1, p₂, lt_min hε one_pos, min_le_right _ _, ?_⟩
  intro p hp hprime n hn d hd A B hrel hA e W he hcop hW hle
  refine hcrit p hp hprime n n 1 hn one_pos (mul_one n).symm (Nat.coprime_one_right n) d hd
    A B hrel hA (fun _ => 0) (fun _ => 0) (fun h1 => absurd h1 (lt_irrefl 1)) e W he hcop hW
    (fun h1 => absurd h1 (lt_irrefl 1)) ?_
  exact hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))

variable {p n : ℕ}

/-- **A relation with few terms** (write-up: step "A relation" in proof of
`prop:norelation`).  Let `c, L ≥ 1`, `p ≥ k + 4L + 3`, `A ∈ ℛ_n(k, p^c)` and
`E_p(dA(p)) < L`.  By `lem:fewterms` with `K = 1` there is `B ∈ ℛ_n` with `B(p) = dA(p)`, fewer
than `4L` terms and coefficients bounded by `p`; hence `(A, B)` is a relation for `d`, the set
`supp A ∪ supp B` has at most `s₀ = k + ⌊4L⌋` elements, and `3 + ‖A‖₁ + ‖B‖₁ ≤ p^{c+1}`. -/
theorem exists_relation_of_energy_lt [NeZero n] (hp : 3 ≤ p) {k c : ℕ} (hc : 1 ≤ c) {L : ℝ}
    (hL : 1 ≤ L) (hpk : (k : ℝ) + 4 * L + 3 ≤ p) {d : ZMod (p ^ n - 1)} {A : CyclicPoly n}
    (hA : A ∈ classR n k (p ^ c)) (hE : energy p n p (d * evalAtP p n A) < L) :
    ∃ B : CyclicPoly n, IsRelation p n d A B ∧
      (supp A ∪ supp B).card ≤ k + ⌊4 * L⌋₊ ∧ 3 + l1Norm A + l1Norm B ≤ p ^ (c + 1) := by
  set E := energy p n p (d * evalAtP p n A) with hEdef
  have hE0 : 0 ≤ E := energy_nonneg _ _ _ _
  set C := max E (L / 2) with hCdef
  have hC0 : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hCL : C < L := max_lt hE (by linarith)
  have hy : energy p n ((p : ℝ) ^ (1 : ℕ)) (d * evalAtP p n A) ≤ C * ((1 : ℕ) : ℝ) ^ 2 := by
    rw [pow_one, Nat.cast_one, one_pow, mul_one]; exact le_max_left _ _
  have hn1 : 2 * 1 - 1 ≤ n := by have := NeZero.pos n; omega
  obtain ⟨B, hBv, hBt, hBc⟩ := exists_sparse_rep_of_energy_le hp le_rfl hn1 hC0 hy
  have hBt' : (numTerms B : ℝ) ≤ 4 * L := by push_cast at hBt; linarith
  refine ⟨B, hBv.symm, ?_, ?_⟩
  · calc (supp A ∪ supp B).card ≤ (supp A).card + (supp B).card := Finset.card_union_le _ _
      _ = numTerms A + numTerms B := by rw [numTerms_eq_card_supp, numTerms_eq_card_supp]
      _ ≤ k + ⌊4 * L⌋₊ := add_le_add hA.1 (Nat.le_floor hBt')
  · have hA1 : l1Norm A ≤ numTerms A * p ^ c := l1Norm_le_numTerms_mul (fun a => hA.2 a)
    have hB1 : l1Norm B ≤ numTerms B * p ^ 1 :=
      l1Norm_le_numTerms_mul (fun a => by have := hBc a; push_cast; simpa using this)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hpc : (p : ℝ) ≤ (p : ℝ) ^ c := le_self_pow₀ hpR (by omega)
    have hpc1 : (1 : ℝ) ≤ (p : ℝ) ^ c := one_le_pow₀ hpR
    have hkA : (numTerms A : ℝ) ≤ k := by exact_mod_cast hA.1
    have hA1' : (l1Norm A : ℝ) ≤ k * (p : ℝ) ^ c := by
      have : (l1Norm A : ℝ) ≤ numTerms A * (p : ℝ) ^ c := by exact_mod_cast hA1
      exact this.trans (mul_le_mul_of_nonneg_right hkA (by positivity))
    have hB1' : (l1Norm B : ℝ) ≤ 4 * L * (p : ℝ) ^ c := by
      have : (l1Norm B : ℝ) ≤ numTerms B * (p : ℝ) := by
        have := hB1; rw [pow_one] at this; exact_mod_cast this
      calc (l1Norm B : ℝ) ≤ numTerms B * (p : ℝ) := this
        _ ≤ 4 * L * (p : ℝ) ^ c := mul_le_mul hBt' hpc (by positivity) (by positivity)
    have key : (3 + l1Norm A + l1Norm B : ℝ) ≤ (p : ℝ) ^ (c + 1) := by
      rw [pow_succ]
      have h3 : (3 : ℝ) ≤ 3 * (p : ℝ) ^ c := by linarith
      have h4 : ((k : ℝ) + 4 * L + 3) * (p : ℝ) ^ c ≤ (p : ℝ) * (p : ℝ) ^ c :=
        mul_le_mul_of_nonneg_right hpk (by positivity)
      nlinarith
    exact_mod_cast key

/-- **The multiplier and the application of the criterion** (write-up: steps "The
multiplier" and "Application of `thm:criterion`" in proof of `prop:norelation`).  Let
`ε₀, p₂` be constants for the case `m = 1` of the criterion with `0 < ε₀ ≤ 1`, and let
`Λ` be an integer with `Λ ε₀ ≥ 4` (the write-up takes `Λ = ⌈4/ε₀⌉`).  Let `p ≥ p₂` be prime,
`d` admissible and `(A, B)` a relation for `d` with `A(p) ≠ 0`, such that
`supp A ∪ supp B` has at most `s` elements and `3 + ‖A‖₁ + ‖B‖₁ ≤ p^{c+1}`.  If every prime
factor of `n` exceeds `Λ^s` and `2 (Λ^s (c+4) + 2) ≤ ε₀ n` (`eq:nlarge`), then `d` is a DO
exponent.  (`lem:simultaneous` gives `1 ≤ e ≤ Λ^s` with `|[ea]_n| < n/Λ ≤ ε₀ n/4`; `e` is
prime to `n`; `J ≤ c + 4`.) -/
theorem isDOExponent_of_isRelation_of_lt_primeFactors {ε₀ : ℝ} {p₂ : ℕ}
    (hC : IsCriterionOneConstant ε₀ p₂) (_hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) {Λ s c : ℕ}
    (hΛ : 4 ≤ (Λ : ℝ) * ε₀) (hp₂ : p₂ ≤ p) (hp : p.Prime) (hn : 0 < n)
    {d : ZMod (p ^ n - 1)} (hd : IsAdmissible p n d) {A B : CyclicPoly n}
    (hrel : IsRelation p n d A B) (hA : evalAtP p n A ≠ 0) (hs : (supp A ∪ supp B).card ≤ s)
    (hnorm : 3 + l1Norm A + l1Norm B ≤ p ^ (c + 1))
    (hfac : ∀ ℓ ∈ n.primeFactors, Λ ^ s < ℓ)
    (hlarge : 2 * ((Λ ^ s * (c + 4) + 2 : ℕ) : ℝ) ≤ ε₀ * n) :
    IsDOExponent p n d := by
  have hΛ4 : (4 : ℝ) ≤ Λ := by nlinarith
  have hΛ2 : 2 ≤ Λ := by exact_mod_cast (show (2 : ℝ) ≤ Λ by linarith)
  have hΛ0 : 0 < Λ := by omega
  obtain ⟨e, he1, heΛ, hes⟩ := exists_abs_centredResidue_mul_lt n hn (supp A ∪ supp B) Λ hΛ2
  have heΛs : e ≤ Λ ^ s := heΛ.trans (Nat.pow_le_pow_right hΛ0 hs)
  -- `e` is prime to `n`
  have hcop : Nat.Coprime e n := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓe hℓn => ?_
    have h1 := hfac ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, by omega⟩)
    have h2 := Nat.le_of_dvd (by omega) hℓe
    omega
  -- `W = ⌊n/Λ⌋`
  have hW : ∀ x ∈ supp A ∪ supp B,
      |centredResidue n ((e : ℤ) * (x.val : ℤ))| ≤ ((n / Λ : ℕ) : ℤ) := by
    intro x hx
    have h := hes x hx
    push_cast
    rw [Int.le_ediv_iff_mul_le (by exact_mod_cast hΛ0)]
    exact h.le
  -- `J ≤ c + 4`
  have hJ : criterionJ p 1 A B ≤ c + 4 := by
    unfold criterionJ numPrimeFactors
    rw [Nat.primeFactors_one, Finset.card_empty, mul_zero, add_zero]
    have : Nat.clog p (2 + 1 + l1Norm A + l1Norm B) ≤ c + 1 :=
      Nat.clog_le_of_le_pow (by omega)
    omega
  refine hC p hp₂ hp n hn d hd A B hrel hA e (n / Λ) he1 hcop (fun x hx => hW x hx) ?_
  -- `2W + eJ + 2 ≤ ε₀ n`
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hWR : ((n / Λ : ℕ) : ℝ) ≤ (n : ℝ) / Λ := Nat.cast_div_le
  have hWε : 2 * (n : ℝ) / Λ ≤ ε₀ * n / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have heJ : e * criterionJ p 1 A B ≤ Λ ^ s * (c + 4) := Nat.mul_le_mul heΛs hJ
  have heJR : ((e * criterionJ p 1 A B : ℕ) : ℝ) ≤ ((Λ ^ s * (c + 4) : ℕ) : ℝ) := by
    exact_mod_cast heJ
  push_cast at heJR hlarge ⊢
  have : 2 * (n : ℝ) / Λ = 2 * ((n : ℝ) / Λ) := by ring
  linarith

/-- **No relations with few terms** (write-up: `prop:norelation`).  For all integers
`k, c ≥ 1` and every real `L ≥ 1` there is `p₅(k,c,L)` such that for every prime
`p ≥ p₅(k,c,L)` and every minimal counterexample `(n, d)` at `p`:
`E_p(dA(p)) ≥ L` for all `A ∈ ℛ_n^*(k, p^c)`.  (The hypothesis `[NeZero n]` is implied by
`IsMinimalCounterexample p n d`; it is needed to state `E_p`.) -/
theorem le_energy_of_isMinimalCounterexample (k c : ℕ) (_hk : 1 ≤ k) (hc : 1 ≤ c) (L : ℝ)
    (hL : 1 ≤ L) :
    ∃ p₅ : ℕ, ∀ p : ℕ, p₅ ≤ p → p.Prime → ∀ (n : ℕ) [NeZero n] (d : ZMod (p ^ n - 1)),
      IsMinimalCounterexample p n d →
      ∀ A ∈ classRStar p n k (p ^ c), L ≤ energy p n p (d * evalAtP p n A) := by
  obtain ⟨ε₀, p₂, hε₀, hε₀1, hC⟩ := exists_criterionOneConstant
  set Λ := ⌈4 / ε₀⌉₊ with hΛdef
  set s₀ := k + ⌊4 * L⌋₊ with hs₀
  set ℓ₀ := ⌈2 * ((Λ ^ s₀ * (c + 4) + 2 : ℕ) : ℝ) / ε₀⌉₊ with hℓ₀
  obtain ⟨P, hP⟩ := lt_of_mem_primeFactors_of_le_of_isMinimalCounterexample ℓ₀
  refine ⟨max (max 11 p₂) (max ⌈(k : ℝ) + 4 * L + 3⌉₊ P), ?_⟩
  intro p hp hpp n _ d hd A hA
  have hp11 : 11 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp₂ : p₂ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hpk : (k : ℝ) + 4 * L + 3 ≤ p := by
    have h1 : ⌈(k : ℝ) + 4 * L + 3⌉₊ ≤ p :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hPp : P ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  have hn2 : 2 ≤ n := hd.two_le hpp hodd
  have hfac₀ := hP p hPp hpp n d hd
  -- `n > ℓ₀`
  obtain ⟨ℓ, hℓp, hℓn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hℓ := hfac₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓp, hℓn, by omega⟩)
  have hnℓ₀ : ℓ₀ < n := lt_of_lt_of_le hℓ (Nat.le_of_dvd (by omega) hℓn)
  -- the constants
  have hΛ : 4 ≤ (Λ : ℝ) * ε₀ := by
    have := Nat.le_ceil (4 / ε₀)
    rw [← hΛdef] at this
    rw [div_le_iff₀ hε₀] at this
    linarith
  set X : ℝ := ((Λ ^ s₀ * (c + 4) + 2 : ℕ) : ℝ) with hX
  have hlarge : 2 * X ≤ ε₀ * n := by
    have h1 : 2 * X / ε₀ ≤ ℓ₀ := Nat.le_ceil _
    have h2 : (ℓ₀ : ℝ) ≤ n := by exact_mod_cast hnℓ₀.le
    have h3 : 2 * X / ε₀ ≤ n := h1.trans h2
    rw [div_le_iff₀ hε₀] at h3
    linarith
  have hΛs : Λ ^ s₀ ≤ ℓ₀ := by
    have h1 : 2 * X / ε₀ ≤ ℓ₀ := Nat.le_ceil _
    have h2 : 2 * X ≤ 2 * X / ε₀ := by
      rw [le_div_iff₀ hε₀]
      have : 0 ≤ X := by positivity
      nlinarith
    have h3 : ((Λ ^ s₀ : ℕ) : ℝ) ≤ X := by
      rw [hX]; exact_mod_cast (by nlinarith [Nat.zero_le (Λ ^ s₀ * c)] :
        Λ ^ s₀ ≤ Λ ^ s₀ * (c + 4) + 2)
    have h4 : (0 : ℝ) ≤ X := by positivity
    have : ((Λ ^ s₀ : ℕ) : ℝ) ≤ ℓ₀ := by linarith
    exact_mod_cast this
  have hfac : ∀ ℓ ∈ n.primeFactors, Λ ^ s₀ < ℓ := fun ℓ hℓ' =>
    lt_of_le_of_lt hΛs (hfac₀ ℓ hℓ')
  by_contra hE
  rw [not_le] at hE
  obtain ⟨B, hrel, hs, hnorm⟩ := exists_relation_of_energy_lt (by omega) hc hL hpk hA.1 hE
  exact hd.1.2.2 (isDOExponent_of_isRelation_of_lt_primeFactors hC hε₀ hε₀1 hΛ hp₂ hpp
    (by omega) hd.1.2.1 hrel hA.2 hs hnorm hfac hlarge)

end DembowskiOstrom
