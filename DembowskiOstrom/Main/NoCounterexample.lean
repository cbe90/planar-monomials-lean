module

public import DembowskiOstrom.Overview.Restriction
public import DembowskiOstrom.Overview.Dilation
public import DembowskiOstrom.Sparse.SparseRelations
public import DembowskiOstrom.Criterion.Criterion
public import DembowskiOstrom.PrimeFactors.PrimeFactors
public import DembowskiOstrom.SmallRadical.SmallRadical
public import DembowskiOstrom.Main.GoalEstimates

@[expose] public section

/-!
# There are no counterexamples in large characteristic

Write-up: `overview.tex`, Section "Proof of the main theorem", first part
(assertion `eq:goal`).  The proof takes a minimal counterexample and combines
`lt_of_mem_primeFactors_of_isMinimalCounterexample` (prime factors),
`exists_sparseRelation`, `log_radical_gt_of_isMinimalCounterexample` (small
radical), `exists_dilation` and `criterion`.

Constants as in the write-up: `ε₀ = min(ε, 1)` for the constant `ε` of `criterion`,
`Λ = ⌈4/ε₀⌉`, `β₀ = 16 (C₁ + 7) ln Λ`, `R₀` from `exists_log_add_two_le_rpow`, and
`k = max(p₁, p₂, p₃, p₄, Λ^32, R₀, 11)`.  The real-number estimates are in
`Main/GoalEstimates.lean`.  For `J` the bound `J ≤ C₁ K + 4 ≤ (C₁ + 2) K` is used
(`criterionJ_le`; the write-up has `C₁ K + 5`, which is not needed).
-/

namespace DembowskiOstrom

open CyclicPoly

/-- **The bound for `J`** (write-up: proof of `eq:goal`, `J ≤ C₁ K + 5`).  If
`‖A‖₁ + ‖B‖₁ ≤ p^{C K}` with `K = K(p, n)`, `m ≤ n` and `C ≥ 1`, then
`J = 3 + ⌈log_p(2 + m + ‖A‖₁ + ‖B‖₁ + 3 ω(m))⌉ ≤ C K + 4`. -/
theorem criterionJ_le {p n m C : ℕ} {A B : CyclicPoly n} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hmn : m ≤ n) (hC : 1 ≤ C)
    (hAB : l1Norm A + l1Norm B ≤ p ^ (C * sparsityParam p n)) :
    criterionJ p m A B ≤ C * sparsityParam p n + 4 := by
  unfold criterionJ
  set K := sparsityParam p n with hK
  have hω := numPrimeFactors_le_self m
  have hK2 : p ^ 2 * (2 * n ^ 4) ≤ p ^ K := by
    rw [hK, sparsityParam, pow_add, mul_comm (p ^ _)]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by omega : 1 < p) _)
  have hn4 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have h4n : 4 * n ≤ p ^ 2 * n ^ 4 := Nat.mul_le_mul hp2 hn4
  have hsmall : 2 + m + 3 * numPrimeFactors m ≤ p ^ K := by
    have : p ^ 2 * (2 * n ^ 4) = 2 * (p ^ 2 * n ^ 4) := by ring
    omega
  have hKC : p ^ K ≤ p ^ (C * K) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left K hC)
  have hpp : p ^ (C * K) * 2 ≤ p ^ (C * K) * p := Nat.mul_le_mul_left _ hp
  have hX : 2 + m + l1Norm A + l1Norm B + 3 * numPrimeFactors m ≤ p ^ (C * K + 1) := by
    rw [pow_succ]
    omega
  have := Nat.clog_le_of_le_pow hX
  omega

/-- **No counterexamples in large characteristic** (write-up:
`eq:goal`).  There is `k` such that for every prime `p ≥ k`, every admissible
exponent in every degree is a DO exponent. -/
theorem noCounterexampleAt_of_large :
    ∃ k : ℕ, ∀ p : ℕ, k ≤ p → p.Prime → NoCounterexampleAt p := by
  obtain ⟨C₁, p₁, hC₁, hsparse⟩ := exists_sparseRelation
  obtain ⟨ε, p₂, hε, hcrit⟩ := criterion
  obtain ⟨p₃, hprimes⟩ := lt_of_mem_primeFactors_of_isMinimalCounterexample
  -- the constants `ε₀`, `Λ`, `β₀`, `p₄`, `R₀`
  obtain ⟨ε₀, hε₀, hε₀ε, hε₀1⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε ∧ ε₀ ≤ 1 :=
    ⟨min ε 1, lt_min hε one_pos, min_le_left _ _, min_le_right _ _⟩
  set Λ : ℕ := ⌈4 / ε₀⌉₊ with hΛdef
  have hΛge : 4 / ε₀ ≤ (Λ : ℝ) := Nat.le_ceil _
  have hΛ4 : (4 : ℝ) ≤ Λ := le_trans (by rw [le_div_iff₀ hε₀]; linarith) hΛge
  have hΛ4' : 4 ≤ Λ := by exact_mod_cast hΛ4
  have hL : (3 : ℝ) / 4 ≤ Real.log Λ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Λ)
    have h2 : (Λ : ℝ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hΛ4
    linarith
  have hC₁r : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
  set β₀ : ℝ := 16 * ((C₁ : ℝ) + 7) * Real.log Λ with hβ₀
  have hβ₀' : ((C₁ : ℝ) + 7) * (3 / 4) ≤ ((C₁ : ℝ) + 7) * Real.log Λ :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hβ₀1 : 1 ≤ β₀ := by rw [hβ₀]; linarith
  have hβ₀C : (C₁ : ℝ) + 2 ≤ β₀ := by rw [hβ₀]; linarith
  obtain ⟨p₄, hsmall⟩ := log_radical_gt_of_isMinimalCounterexample β₀ hβ₀1 C₁ hC₁
  obtain ⟨R₀, hR₀⟩ := exists_log_add_two_le_rpow hε₀
  refine ⟨max (max (max p₁ p₂) (max p₃ p₄)) (max (max (Λ ^ 32) R₀) 11), ?_⟩
  intro p hpk hprime n₁ hn₁ d₁ hadm₁
  simp only [max_le_iff] at hpk
  obtain ⟨⟨⟨hp₁, hp₂⟩, ⟨hp₃, hp₄⟩⟩, ⟨⟨hpΛ, hpR₀⟩, hp11⟩⟩ := hpk
  -- a minimal counterexample `(n, d)`
  by_contra hDO
  obtain ⟨n, d, hmin⟩ :=
    exists_isMinimalCounterexample (⟨hn₁, hadm₁, hDO⟩ : IsCounterexample p n₁ d₁)
  apply hmin.1.2.2
  clear hDO hadm₁ d₁ hn₁ n₁
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have hp2 : 2 ≤ p := hprime.two_le
  have hgt := hprimes p hp₃ hprime n d hmin
  have hn2 := hmin.two_le hprime hodd
  have hadm := hmin.1.2.1
  have hn0 : 0 < n := by omega
  obtain ⟨ℓ₀, hℓ₀, hℓ₀n⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hℓ₀mem : ℓ₀ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ₀, hℓ₀n, by omega⟩
  have hnp : p < n := lt_of_lt_of_le (hgt ℓ₀ hℓ₀mem) (Nat.le_of_dvd hn0 hℓ₀n)
  -- the sparse relation and `ln R > β₀ K`
  obtain ⟨A, B, hAB⟩ := hsparse p hp₁ hprime n hnp d hadm.a3
  have hR := hsmall p hp₄ hprime n d hmin hgt ⟨A, B, hAB⟩
  set K := sparsityParam p n with hK
  set R := radical n with hRdef
  have hK2 : 2 ≤ K := by rw [hK, sparsityParam]; omega
  have hRp : p < R := by
    have h2 : ℓ₀ ≤ R := by
      rw [hRdef, radical]
      exact Finset.single_le_prod (fun i hi ↦ (Nat.prime_of_mem_primeFactors hi).one_lt.le)
        hℓ₀mem
    have := hgt ℓ₀ hℓ₀mem
    omega
  -- the DO representations modulo `N_{n/ℓ}`
  have hDOℓ : ∀ ℓ : ℕ, ∃ i j : ℕ, ℓ ∈ n.primeFactors → i ≤ j ∧ j < n / ℓ ∧
      reduceExponent p n (n / ℓ) d =
        (p : ZMod (p ^ (n / ℓ) - 1)) ^ i + (p : ZMod (p ^ (n / ℓ) - 1)) ^ j := by
    intro ℓ
    by_cases hℓ : ℓ ∈ n.primeFactors
    · have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hℓn := Nat.dvd_of_mem_primeFactors hℓ
      have hpos : 0 < n / ℓ := Nat.div_pos (Nat.le_of_dvd hn0 hℓn) hℓp.pos
      have hlt : n / ℓ < n := Nat.div_lt_self hn0 hℓp.one_lt
      obtain ⟨i, j, hij, hj, heq⟩ :=
        hmin.isDOExponent_reduceExponent hprime hodd hpos (Nat.div_dvd_of_dvd hℓn) hlt
      exact ⟨i, j, fun _ ↦ ⟨hij, hj, heq⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hℓ⟩
  choose a b hab using hDOℓ
  have hval_a : ∀ ℓ ∈ n.primeFactors, ((a ℓ : ℕ) : ZMod n).val = a ℓ := by
    intro ℓ hℓ
    obtain ⟨hij, hj, -⟩ := hab ℓ hℓ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := Nat.div_le_self n ℓ; omega)]
  have hval_b : ∀ ℓ ∈ n.primeFactors, ((b ℓ : ℕ) : ZMod n).val = b ℓ := by
    intro ℓ hℓ
    obtain ⟨-, hj, -⟩ := hab ℓ hℓ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := Nat.div_le_self n ℓ; omega)]
  -- the set `𝔖` and the bound for `s`
  set S : Finset (ZMod n) := (supp A ∪ supp B) ∪
    (n.primeFactors.image fun ℓ ↦ ((a ℓ : ℕ) : ZMod n)) ∪
    (n.primeFactors.image fun ℓ ↦ ((b ℓ : ℕ) : ZMod n)) with hS
  have hScard : S.card ≤ 7 + C₁ * K + 2 * numPrimeFactors n := by
    have h1 := Finset.card_union_le ((supp A ∪ supp B) ∪
      (n.primeFactors.image fun ℓ ↦ ((a ℓ : ℕ) : ZMod n)))
      (n.primeFactors.image fun ℓ ↦ ((b ℓ : ℕ) : ZMod n))
    have h2 := Finset.card_union_le (supp A ∪ supp B)
      (n.primeFactors.image fun ℓ ↦ ((a ℓ : ℕ) : ZMod n))
    have h3 := Finset.card_union_le (supp A) (supp B)
    have h4 := Finset.card_image_le (s := n.primeFactors) (f := fun ℓ ↦ ((a ℓ : ℕ) : ZMod n))
    have h5 := Finset.card_image_le (s := n.primeFactors) (f := fun ℓ ↦ ((b ℓ : ℕ) : ZMod n))
    have hA : (supp A).card ≤ 7 := hAB.2.2.1
    have hB : (supp B).card ≤ C₁ * K := hAB.2.2.2.1
    rw [hS]
    unfold numPrimeFactors
    omega
  -- `s ln Λ ≤ ln R / 8`, hence `Λ^s ≤ R^{1/8} < R`
  have hω := numPrimeFactors_mul_log_le_log_radical (p := p) (n := n) (by omega)
    (fun ℓ hℓ ↦ (hgt ℓ hℓ).le)
  have hpL : 32 * Real.log Λ ≤ Real.log p := by
    have h1 : (Λ : ℝ) ^ 32 ≤ p := by exact_mod_cast hpΛ
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hsL : (S.card : ℝ) * Real.log Λ ≤ Real.log R / 8 := by
    refine mul_log_le_log_div_eight (K := K) (C := C₁) (ω := numPrimeFactors n)
      (lp := Real.log p) ?_ ?_ (by linarith) (by positivity) hω ?_ hpL
    · exact_mod_cast hScard
    · exact_mod_cast (by omega : 1 ≤ K)
    · rw [hβ₀] at hR
      exact hR
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  set y : ℝ := (R : ℝ) ^ (8⁻¹ : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hRpos _
  have hy8 : (R : ℝ) = y ^ 8 := (rpow_inv_eight_pow hRpos.le).symm
  have hΛy : (Λ : ℝ) ^ S.card ≤ y := by
    rw [← Real.log_le_log_iff (by positivity) hy0, Real.log_pow, hy, Real.log_rpow hRpos]
    linarith
  have hyR : y < R := Real.rpow_lt_self_of_one_lt hR1 (by norm_num)
  have hΛR : Λ ^ S.card < R := by
    have : (Λ : ℝ) ^ S.card < R := lt_of_le_of_lt hΛy hyR
    exact_mod_cast this
  -- the dilation
  obtain ⟨h, m, e, hh0, hm0, he0, hnhm, hcop, hmn, hceh, hebound, happrox⟩ :=
    exists_dilation n hn2 S Λ (by omega) hΛR
  have hmdvd : m ∣ n := ⟨h, by rw [hnhm, mul_comm]⟩
  have hsub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hmdvd (by omega)
  have hey : (e : ℝ) * y ^ 7 ≤ h :=
    mul_pow_seven_le_of_div_le (by exact_mod_cast hh0) hy0 hy8 hebound hΛy
  -- `W = ⌊h / Λ⌋`
  have hWS : ∀ x ∈ S, |centredResidue h ((e : ℤ) * (x.val : ℤ))| ≤ ((h / Λ : ℕ) : ℤ) := by
    intro x hx
    rw [Int.natCast_ediv]
    exact Int.le_ediv_of_mul_le (by exact_mod_cast (by omega : 0 < Λ)) (happrox x hx).le
  have hWAB : ∀ x ∈ supp A ∪ supp B,
      |centredResidue h ((e : ℤ) * (x.val : ℤ))| ≤ ((h / Λ : ℕ) : ℤ) :=
    fun x hx ↦ hWS x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hWab : 1 < m → ∀ ℓ ∈ m.primeFactors,
      |centredResidue h ((e : ℤ) * (a ℓ : ℤ))| ≤ ((h / Λ : ℕ) : ℤ) ∧
        |centredResidue h ((e : ℤ) * (b ℓ : ℤ))| ≤ ((h / Λ : ℕ) : ℤ) := by
    intro _ ℓ hℓ
    have hℓn := hsub hℓ
    constructor
    · have := hWS _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun ℓ ↦ ((a ℓ : ℕ) : ZMod n)) hℓn)))
      rwa [hval_a ℓ hℓn] at this
    · have := hWS _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun ℓ ↦ ((b ℓ : ℕ) : ZMod n)) hℓn))
      rwa [hval_b ℓ hℓn] at this
  -- hypothesis (iii) of the criterion
  have hiii : 1 < m → Nat.Coprime m (6 * p) ∧ numTerms A < m.minFac ∧
      IsDOExponent p m (reduceExponent p n m d) ∧
      ∀ ℓ ∈ m.primeFactors, reduceExponent p n (n / ℓ) d =
        (p : ZMod (p ^ (n / ℓ) - 1)) ^ a ℓ + (p : ZMod (p ^ (n / ℓ) - 1)) ^ b ℓ := by
    intro hm1
    have hmgt : ∀ q, q.Prime → q ∣ m → p < q := fun q hq hqm ↦
      hgt q (Nat.mem_primeFactors.mpr ⟨hq, hqm.trans hmdvd, by omega⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Nat.coprime_of_dvd
      intro q hq hqm hq6p
      have hqp := hmgt q hq hqm
      rcases (Nat.Prime.dvd_mul hq).mp hq6p with h6 | hpd
      · have := Nat.le_of_dvd (by norm_num) h6
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hpd
        omega
    · have hmf := hmgt m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
      have : numTerms A ≤ 7 := hAB.2.2.1
      omega
    · exact hmin.isDOExponent_reduceExponent hprime hodd hm0 hmdvd hmn
    · intro ℓ hℓ
      exact (hab ℓ (hsub hℓ)).2.2
  -- the inequality `2W + eJ + 2 ≤ ε₀ h`
  have hJ := criterionJ_le (A := A) (B := B) hp2 (by omega) hmn.le hC₁ hAB.2.2.2.2
  have hJR : (criterionJ p m A B : ℝ) ≤ Real.log R := by
    have h1 : (criterionJ p m A B : ℝ) ≤ C₁ * K + 4 := by exact_mod_cast hJ
    have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have h2 : ((C₁ : ℝ) + 2) * K ≤ β₀ * K := mul_le_mul_of_nonneg_right hβ₀C (by linarith)
    nlinarith
  have hRR₀ : (R₀ : ℝ) ≤ R := by exact_mod_cast (by omega : R₀ ≤ R)
  have hineq : ((2 * (h / Λ) + e * criterionJ p m A B + 2 : ℕ) : ℝ) ≤ ε * h := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have key := two_mul_add_mul_add_two_le (W := ((h / Λ : ℕ) : ℝ)) (e := e)
      (J := criterionJ p m A B) (h := h) (Λ := Λ) (ε₀ := ε₀) (y := y) (lR := Real.log R)
      hε₀ hΛge (by positivity) (by positivity) Nat.cast_div_le
      (by exact_mod_cast he0) hey hJR (hR₀ R hRR₀)
    have hh' : (0 : ℝ) ≤ h := by positivity
    nlinarith
  exact hcrit p hp₂ hprime n h m hh0 hm0 hnhm hcop d hadm A B hAB.1 hAB.2.1 a b hiii e
    (h / Λ) he0 hceh hWAB hWab hineq

end DembowskiOstrom
