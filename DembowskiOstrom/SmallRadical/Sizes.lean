module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import DembowskiOstrom.Basic.CyclicPoly
public import DembowskiOstrom.Localization.ClusterData
public import DembowskiOstrom.SmallRadical.GcdApprox

@[expose] public section

/-!
# The standing data of the proof of `prop:smallradical`, and the size estimates

Write-up: `smallradical.tex`, Section "Proof of Proposition `prop:smallradical`"
(`sec:smallradicalproof`): the constants `c₀, c₁, c₂`, the assumptions `eq:smallR`,
`eq:pfour`, Step 1 ("sizes": `eq:nzerolarge`, `eq:Vonebound`) and the arithmetic of Steps 7
and 8 (`eq:nprime`, the conditions `eq:twistedhyp`).

Formalisation notes.

* `C` is a natural number (as in `log_radical_gt_of_isMinimalCounterexample`); `β ≥ 1` is real.
* `SmallRadHyp β C p n d A B` bundles: `p` prime with `p ≥ 2^50` and `ln p ≥ 16 c₂`
  (`eq:pfour`, except `p ≥ p₇`, which is a separate hypothesis where needed), `(n, d)` a
  minimal counterexample at `p` with all prime factors of `n` greater than `p`, `(A, B)` a
  `C`-sparse relation for `d`, and `ln rad(n) ≤ β K(p,n)` (`eq:smallR`).
* `R = radical n`, `n₀ = n / R`, `K = sparsityParam p n`, and `θ`, `V₁` are the parameters
  `Localization.locTheta`, `Localization.locV1` of `eq:localparameters` for `(A, B)`.
* Steps 7 and 8 are stated as pure arithmetic (`pow_five_lt_of_large`, `twisted_conditions`,
  `clog_add_three_mul_le`, `three_mul_numPrimeFactors_le_pow`).
-/

namespace DembowskiOstrom.SmallRadical

open CyclicPoly _root_.DembowskiOstrom.Localization

/-- `c₀ = c(29)`, the exponent of `lem:gcdapprox` for `k = 29` (write-up: proof of
`prop:smallradical`). -/
def srC0 : ℕ := gcdApproxExponent 29

/-- `c₁ = 45 C + 41` (write-up: proof of `prop:smallradical`). -/
def srC1 (C : ℕ) : ℕ := 45 * C + 41

/-- `c₂ = (28 c₀ + 7) β + c₁ + 16 C + 10` (write-up: proof of `prop:smallradical`). -/
noncomputable def srC2 (β : ℝ) (C : ℕ) : ℝ :=
  ((28 * srC0 + 7 : ℕ) : ℝ) * β + (srC1 C : ℝ) + 16 * (C : ℝ) + 10

/-- **The standing data of the proof of `prop:smallradical`** (write-up:
`sec:smallradicalproof`, `eq:smallR` and `eq:pfour` without `p ≥ p₇`): `β ≥ 1`, `C ≥ 1`, `p`
is a prime with `p ≥ 2^50` and `ln p ≥ 16 c₂`, `(n, d)` is a minimal counterexample at `p`,
every prime factor of `n` is greater than `p`, `(A, B)` is a `C`-sparse relation for `d`, and
`ln rad(n) ≤ β K(p, n)`. -/
structure SmallRadHyp (β : ℝ) (C p n : ℕ) (d : ZMod (p ^ n - 1)) (A B : CyclicPoly n) :
    Prop where
  one_le_beta : 1 ≤ β
  one_le_C : 1 ≤ C
  prime : p.Prime
  two_pow_le : 2 ^ 50 ≤ p
  log_ge : 16 * srC2 β C ≤ Real.log p
  minimal : IsMinimalCounterexample p n d
  primeFactors_gt : ∀ ℓ ∈ n.primeFactors, p < ℓ
  sparse : IsSparseRelation p n C d A B
  /-- `eq:smallR` -/
  log_radical_le : Real.log (radical n) ≤ β * sparsityParam p n

variable {β : ℝ} {C p n : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n}

/-! ### Step 1: sizes -/

/-- `p` is odd (write-up: Step 1 of the proof of `prop:smallradical`, `p ≥ 2^50`). -/
theorem SmallRadHyp.odd (hH : SmallRadHyp β C p n d A B) : Odd p :=
  hH.prime.odd_of_ne_two (by have := hH.two_pow_le; omega)

/-- `n ≥ 2` (write-up: Step 1 of the proof of `prop:smallradical`, by `lem:minimal`). -/
theorem SmallRadHyp.two_le_n (hH : SmallRadHyp β C p n d A B) : 2 ≤ n :=
  hH.minimal.two_le hH.prime hH.odd

/-- `rad(n) ∣ n` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem radical_dvd_n (n : ℕ) : radical n ∣ n := Nat.prod_primeFactors_dvd n

/-- `rad(n) > p` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem SmallRadHyp.lt_radical (hH : SmallRadHyp β C p n d A B) : p < radical n := by
  have hn := hH.two_le_n
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  have h1 := hH.primeFactors_gt _ hmem
  have h2 : n.minFac ∣ radical n := Finset.dvd_prod_of_mem _ hmem
  have hR : 0 < radical n := Finset.prod_pos fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).pos
  exact h1.trans_le (Nat.le_of_dvd hR h2)

/-- `rad(n) ≤ n` and `p < n` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem SmallRadHyp.radical_le_n (hH : SmallRadHyp β C p n d A B) : radical n ≤ n :=
  Nat.le_of_dvd (by have := hH.two_le_n; omega) (radical_dvd_n n)

/-- `β ≤ c₂` (write-up: definition of `c₂`). -/
theorem le_srC2 (hβ : 1 ≤ β) (C : ℕ) : β ≤ srC2 β C := by
  unfold srC2
  have h1 : (7 : ℝ) ≤ ((28 * srC0 + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h2 : (0 : ℝ) ≤ (srC1 C : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  nlinarith

/-- `16 β ≤ ln p` (write-up: `eq:pfour`). -/
theorem SmallRadHyp.sixteen_mul_le_log (hH : SmallRadHyp β C p n d A B) :
    16 * β ≤ Real.log p := by
  have := le_srC2 hH.one_le_beta C
  linarith [hH.log_ge]

/-- `K ≥ 7` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem SmallRadHyp.seven_le_K (hH : SmallRadHyp β C p n d A B) : 7 ≤ sparsityParam p n := by
  have hp := hH.prime.two_le
  have hpn : p < n := hH.lt_radical.trans_le hH.radical_le_n
  unfold sparsityParam
  have : ¬ Nat.clog p (2 * n ^ 4) ≤ 4 := by
    rw [Nat.clog_le_iff_le_pow (by omega), not_le]
    have : p ^ 4 < n ^ 4 := Nat.pow_lt_pow_left hpn (by norm_num)
    omega
  omega

/-- `p^K < n^8` (write-up: Step 1 of the proof of `prop:smallradical`, `p^{K-3} < 2 n⁴`). -/
theorem SmallRadHyp.pow_K_lt (hH : SmallRadHyp β C p n d A B) :
    p ^ sparsityParam p n < n ^ 8 := by
  have hp := hH.prime.two_le
  have hpn : p < n := hH.lt_radical.trans_le hH.radical_le_n
  have hK := hH.seven_le_K
  unfold sparsityParam at hK ⊢
  set c := Nat.clog p (2 * n ^ 4) with hc
  have h1 : p ^ c.pred < 2 * n ^ 4 := Nat.pow_pred_clog_lt_self p (by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega)
  have h2 : p ^ (c - 2) < n ^ 4 := by
    rw [Nat.pred_eq_sub_one] at h1
    have e : p ^ (c - 1) = p ^ (c - 2) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [e] at h1
    have : 2 * n ^ 4 ≤ p * n ^ 4 := Nat.mul_le_mul_right _ hp
    have h3 : p ^ (c - 2) * p < n ^ 4 * p := by linarith
    exact Nat.lt_of_mul_lt_mul_right h3
  rcases Nat.lt_or_ge c 6 with hc6 | hc6
  · have : c = 5 := by omega
    rw [this]
    calc p ^ (5 + 2) ≤ p ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ < n ^ 8 := Nat.pow_lt_pow_left hpn (by norm_num)
  · calc p ^ (c + 2) ≤ p ^ (2 * (c - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (p ^ (c - 2)) ^ 2 := by rw [pow_mul']
      _ < (n ^ 4) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
      _ = n ^ 8 := by ring

/-- `R^16 ≤ p^K` (write-up: `eq:nzerolarge`, `R ≤ p^{K/16}`). -/
theorem SmallRadHyp.radical_pow_le (hH : SmallRadHyp β C p n d A B) :
    radical n ^ 16 ≤ p ^ sparsityParam p n := by
  have hR : 0 < radical n := (Nat.zero_le _).trans_lt hH.lt_radical
  have hp : (0 : ℝ) < p := by exact_mod_cast hH.prime.pos
  have hR' : (0 : ℝ) < radical n := by exact_mod_cast hR
  have key : Real.log ((radical n : ℝ) ^ 16) ≤ Real.log ((p : ℝ) ^ sparsityParam p n) := by
    rw [Real.log_pow, Real.log_pow]
    have h1 := hH.log_radical_le
    have h2 := hH.sixteen_mul_le_log
    have hK : (0 : ℝ) ≤ sparsityParam p n := by positivity
    push_cast
    nlinarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp key
  exact_mod_cast this

/-- `n₀^16 > p^K` (write-up: `eq:nzerolarge`, `n₀ > p^{K/16}`). -/
theorem SmallRadHyp.pow_K_lt_n0_pow (hH : SmallRadHyp β C p n d A B) :
    p ^ sparsityParam p n < (n / radical n) ^ 16 := by
  have hR : 0 < radical n := (Nat.zero_le _).trans_lt hH.lt_radical
  have hn : n = n / radical n * radical n := (Nat.div_mul_cancel (radical_dvd_n n)).symm
  have h1 := hH.pow_K_lt
  have h2 := hH.radical_pow_le
  have hR16 : 0 < radical n ^ 16 := by positivity
  have h3 : p ^ sparsityParam p n * radical n ^ 16 < (n / radical n) ^ 16 * radical n ^ 16 := by
    calc p ^ sparsityParam p n * radical n ^ 16
        ≤ p ^ sparsityParam p n * p ^ sparsityParam p n := Nat.mul_le_mul_left _ h2
      _ < n ^ 8 * n ^ 8 := Nat.mul_lt_mul'' h1 h1
      _ = (n / radical n * radical n) ^ 16 := by rw [← hn]; ring
      _ = (n / radical n) ^ 16 * radical n ^ 16 := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

/-- **`n₀ > e^{c₂ K}`** (write-up: `eq:nzerolarge`). -/
theorem SmallRadHyp.exp_lt_n0 (hH : SmallRadHyp β C p n d A B) :
    Real.exp (srC2 β C * sparsityParam p n) < ((n / radical n : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hH.prime.pos
  have h1 : Real.exp (srC2 β C * sparsityParam p n) ^ 16 ≤ (p : ℝ) ^ sparsityParam p n := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h2 := hH.log_ge
    have hK : (0 : ℝ) ≤ sparsityParam p n := by positivity
    push_cast
    nlinarith
  have h2 : ((p : ℝ) ^ sparsityParam p n) < ((n / radical n : ℕ) : ℝ) ^ 16 := by
    exact_mod_cast hH.pow_K_lt_n0_pow
  exact lt_of_pow_lt_pow_left₀ 16 (by positivity) (h1.trans_lt h2)

/-- **Sizes of `n`, `R`, `n₀`** (write-up: Step 1 of the proof of `prop:smallradical`,
up to `eq:nzerolarge`): `n ≥ 2` (`lem:minimal`), `R ∣ n`, `n ≥ R > p`, `n` is prime to `6`,
`R ≤ p^{K/16}` and `n₀ = n/R > e^{c₂ K}` (from `p^{K-3} < 2 n⁴`, `K ≥ 7`, `eq:smallR` and
`eq:pfour`). -/
theorem SmallRadHyp.radical_sizes (hH : SmallRadHyp β C p n d A B) :
    2 ≤ n ∧ radical n ∣ n ∧ p < radical n ∧ Nat.Coprime n 6 ∧
      (radical n : ℝ) ≤ (p : ℝ) ^ ((sparsityParam p n : ℝ) / 16) ∧
      Real.exp (srC2 β C * sparsityParam p n) < ((n / radical n : ℕ) : ℝ) := by
  refine ⟨hH.two_le_n, radical_dvd_n n, hH.lt_radical, ?_, ?_, hH.exp_lt_n0⟩
  · apply Nat.coprime_of_dvd
    intro k hk hkn hk6
    have hn0 : n ≠ 0 := by have := hH.two_le_n; omega
    have h1 := hH.primeFactors_gt k (Nat.mem_primeFactors.mpr ⟨hk, hkn, hn0⟩)
    have h2 := Nat.le_of_dvd (by norm_num) hk6
    have := hH.two_pow_le
    omega
  · have hR : 0 < radical n := (Nat.zero_le _).trans_lt hH.lt_radical
    have hp : (0 : ℝ) < p := by exact_mod_cast hH.prime.pos
    rw [Real.le_rpow_iff_log_le (by exact_mod_cast hR) hp]
    have h1 := hH.log_radical_le
    have h2 := hH.sixteen_mul_le_log
    have hK : (0 : ℝ) ≤ sparsityParam p n := by positivity
    nlinarith

/-- `M₀ ≤ 7 + C K` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem SmallRadHyp.locM0_le (hH : SmallRadHyp β C p n d A B) :
    locM0 A B ≤ 7 + C * sparsityParam p n := by
  obtain ⟨-, -, h7, hB, -⟩ := hH.sparse
  unfold locM0
  omega

/-- `M₁ ≤ p^{C K}` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem SmallRadHyp.locM1_le (hH : SmallRadHyp β C p n d A B) :
    locM1 A B ≤ p ^ (C * sparsityParam p n) := hH.sparse.2.2.2.2

/-- `θ ≤ (16 C + 9) K + 3` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem SmallRadHyp.locTheta_le (hH : SmallRadHyp β C p n d A B) :
    locTheta p (radical n) (locM0 A B) (locM1 A B) ≤ (16 * C + 9) * sparsityParam p n + 3 := by
  have hp := hH.prime.two_le
  have hK := hH.seven_le_K
  set K := sparsityParam p n with hKdef
  have hR : 0 < radical n := (Nat.zero_le _).trans_lt hH.lt_radical
  have h32 : 32 ≤ p := by have := hH.two_pow_le; omega
  have hR4 : radical n ^ 4 ≤ p ^ K :=
    (Nat.pow_le_pow_right hR (by norm_num)).trans hH.radical_pow_le
  have hM0 : locM0 A B ^ 8 ≤ p ^ (8 * ((C + 1) * K)) := by
    have h1 : locM0 A B ≤ (C + 1) * K := by have := hH.locM0_le; nlinarith
    have h2 : (C + 1) * K < p ^ ((C + 1) * K) := Nat.lt_pow_self (by omega)
    rw [pow_mul']
    exact Nat.pow_le_pow_left (h1.trans h2.le) 8
  have hM1 : locM1 A B ^ 8 ≤ p ^ (8 * (C * K)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left hH.locM1_le 8
  have hX : 32 * radical n ^ 4 * locM0 A B ^ 8 * locM1 A B ^ 8 ≤
      p ^ (1 + (16 * C + 9) * K) := by
    calc 32 * radical n ^ 4 * locM0 A B ^ 8 * locM1 A B ^ 8
        ≤ p * p ^ K * p ^ (8 * ((C + 1) * K)) * p ^ (8 * (C * K)) := by gcongr
      _ = p ^ (1 + (16 * C + 9) * K) := by
          rw [← pow_succ', ← pow_add, ← pow_add]
          congr 1
          ring
  unfold locTheta
  have := Nat.clog_le_of_le_pow hX
  omega

/-- `x + 3 ≤ e^x` for `x ≥ 2` (write-up: Step 1 of the proof of `prop:smallradical`). -/
theorem add_three_le_exp {x : ℝ} (hx : 2 ≤ x) : x + 3 ≤ Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x)
  nlinarith

/-- `x ≤ e^x` (write-up: Step 1 of the proof of `prop:smallradical`, `ln x ≤ x`). -/
theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  have := Real.add_one_le_exp x
  linarith

/-- `b ≤ e^a` from `b ≤ 2.7182818283^a` (write-up: Step 1 of the proof of `prop:smallradical`,
the numerical bounds `ln 1001 < 7`, `ln 4000 < 9`, `ln 128 < 5`). -/
theorem le_exp_of_le_pow_d9 {a : ℕ} {b : ℝ} (h : b ≤ (2.7182818283 : ℝ) ^ a) :
    b ≤ Real.exp a := by
  refine h.trans ?_
  rw [show (a : ℝ) = a * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le a

/-- **Bounds for `θ` and `V₁`** (write-up: Step 1 of the proof of `prop:smallradical`,
`eq:Vonebound`): with `M₀ ≤ 7 + C K ≤ (C+1) K` and `M₁ ≤ p^{CK}`,
`θ ≤ (16C + 9) K ≤ e^{(16C+9)K}` and `ln V₁ ≤ c₁ K`. -/
theorem SmallRadHyp.locParam_bounds (hH : SmallRadHyp β C p n d A B) :
    (locTheta p (radical n) (locM0 A B) (locM1 A B) : ℝ) ≤
        Real.exp ((16 * (C : ℝ) + 9) * sparsityParam p n) ∧
      (locV1 p (radical n) (locM0 A B) (locM1 A B) : ℝ) ≤
        Real.exp ((srC1 C : ℝ) * sparsityParam p n) := by
  have hK := hH.seven_le_K
  have hC := hH.one_le_C
  have hθ := hH.locTheta_le
  have hM0 := hH.locM0_le
  set K := sparsityParam p n with hKdef
  set θ := locTheta p (radical n) (locM0 A B) (locM1 A B) with hθdef
  set M₀ := locM0 A B with hM₀def
  have hθR : (θ : ℝ) ≤ (16 * (C : ℝ) + 9) * K + 3 := by exact_mod_cast hθ
  have hK' : (7 : ℝ) ≤ K := by exact_mod_cast hK
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨?_, ?_⟩
  · refine hθR.trans (add_three_le_exp ?_)
    nlinarith
  · -- `V₁ = 1001^{3M₀+2} · 4 · M₀^8 · θ ≤ e^{7(3M₀+2) + 2 + 8 M₀ + θ}`
    have e1 : (1001 : ℝ) ≤ Real.exp 7 := by
      have := le_exp_of_le_pow_d9 (a := 7) (b := 1001) (by norm_num)
      simpa using this
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := le_exp_of_le_pow_d9 (a := 2) (b := 4) (by norm_num)
      simpa using this
    have hV : (locV1 p (radical n) M₀ (locM1 A B) : ℝ) =
        (1001 : ℝ) ^ (3 * M₀ + 2) * 4 * (M₀ : ℝ) ^ 8 * θ := by
      simp only [locV1, locV0, hθdef]
      push_cast
      ring
    rw [hV]
    have hb : (1001 : ℝ) ^ (3 * M₀ + 2) * 4 * (M₀ : ℝ) ^ 8 * θ ≤
        Real.exp 7 ^ (3 * M₀ + 2) * Real.exp 2 * Real.exp (M₀ : ℝ) ^ 8 * Real.exp (θ : ℝ) := by
      gcongr
      · exact le_exp_self _
      · exact le_exp_self _
    refine hb.trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hM0R : (M₀ : ℝ) ≤ 7 + C * K := by exact_mod_cast hM0
    unfold srC1
    push_cast
    nlinarith

/-- **`n₀` is large** (write-up: Step 1 of the proof of `prop:smallradical`,
`eq:Vonebound`, and the estimate `128 R^{28c₀+7} V₁ θ ≤ e^{c₂ K} < n₀` of Step 8): `4000 V₁ ≤ n₀`
and `128 R^{28 c₀ + 7} V₁ θ < n₀`. -/
theorem SmallRadHyp.n0_large (hH : SmallRadHyp β C p n d A B) :
    4000 * locV1 p (radical n) (locM0 A B) (locM1 A B) ≤ n / radical n ∧
      128 * radical n ^ (28 * srC0 + 7) * locV1 p (radical n) (locM0 A B) (locM1 A B) *
        locTheta p (radical n) (locM0 A B) (locM1 A B) < n / radical n := by
  obtain ⟨hθ, hV⟩ := hH.locParam_bounds
  have hn0 := hH.exp_lt_n0
  have hK := hH.seven_le_K
  have hC := hH.one_le_C
  have hβ := hH.one_le_beta
  set K := sparsityParam p n with hKdef
  set θ := locTheta p (radical n) (locM0 A B) (locM1 A B)
  set V₁ := locV1 p (radical n) (locM0 A B) (locM1 A B)
  have hK' : (7 : ℝ) ≤ K := by exact_mod_cast hK
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hc0 : (0 : ℝ) ≤ ((28 * srC0 + 7 : ℕ) : ℝ) := by positivity
  have hc1 : (0 : ℝ) ≤ (srC1 C : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have e9 : (4000 : ℝ) ≤ Real.exp 9 := by
      have := le_exp_of_le_pow_d9 (a := 9) (b := 4000) (by norm_num)
      simpa using this
    have : ((4000 * V₁ : ℕ) : ℝ) < ((n / radical n : ℕ) : ℝ) := by
      push_cast
      calc (4000 : ℝ) * V₁ ≤ Real.exp 9 * Real.exp ((srC1 C : ℝ) * K) := by gcongr
        _ = Real.exp (9 + (srC1 C : ℝ) * K) := by rw [Real.exp_add]
        _ ≤ Real.exp (srC2 β C * K) := by
            apply Real.exp_le_exp.mpr
            unfold srC2
            have h1 : 0 ≤ ((28 * srC0 + 7 : ℕ) : ℝ) * β * K :=
              mul_nonneg (mul_nonneg hc0 (by linarith)) (by linarith)
            have h2 : 0 ≤ (C : ℝ) * K := mul_nonneg (by linarith) (by linarith)
            nlinarith
        _ < _ := hn0
    exact_mod_cast this.le
  · have e5 : (128 : ℝ) ≤ Real.exp 5 := by
      have := le_exp_of_le_pow_d9 (a := 5) (b := 128) (by norm_num)
      simpa using this
    have hR : 0 < radical n := (Nat.zero_le _).trans_lt hH.lt_radical
    have hRexp : (radical n : ℝ) ≤ Real.exp (β * K) := by
      rw [← Real.exp_log (by exact_mod_cast hR : (0 : ℝ) < radical n)]
      exact Real.exp_le_exp.mpr hH.log_radical_le
    have : ((128 * radical n ^ (28 * srC0 + 7) * V₁ * θ : ℕ) : ℝ) <
        ((n / radical n : ℕ) : ℝ) := by
      push_cast
      calc (128 : ℝ) * (radical n : ℝ) ^ (28 * srC0 + 7) * V₁ * θ
          ≤ Real.exp 5 * Real.exp (β * K) ^ (28 * srC0 + 7) * Real.exp ((srC1 C : ℝ) * K) *
              Real.exp ((16 * (C : ℝ) + 9) * K) := by gcongr
        _ = Real.exp (5 + ((28 * srC0 + 7 : ℕ) : ℝ) * (β * K) + (srC1 C : ℝ) * K +
              (16 * (C : ℝ) + 9) * K) := by
            rw [← Real.exp_nat_mul, Real.exp_add, Real.exp_add, Real.exp_add]
        _ ≤ Real.exp (srC2 β C * K) := by
            apply Real.exp_le_exp.mpr
            unfold srC2
            nlinarith
        _ < _ := hn0
    exact_mod_cast this

/-! ### Steps 7 and 8: arithmetic -/

/-- **`L⁵ < n₀`** (write-up: Step 7 of the proof of `prop:smallradical`): if `L = R f`,
`f e ≤ R^{4c₀}`, `e ≥ 1` and `128 R^{28c₀+7} V₁ θ < n₀` with `V₁, θ ≥ 1`, then
`L⁵ ≤ R^{20 c₀ + 5} < n₀`. -/
theorem pow_five_lt_of_large {R f e n₀ V₁ θ c₀ : ℕ} (hR : 1 ≤ R) (he : 1 ≤ e)
    (hfe : f * e ≤ R ^ (4 * c₀)) (hθ : 1 ≤ θ) (hV₁ : 1 ≤ V₁)
    (hlarge : 128 * R ^ (28 * c₀ + 7) * V₁ * θ < n₀) : (R * f) ^ 5 < n₀ := by
  have hf : f ≤ R ^ (4 * c₀) := le_trans (Nat.le_mul_of_pos_right f he) hfe
  calc (R * f) ^ 5 = R ^ 5 * f ^ 5 := by ring
    _ ≤ R ^ 5 * (R ^ (4 * c₀)) ^ 5 := by gcongr
    _ = R ^ (20 * c₀ + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ R ^ (28 * c₀ + 7) := Nat.pow_le_pow_right hR (by omega)
    _ ≤ 128 * R ^ (28 * c₀ + 7) * V₁ * θ := by
        have : 1 ≤ 128 * V₁ * θ := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc R ^ (28 * c₀ + 7) = R ^ (28 * c₀ + 7) * 1 := by ring
          _ ≤ R ^ (28 * c₀ + 7) * (128 * V₁ * θ) := Nat.mul_le_mul_left _ this
          _ = 128 * R ^ (28 * c₀ + 7) * V₁ * θ := by ring
    _ < n₀ := hlarge

/-- `ω(R) ≤ R` (write-up: Step 8 of the proof of `prop:smallradical`, `ω(n) < R`). -/
theorem card_primeFactors_le_self (R : ℕ) : numPrimeFactors R ≤ R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [numPrimeFactors]
  calc numPrimeFactors R = R.primeFactors.card := rfl
    _ ≤ (Finset.Icc 1 R).card := by
        apply Finset.card_le_card
        intro ℓ hℓ
        rw [Finset.mem_Icc]
        exact ⟨(Nat.prime_of_mem_primeFactors hℓ).one_lt.le,
          Nat.le_of_dvd hR (Nat.dvd_of_mem_primeFactors hℓ)⟩
    _ = R := by simp

/-- **`3 ω(L) ≤ p^θ`** (write-up: Step 8 of the proof of `prop:smallradical`,
"`3 ω(L) = 3 ω(n) < 3R ≤ p^θ` by `eq:thetabound`"), for `L` whose prime factors divide `R`
and `M₀, M₁ ≥ 1`. -/
theorem three_mul_numPrimeFactors_le_pow {p R M₀ M₁ L : ℕ} (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hL : L.primeFactors ⊆ R.primeFactors) :
    3 * numPrimeFactors L ≤ p ^ locTheta p R M₀ M₁ := by
  have h1 : numPrimeFactors L ≤ R :=
    (Finset.card_le_card hL).trans (card_primeFactors_le_self R)
  have h2 : 32 * (R ^ 4 * M₀ ^ 8 * M₁ ^ 8) ≤ p ^ (locTheta p R M₀ M₁ - 2) := by
    have := le_pow_locTheta_sub_two hp R M₀ M₁
    rw [show 32 * (R ^ 4 * M₀ ^ 8 * M₁ ^ 8) = 32 * R ^ 4 * M₀ ^ 8 * M₁ ^ 8 by ring]
    exact this
  have h3 : R ≤ R ^ 4 * M₀ ^ 8 * M₁ ^ 8 := by
    have a : R ≤ R ^ 4 := Nat.le_self_pow (by norm_num) R
    have b : 1 ≤ M₀ ^ 8 * M₁ ^ 8 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc R ≤ R ^ 4 := a
      _ = R ^ 4 * 1 := by ring
      _ ≤ R ^ 4 * (M₀ ^ 8 * M₁ ^ 8) := Nat.mul_le_mul_left _ b
      _ = R ^ 4 * M₀ ^ 8 * M₁ ^ 8 := by ring
  have h4 : p ^ (locTheta p R M₀ M₁ - 2) ≤ p ^ locTheta p R M₀ M₁ :=
    Nat.pow_le_pow_right (by omega) (by omega)
  generalize R ^ 4 * M₀ ^ 8 * M₁ ^ 8 = X at h2 h3
  omega

/-- **The bound for `J₁`** (write-up: Step 8 of the proof of `prop:smallradical`,
`J₁ ≤ 2v + θ + 1`): if `M ≤ p^a` and `3ω ≤ p^a`, the least `J₁` with `p^{J₁} ≥ M + 3ω` is at
most `a + 1`. -/
theorem clog_add_three_mul_le {p M ω a : ℕ} (hp : 2 ≤ p) (hM : M ≤ p ^ a)
    (hω : 3 * ω ≤ p ^ a) : Nat.clog p (M + 3 * ω) ≤ a + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have : p ^ a * 2 ≤ p ^ a * p := Nat.mul_le_mul_left _ hp
  omega

/-- `x + 2y + θ + 2 ≤ 4 x y θ` for `x, y ≥ 1`, `θ ≥ 2` (write-up: Step 8 of the proof of
`prop:smallradical`). -/
theorem add_two_mul_add_add_two_le {x y θ : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hθ : 2 ≤ θ) :
    x + 2 * y + θ + 2 ≤ 4 * x * y * θ := by
  have h1 : x ≤ x * y * θ := by
    calc x = x * 1 * 1 := by ring
      _ ≤ x * y * θ := by gcongr; omega
  have h2 : 2 * y ≤ x * y * θ := by
    calc 2 * y = 1 * y * 2 := by ring
      _ ≤ x * y * θ := by gcongr
  have h3 : θ ≤ x * y * θ := by
    calc θ = 1 * 1 * θ := by ring
      _ ≤ x * y * θ := by gcongr
  have h4 : 2 ≤ x * y * θ := by
    calc 2 = 1 * 1 * 2 := by ring
      _ ≤ x * y * θ := by gcongr
  nlinarith

/-- **The conditions `eq:twistedhyp`** (write-up: Step 8 of the proof of
`prop:smallradical`). Let `p ≥ 128`, `p < R`, `L = R f`, `n₀ = f h`, `n = n₀ R`, `e ≥ 1`, `f e ≤
R^{4 c₀}`, `W ≤ 2h/(R³ f)` (`eq:Wsmall`), `L⁴ < n' ≤ L⁵` (`eq:nprime`), `J₁ ≤ 2 V₁ + θ + 1`, `θ ≥
2`, `V₁ ≥ 1` and `128 R^{28c₀+7} V₁ θ < n₀`. Then `48 L p (L+2) ≤ n'`, `16 L p (2W + e(n' + J₁ + 1))
≤ h`, and `L < n` (because `h ≥ n₀ R^{-4c₀} > 1`). -/
theorem twisted_conditions {p R f h e L n₀ n n' W J₁ V₁ θ c₀ : ℕ} (hp : 128 ≤ p) (hpR : p < R)
    (hL : L = R * f) (hn₀ : n₀ = f * h) (hn : n = n₀ * R) (he : 1 ≤ e)
    (hfe : f * e ≤ R ^ (4 * c₀)) (hW : W * R ^ 3 * f ≤ 2 * h) (hn'1 : L ^ 4 < n')
    (hn'2 : n' ≤ L ^ 5) (hJ₁ : J₁ ≤ 2 * V₁ + θ + 1) (hθ : 2 ≤ θ) (hV₁ : 1 ≤ V₁)
    (hlarge : 128 * R ^ (28 * c₀ + 7) * V₁ * θ < n₀) :
    48 * L * p * (L + 2) ≤ n' ∧ 16 * L * p * (2 * W + e * (n' + J₁ + 1)) ≤ h ∧ L < n := by
  have hR1 : 1 ≤ R := by omega
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, zero_mul] at hn₀; omega
    · exact h0
  have hf : f ≤ R ^ (4 * c₀) := le_trans (Nat.le_mul_of_pos_right f he) hfe
  have hLR : R ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_right R hf1
  have hpL : p ≤ L := by omega
  -- `h R^{4c₀} ≥ n₀`
  have hhn₀ : n₀ ≤ h * R ^ (4 * c₀) := by
    rw [hn₀, mul_comm h]
    exact Nat.mul_le_mul_right _ hf
  -- `h > 128 R^{24 c₀ + 7} V₁ θ`
  have hbig : 128 * R ^ (24 * c₀ + 7) * V₁ * θ < h := by
    have hpos : 0 < R ^ (4 * c₀) := by positivity
    have : 128 * R ^ (24 * c₀ + 7) * V₁ * θ * R ^ (4 * c₀) < h * R ^ (4 * c₀) := by
      calc 128 * R ^ (24 * c₀ + 7) * V₁ * θ * R ^ (4 * c₀)
          = 128 * R ^ (28 * c₀ + 7) * V₁ * θ := by ring
        _ < n₀ := hlarge
        _ ≤ h * R ^ (4 * c₀) := hhn₀
    exact Nat.lt_of_mul_lt_mul_right this
  refine ⟨?_, ?_, ?_⟩
  · -- `48 L p (L + 2) ≤ 96 L³ ≤ L⁴ < n'`
    have hL96 : 96 ≤ L := by omega
    calc 48 * L * p * (L + 2) ≤ 48 * L * L * (2 * L) := by gcongr; omega
      _ = 96 * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_right _ hL96
      _ = L ^ 4 := by ring
      _ ≤ n' := hn'1.le
  · -- the two halves
    have hA : 2 * (16 * L * p * (2 * W)) ≤ h := by
      -- multiply by `R²`
      have hR2 : 128 * p ≤ R ^ 2 := by nlinarith
      have key : 2 * (16 * L * p * (2 * W)) * R ^ 2 ≤ h * R ^ 2 := by
        calc 2 * (16 * L * p * (2 * W)) * R ^ 2 = 64 * p * (W * R ^ 3 * f) := by
              rw [hL]; ring
          _ ≤ 64 * p * (2 * h) := Nat.mul_le_mul_left _ hW
          _ = (128 * p) * h := by ring
          _ ≤ R ^ 2 * h := Nat.mul_le_mul_right _ hR2
          _ = h * R ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right key (by positivity)
    have hB : 2 * (16 * L * p * (e * (n' + J₁ + 1))) ≤ h := by
      have hLe : L * e ≤ R ^ (4 * c₀ + 1) := by
        rw [hL, pow_succ, mul_assoc, mul_comm R]
        exact Nat.mul_le_mul_right _ hfe
      have hn'R : n' ≤ R ^ (20 * c₀ + 5) := by
        calc n' ≤ L ^ 5 := hn'2
          _ ≤ (R * R ^ (4 * c₀)) ^ 5 := by rw [hL]; gcongr
          _ = R ^ (20 * c₀ + 5) := by rw [← pow_succ', ← pow_mul]; ring_nf
      have hx : 1 ≤ R ^ (20 * c₀ + 5) := Nat.one_le_pow _ _ (by omega)
      have hsum : n' + J₁ + 1 ≤ 4 * R ^ (20 * c₀ + 5) * V₁ * θ := by
        have := add_two_mul_add_add_two_le hx hV₁ hθ
        omega
      calc 2 * (16 * L * p * (e * (n' + J₁ + 1))) = 32 * (L * e) * p * (n' + J₁ + 1) := by ring
        _ ≤ 32 * R ^ (4 * c₀ + 1) * R * (4 * R ^ (20 * c₀ + 5) * V₁ * θ) := by
            gcongr
        _ = 128 * R ^ (24 * c₀ + 7) * V₁ * θ := by
            rw [show 24 * c₀ + 7 = (4 * c₀ + 1) + 1 + (20 * c₀ + 5) by ring, pow_add, pow_add,
              pow_one]
            ring
        _ ≤ h := hbig.le
    have : 16 * L * p * (2 * W + e * (n' + J₁ + 1)) =
        16 * L * p * (2 * W) + 16 * L * p * (e * (n' + J₁ + 1)) := by ring
    omega
  · -- `L < n = L h` since `h > 1`
    have hh : 2 ≤ h := by
      have : 128 ≤ 128 * R ^ (24 * c₀ + 7) * V₁ * θ := by
        have : 1 ≤ R ^ (24 * c₀ + 7) * V₁ * θ := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
      omega
    have hnL : n = L * h := by rw [hn, hn₀, hL]; ring
    rw [hnL]
    have hL1 : 1 ≤ L := by omega
    nlinarith

end DembowskiOstrom.SmallRadical
