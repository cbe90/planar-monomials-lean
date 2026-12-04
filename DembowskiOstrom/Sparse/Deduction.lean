module

public import DembowskiOstrom.Sparse.SmallE
public import DembowskiOstrom.Sparse.FewTerms

@[expose] public section

/-!
# From a small value of `E_{p^K}` to a sparse relation

Write-up: `sparse.tex`, Section "Proof of Theorem `thm:sparse`", the proof of
`thm:sparse` (after `lem:fewterms`).  `exists_isSparseRelation_of_energy_lt` is the body of
that proof for a fixed element `A`; the theorem `exists_sparseRelation`
(`Sparse/SparseRelations.lean`) follows by combining it with `exists_smallE`
(`C₁ = ⌈4C_*⌉`, `p₁ = p_*`).
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- `2j ≤ 2^j`. -/
theorem two_mul_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have := Nat.lt_two_pow_self (n := j - 1)
    have h : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
    omega

/-- **The sparse relation** (write-up: proof of `thm:sparse`).  Let `p ≥ 64` be prime,
`n > p`, `C ≥ 8`, `C₁ ∈ ℕ` with `C₁ ≥ 4C`, and `A ∈ 𝒜^*(n⁴)` with `E_{p^K}(dA(p)) < C K²`.
Then `(A, B)` is a `C₁`-sparse relation for `d` for some `B` (obtained from
`lem:fewterms` applied to `y = dA(p)`). -/
theorem exists_isSparseRelation_of_energy_lt [NeZero n] (_hp : p.Prime) (hp64 : 64 ≤ p)
    (hn : p < n) {d : ZMod (p ^ n - 1)} {C : ℝ} (hC : 8 ≤ C) {C₁ : ℕ} (hC₁ : 4 * C ≤ C₁)
    {A : CyclicPoly n} (hA : A ∈ classAStar p n ((n : ℝ) ^ 4))
    (hE : energy p n ((p : ℝ) ^ sparsityParam p n) (d * evalAtP p n A) <
      C * (sparsityParam p n : ℝ) ^ 2) :
    ∃ B : CyclicPoly n, IsSparseRelation p n C₁ d A B := by
  set K := sparsityParam p n with hKdef
  have hp2 : 2 ≤ p := by omega
  obtain ⟨hlam, hK7, hK4, hK8, hpK⟩ := sparsityParam_bounds hp2 hn
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp64
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- `2K - 1 ≤ n`
  have hKn : 2 * K - 1 ≤ n := by
    set lam := Real.logb p n
    have h1 : (1 : ℝ) + lam * 63 ≤ (1 + 63) ^ lam :=
      one_add_mul_self_le_rpow_one_add (by norm_num) hlam.le
    have h2 : ((1 : ℝ) + 63) ^ lam ≤ (p : ℝ) ^ lam :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
    have h3 : (p : ℝ) ^ lam = n := Real.rpow_logb (by linarith) (by
      have : (1 : ℝ) < p := by linarith
      linarith) hnR
    have h4 : ((2 * K - 1 : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    exact_mod_cast h4
  obtain ⟨B, hBv, hBt, hBc⟩ := exists_sparse_rep_of_energy_le (by omega) (by omega : 1 ≤ K) hKn
    (by linarith : (0 : ℝ) < C) hE.le
  have hC₁32 : 32 ≤ C₁ := by
    have : (32 : ℝ) ≤ C₁ := by linarith
    exact_mod_cast this
  set M := C₁ * K with hM
  have hBM : numTerms B ≤ M := by
    have : (numTerms B : ℝ) ≤ (M : ℝ) := by
      rw [hM]; push_cast
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  refine ⟨B, hBv.symm, hA.2, numTerms_le_seven_of_mem_classA hA.1, hBM, ?_⟩
  -- the size of the relation
  have hA1 : l1Norm A ≤ p ^ K := by
    have h1 := l1Norm_le_of_mem_classA hA.1
    have h2 : (2 : ℝ) * n ^ 4 ≤ (p : ℝ) ^ (K - 2) := by exact_mod_cast hpK
    have h3 : (p : ℝ) ^ K = (p : ℝ) ^ (K - 2) * (p : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    have h5 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have h6 : (0 : ℝ) ≤ (p : ℝ) ^ (K - 2) := by positivity
    have : (l1Norm A : ℝ) ≤ (p : ℝ) ^ K := by
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left h5 h6]
    exact_mod_cast this
  have hB1 : l1Norm B ≤ M * p ^ (2 * K - 1) := by
    refine (l1Norm_le_numTerms_mul (M := p ^ (2 * K - 1)) (fun a => by
      have := hBc a; exact_mod_cast this)).trans ?_
    exact Nat.mul_le_mul_right _ hBM
  have hM4 : 4 * K ≤ M := by rw [hM]; nlinarith
  have hMj : M ≤ p ^ (M - 2 * K) := by
    have h2 := two_mul_le_two_pow (M - 2 * K)
    have h3 : 2 ^ (M - 2 * K) ≤ p ^ (M - 2 * K) := Nat.pow_le_pow_left hp2 _
    omega
  have hpM : p ^ (M - 2 * K) * p ^ (2 * K - 1) = p ^ (M - 1) := by
    rw [← pow_add]; congr 1; omega
  have hKM : p ^ K ≤ p ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfin : 2 * p ^ (M - 1) ≤ p ^ M := by
    have : p ^ M = p * p ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this]
    exact Nat.mul_le_mul_right _ (by omega)
  calc l1Norm A + l1Norm B ≤ p ^ K + M * p ^ (2 * K - 1) := add_le_add hA1 hB1
    _ ≤ p ^ (M - 1) + p ^ (M - 2 * K) * p ^ (2 * K - 1) :=
        add_le_add hKM (Nat.mul_le_mul_right _ hMj)
    _ = 2 * p ^ (M - 1) := by rw [hpM]; ring
    _ ≤ p ^ M := hfin

end DembowskiOstrom
