module

public import DembowskiOstrom.Basic.CyclicPolyAPI
public import DembowskiOstrom.Fourier.Basic

@[expose] public section

/-!
# The classes `ℛ_n(k,r)` and `ℛ_n^*(k,r)`

Write-up: `primefactors.tex`, beginning of the chapter: `def:classR` and the remark after
it ("These sets are finite, and `ℛ_n^*(k,r)` contains the unit element").  Also two
auxiliary facts used in the proof of `prop:largeE`: the existence of an element of
`ℛ_n^*(k,r)` at which `E_T(dA(p))` is minimal, and the inclusion `𝒜(B) ⊆ ℛ_n(k,r)`
("The hypothesis `eq:largeE`").

The coefficient bound `r` is a natural number (in the applications `r = p^c`).
-/

namespace DembowskiOstrom

open CyclicPoly

/-- `ℛ_n(k,r)` (write-up: `def:classR`, primefactors.tex): the elements of `ℛ_n` that have
at most `k` terms and all of whose coefficients have absolute value at most `r`. -/
def classR (n k r : ℕ) : Set (CyclicPoly n) :=
  {A | numTerms A ≤ k ∧ ∀ a, |A.coeff a| ≤ (r : ℤ)}

/-- `ℛ_n^*(k,r)` (write-up: `def:classR`, primefactors.tex): the elements `A ∈ ℛ_n(k,r)`
with `A(p) ≠ 0` in `ℤ/N_nℤ`. -/
def classRStar (p n k r : ℕ) : Set (CyclicPoly n) :=
  {A | A ∈ classR n k r ∧ evalAtP p n A ≠ 0}

variable {p n : ℕ}

/-- `ℛ_n(k,r)` is monotone in `k` and `r`. -/
theorem classR_mono {k k' r r' : ℕ} (hk : k ≤ k') (hr : r ≤ r') :
    classR n k r ⊆ classR n k' r' := by
  rintro A ⟨hA, hc⟩
  exact ⟨hA.trans hk, fun a => (hc a).trans (by exact_mod_cast hr)⟩

/-- `ℛ_n^*(k,r) ⊆ ℛ_n(k,r)`. -/
theorem classRStar_subset_classR (k r : ℕ) : classRStar p n k r ⊆ classR n k r :=
  fun _ hA => hA.1

/-- **`ℛ_n(k,r)` is finite** (write-up: remark after `def:classR`). -/
theorem classR_finite [NeZero n] (k r : ℕ) : (classR n k r).Finite := by
  let e : CyclicPoly n ≃ (ZMod n → ℤ) :=
    AddMonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite
  have hpi : (Set.pi Set.univ fun _ : ZMod n => Set.Icc (-(r : ℤ)) r).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hpi.preimage e.injective.injOn).subset ?_
  intro A hA
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro a
  have h2 : e A a = A.coeff a := rfl
  rw [h2]
  exact abs_le.mp (hA.2 a)

/-- **`ℛ_n^*(k,r)` is finite** (write-up: remark after `def:classR`). -/
theorem classRStar_finite [NeZero n] (k r : ℕ) : (classRStar p n k r).Finite :=
  (classR_finite k r).subset (classRStar_subset_classR k r)

/-- **The unit element lies in `ℛ_n^*(k,r)`** (write-up: remark after
`def:classR`).  For `k, r ≥ 1`; `p ≥ 3` and `n ≥ 1` make `N_n ≥ 2`, so that
`1(p) = 1 ≠ 0`. -/
theorem one_mem_classRStar [NeZero n] (hp : 3 ≤ p) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (1 : CyclicPoly n) ∈ classRStar p n k r := by
  have h1 : (1 : CyclicPoly n) = monomial 0 1 := rfl
  refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
  · rw [h1]; exact (numTerms_monomial_le 0 1).trans hk
  · rw [h1]
    unfold monomial
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · simp only [abs_one]; exact_mod_cast hr
    · simp
  · rw [evalAtP_one]
    have : Fact (1 < p ^ n - 1) := ⟨by
      have : p ≤ p ^ n := Nat.le_self_pow (NeZero.ne n) p
      omega⟩
    exact one_ne_zero

/-- **A minimum of `E_T(dA(p))` over `ℛ_n^*(k,r)`** (write-up: proof of `prop:largeE`,
"let `A_1 ∈ ℛ_n^*(k,p^c)` be an element with `E_p(dA_1(p)) = L`"). -/
theorem exists_energy_le_of_mem_classRStar [NeZero n] (hp : 3 ≤ p) {k r : ℕ} (hk : 1 ≤ k)
    (hr : 1 ≤ r) (T : ℝ) (d : ZMod (p ^ n - 1)) :
    ∃ A₁ ∈ classRStar p n k r, ∀ A ∈ classRStar p n k r,
      energy p n T (d * evalAtP p n A₁) ≤ energy p n T (d * evalAtP p n A) :=
  Set.exists_min_image _ _ (classRStar_finite k r) ⟨1, one_mem_classRStar hp hk hr⟩

/-- **`𝒜(B) ⊆ ℛ_n(k,r)`** for `k ≥ 7` and `B + 6 ≤ r` (write-up: proof of `prop:largeE`,
"The hypothesis `eq:largeE`": an element of `𝒜(⌈L⌉)` has at most `7` terms and
coefficients of absolute value at most `⌈L⌉ + 6`). -/
theorem classA_subset_classR {k r : ℕ} {B : ℝ} (hk : 7 ≤ k) (hB : B + 6 ≤ r) :
    classA n B ⊆ classR n k r := by
  intro A hA
  refine ⟨(numTerms_le_seven_of_mem_classA hA).trans hk, fun a => ?_⟩
  have h := (abs_coeff_le_of_mem_classA hA a).trans hB
  rw [← Int.cast_abs] at h
  exact_mod_cast h

end DembowskiOstrom
