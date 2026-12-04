module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Bonferroni inequalities

Write-up: `fourier.tex`, Section "The modified random element", `lem:bonferroni` and its
proof; the general inequalities are quoted as `eq:bonferroni` in `primefactors.tex`.

For a finite set `I` and numbers `0 ≤ v_l ≤ 1`, `σ_j(I) = ∑_{J ⊆ I, |J| = j} ∏_{l ∈ J} v_l`
and `B_r(I) = ∑_{j ≤ r} (-1)^j σ_j(I)` (`bonferroniSum`).  Subsets with `j` elements are
enumerated by `Finset.powersetCard j I`.
-/

namespace DembowskiOstrom

variable {α : Type*} [DecidableEq α]

/-- `B_r(I) = ∑_{j=0}^{r} (-1)^j σ_j(I)`, `σ_j(I) = ∑_{|J| = j, J ⊆ I} ∏_{l ∈ J} v_l`
(write-up: proof of `lem:bonferroni`). -/
def bonferroniSum (I : Finset α) (v : α → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ∑ J ∈ I.powersetCard j, ∏ l ∈ J, v l

/-- `σ_{j+1}(I ∪ {a}) = σ_{j+1}(I) + v_a σ_j(I)` for `a ∉ I` (write-up: proof of
`lem:bonferroni`). -/
theorem sum_powersetCard_succ_insert (I : Finset α) (v : α → ℝ) {a : α} (ha : a ∉ I)
    (j : ℕ) :
    ∑ J ∈ (insert a I).powersetCard (j + 1), ∏ l ∈ J, v l =
      ∑ J ∈ I.powersetCard (j + 1), ∏ l ∈ J, v l +
        v a * ∑ J ∈ I.powersetCard j, ∏ l ∈ J, v l := by
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have : a ∉ J := fun h => ha ((Finset.mem_powersetCard.mp hJ).1 h)
      rw [Finset.prod_insert this]
    · intro J hJ J' hJ' h
      have h1 : a ∉ J := fun h' => ha ((Finset.mem_powersetCard.mp hJ).1 h')
      have h2 : a ∉ J' := fun h' => ha ((Finset.mem_powersetCard.mp hJ').1 h')
      have := congrArg (fun s => s.erase a) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro J hJ hJ'
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hJ'
    exact ha ((Finset.mem_powersetCard.mp hJ).1 (Finset.mem_insert_self a K))

/-- `B_{r+1}(I ∪ {a}) = B_{r+1}(I) - v_a B_r(I)` for `a ∉ I` (write-up: proof of
`lem:bonferroni`). -/
theorem bonferroniSum_insert (I : Finset α) (v : α → ℝ) {a : α} (ha : a ∉ I) (r : ℕ) :
    bonferroniSum (insert a I) v (r + 1) =
      bonferroniSum I v (r + 1) - v a * bonferroniSum I v r := by
  unfold bonferroniSum
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (r + 1)]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, pow_zero,
    one_mul]
  simp_rw [sum_powersetCard_succ_insert I v ha]
  have : ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (j + 1) *
      (∑ J ∈ I.powersetCard (j + 1), ∏ l ∈ J, v l + v a * ∑ J ∈ I.powersetCard j, ∏ l ∈ J, v l) =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (j + 1) * ∑ J ∈ I.powersetCard (j + 1), ∏ l ∈ J, v l -
        v a * ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * ∑ J ∈ I.powersetCard j, ∏ l ∈ J, v l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

/-- The Bonferroni inequalities of both parities (write-up: proof of `lem:bonferroni`). -/
theorem bonferroniSum_le_and_ge (v : α → ℝ) (I : Finset α)
    (hv : ∀ l ∈ I, 0 ≤ v l ∧ v l ≤ 1) (r : ℕ) :
    (Odd r → bonferroniSum I v r ≤ ∏ l ∈ I, (1 - v l)) ∧
      (Even r → ∏ l ∈ I, (1 - v l) ≤ bonferroniSum I v r) := by
  induction I using Finset.induction_on generalizing r with
  | empty =>
    have : bonferroniSum (∅ : Finset α) v r = 1 := by
      unfold bonferroniSum
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
        rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp]
      simp
    simp [this]
  | insert a I ha ih =>
    have hvI : ∀ l ∈ I, 0 ≤ v l ∧ v l ≤ 1 := fun l hl => hv l (Finset.mem_insert_of_mem hl)
    have hva := hv a (Finset.mem_insert_self a I)
    rw [Finset.prod_insert ha]
    have hP0 : 0 ≤ ∏ l ∈ I, (1 - v l) := Finset.prod_nonneg fun l hl => by linarith [hvI l hl]
    have hP1 : ∏ l ∈ I, (1 - v l) ≤ 1 :=
      Finset.prod_le_one₀ (fun l hl => by linarith [hvI l hl]) (fun l hl => by linarith [hvI l hl])
    rcases r with _ | r
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have : bonferroniSum (insert a I) v 0 = 1 := by simp [bonferroniSum]
      rw [this]
      nlinarith [hva.1, hva.2]
    · rw [bonferroniSum_insert I v ha r]
      have h1 := ih hvI (r + 1)
      have h2 := ih hvI r
      constructor
      · intro hodd
        have hr : Even r := by
          rw [Nat.odd_iff] at hodd
          rw [Nat.even_iff]
          omega
        have a1 := h1.1 hodd
        have a2 := h2.2 hr
        nlinarith [hva.1]
      · intro heven
        have hr : Odd r := by
          rw [Nat.even_iff] at heven
          rw [Nat.odd_iff]
          omega
        have a1 := h1.2 heven
        have a2 := h2.1 hr
        nlinarith [hva.1]

/-- **Bonferroni inequality, odd order** (write-up: proof of
`lem:bonferroni`; `eq:bonferroni` in `primefactors.tex`): `B_r(I) ≤ ∏_{l ∈ I} (1 - v_l)`
for odd `r`. -/
theorem bonferroniSum_le_prod_of_odd (I : Finset α) (v : α → ℝ)
    (hv : ∀ l ∈ I, 0 ≤ v l ∧ v l ≤ 1) {r : ℕ} (hr : Odd r) :
    bonferroniSum I v r ≤ ∏ l ∈ I, (1 - v l) := by
  exact (bonferroniSum_le_and_ge v I hv r).1 hr

/-- **Bonferroni inequality, even order** (write-up: proof of
`lem:bonferroni`; `eq:bonferroni` in `primefactors.tex`): `∏_{l ∈ I} (1 - v_l) ≤ B_r(I)`
for even `r`. -/
theorem prod_le_bonferroniSum_of_even (I : Finset α) (v : α → ℝ)
    (hv : ∀ l ∈ I, 0 ≤ v l ∧ v l ≤ 1) {r : ℕ} (hr : Even r) :
    ∏ l ∈ I, (1 - v l) ≤ bonferroniSum I v r := by
  exact (bonferroniSum_le_and_ge v I hv r).2 hr

/-- **Bonferroni at order three** (write-up: `lem:bonferroni`):
`|∏_{l∈I}(1 - v_l) - 1 + ∑_l v_l - ∑_{{l,l'}} v_l v_{l'}| ≤ ∑_{{l,l',l''}} v_l v_{l'} v_{l''}`. -/
theorem abs_prod_one_sub_sub_le (I : Finset α) (v : α → ℝ)
    (hv : ∀ l ∈ I, 0 ≤ v l ∧ v l ≤ 1) :
    |∏ l ∈ I, (1 - v l) - 1 + ∑ l ∈ I, v l - ∑ J ∈ I.powersetCard 2, ∏ l ∈ J, v l| ≤
      ∑ J ∈ I.powersetCard 3, ∏ l ∈ J, v l := by
  have h3 := (bonferroniSum_le_and_ge v I hv 3).1 ⟨1, rfl⟩
  have h2 := (bonferroniSum_le_and_ge v I hv 2).2 ⟨1, rfl⟩
  have e2 : bonferroniSum I v 2 =
      1 - ∑ l ∈ I, v l + ∑ J ∈ I.powersetCard 2, ∏ l ∈ J, v l := by
    simp [bonferroniSum, Finset.sum_range_succ, Finset.powersetCard_one]
    ring
  have e3 : bonferroniSum I v 3 =
      bonferroniSum I v 2 - ∑ J ∈ I.powersetCard 3, ∏ l ∈ J, v l := by
    simp only [bonferroniSum, Finset.sum_range_succ]
    ring
  rw [abs_le]
  constructor <;> linarith

end DembowskiOstrom
