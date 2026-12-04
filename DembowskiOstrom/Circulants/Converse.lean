module

public import DembowskiOstrom.Circulants.Setting
public import DembowskiOstrom.Configurations.FracIneq

@[expose] public section

/-!
# The converse of the circulant theorem

Write-up: `circulants.tex`, Section "Proof of Theorem `thm:circulant` and its
converse", label `prop:converse` (with `eq:pairineq`); also the remark after
`thm:circulant` in `overview.tex`.

`S^a + S^b` satisfies `eq:test`/`eq:circ`, without any hypothesis on the size or the
determinant.  The statements are given for an arbitrary finite abelian group `G` (the
proof is the same as for `ℤ/tℤ`), since `lifting.tex` uses `prop:converse` for
circulants on a finite cyclic group `G`.
-/

namespace DembowskiOstrom

/-- **The pair inequality** (write-up: `eq:pairineq` in the proof of `prop:converse`,
circulants.tex).  For non-integers `ξ, ξ'`:
`{-(ξ + ξ')} + ({ξ} + {ξ'})/2 ≥ 1/2`; derived from `lem:fracineq`(b) (digits.tex,
`fract_add_le_half`).  Only `ξ ∉ ℤ` is needed. -/
theorem half_le_fract_neg_add_add_half (ξ ξ' : ℝ) (hξ : ∀ m : ℤ, ξ ≠ m) :
    1 / 2 ≤ Int.fract (-(ξ + ξ')) + (Int.fract ξ + Int.fract ξ') / 2 := by
  have hf : 0 < Int.fract ξ := by
    refine lt_of_le_of_ne (Int.fract_nonneg ξ) fun h => ?_
    exact hξ ⌊ξ⌋ (by linarith [Int.self_sub_floor ξ])
  have hf' := Int.fract_nonneg ξ'
  by_cases hs : Int.fract (ξ + ξ') = 0
  · rw [Int.fract_neg_eq_zero.2 hs]
    rcases Int.fract_add_eq_or ξ ξ' with h | h <;> linarith
  · rw [Int.fract_neg hs]
    linarith [fract_add_le_half ξ ξ']

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Converse of the circulant theorem** (write-up: `prop:converse`,
circulants.tex; used in `lifting.tex` for circulants on a finite cyclic group).  For
`Γ = S^a + S^b` and every `x ∈ ℝ^G` none of whose coordinates is an integer,
`ht(x) + ht(-Γ x) ≥ 1/2`.  Stated for any finite abelian group `G`. -/
theorem half_le_realHeight_add_realHeight_neg_shift_add_shift (a b : G) (x : G → ℝ)
    (hx : ∀ g, ∀ m : ℤ, x g ≠ m) :
    1 / 2 ≤ realHeight x + realHeight (-(shift a x + shift b x)) := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) =>
    show (1 : ℝ) ≤ Int.fract (-(x (g + a) + x (g + b))) + Int.fract (-(x (g + a) + x (g + b)))
        + Int.fract (x (g + a)) + Int.fract (x (g + b)) by
      linarith [half_le_fract_neg_add_add_half (x (g + a)) (x (g + b)) (hx _)]
  have ha : ∑ g, Int.fract (x (g + a)) = ∑ g, Int.fract (x g) :=
    Equiv.sum_comp (Equiv.addRight a) fun g => Int.fract (x g)
  have hb : ∑ g, Int.fract (x (g + b)) = ∑ g, Int.fract (x g) :=
    Equiv.sum_comp (Equiv.addRight b) fun g => Int.fract (x g)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ha, hb,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold realHeight
  simp only [Pi.neg_apply, Pi.add_apply, shift]
  rw [← add_div, le_div_iff₀ hcard]
  linarith

/-- **`S^a + S^b` satisfies `eq:test`** (write-up: `prop:converse`, "in
particular" part, circulants.tex).  If the integral circulant with coefficients `c`
is `S^a + S^b`, then `ht(x) + ht(-Γ x) ≥ 1/2` for every `Γ`-generic `x ∈ ℝ^G`. -/
theorem circulant_test_of_eq_shift_add_shift (c : G → ℤ) (a b : G)
    (hc : ∀ x : G → ℝ, circulant c x = shift a x + shift b x) :
    ∀ x : G → ℝ, IsGeneric c x → 1 / 2 ≤ realHeight x + realHeight (-(circulant c x)) := by
  intro x hx
  rw [hc]
  exact half_le_realHeight_add_realHeight_neg_shift_add_shift a b x fun g => (hx g).1

/-- **`S^a + S^b` satisfies `eq:circ`** (write-up: `prop:converse`, "in
particular" part, in the form of the hypothesis of `thm:circulant`, circulants.tex). -/
theorem circulant_circ_of_eq_shift_add_shift {t : ℕ} [NeZero t] (c : ZMod t → ℤ)
    (a b : ZMod t) (hc : ∀ x : ZMod t → ℝ, circulant c x = shift a x + shift b x) :
    ∀ x : ZMod t → ℝ, IsGeneric c x →
      (t : ℝ) / 2 ≤ ∑ g, Int.fract (x g) + ∑ g, Int.fract (-(circulant c x g)) := by
  intro x hx
  exact (half_le_realHeight_add_iff c x).1 (circulant_test_of_eq_shift_add_shift c a b hc x hx)

end DembowskiOstrom
