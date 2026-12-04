module

public import DembowskiOstrom.Circulants.Invertibility
public import DembowskiOstrom.Circulants.Reduction
public import DembowskiOstrom.Circulants.TwoShifts

@[expose] public section

/-!
# Proof of the circulant theorem for invertible circulants

Write-up: `circulants.tex`, Section "Proof of Theorem `thm:circulant` and its converse"
(the proof of `thm:circulant` after invertibility has been established).

For an `InvertibleCirculantSetting`: reduce to full support (`lem:coset`,
`lem:reduction`), apply `lem:halves` and `lem:twoshifts` to the reduced circulant `Γ̄`,
and lift back with `lem:reduction`(c).  The deduction of `circulant_theorem` itself
(conversion of `eq:circ` to `eq:test`, invertibility via `lem:singular`, construction of
`α` via `lem:commutant`) is in `CirculantTheorem.lean`.
-/

namespace DembowskiOstrom

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- **Circulant theorem, invertible case** (write-up: proof of `thm:circulant`,
Section "Proof of Theorem `thm:circulant` and its converse", circulants.tex).  Under
the standing assumptions, if `Γ` is invertible then `Γ = S^a + S^b`. -/
theorem exists_shift_add_shift :
    ∃ a b : ZMod t, ∀ x : ZMod t → ℝ, circulant S.c x = shift a x + shift b x := by
  obtain ⟨hs, k₀, hk₀⟩ := S.exists_isSupportCoset
  have : NeZero S.invSupportCard := ⟨S.odd_invSupportCard.pos.ne'⟩
  obtain ⟨S', hc, -, hfull⟩ := S.exists_reducedSetting hs hk₀
  obtain ⟨a, b, hab⟩ :=
    S'.exists_shift_add_shift_of_alpha_eq_half (S'.alpha_eq_half_or_eq_neg_half hfull)
  rw [hc] at hab
  exact ⟨_, _, S.circulant_eq_shift_add_shift_of_reduced hs hk₀ a b hab⟩

end InvertibleCirculantSetting

end DembowskiOstrom
