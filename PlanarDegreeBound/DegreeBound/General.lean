module

public import PlanarDegreeBound.Arithmetic.Stickelberger
public import PlanarDegreeBound.DegreeBound.Abstract
public import PlanarDegreeBound.FiniteField.CharacteristicTwo

@[expose] public section

/-!
# The general degree bound

The degree bound of Beierle and Beyne (write-up: [BB25], quoted in `overview.tex`,
proof of `prop:reduction`, part (A3)): if `F` is planar on `𝔽_{p^n}` and `G ≠ 0`, then
`2 d_alg(G ∘ F) ≤ 2 d_alg(G) + n(p-1)` (`degreeBound`).

For odd `p` (`degreeBound_odd`) the abstract theorem of `DegreeBound.Abstract` is applied
to the concrete arithmetic package of `Arithmetic.Cyclotomic`.  For `p = 2` there are no
planar functions (`FiniteField.CharacteristicTwo`).
-/

namespace PlanarDegreeBound

universe u

theorem degreeBound_odd
    {p n : ℕ} {K : Type u}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p]
    (hpodd : Odd p) (hn : 0 < n) (hcard : HasFieldOrder p n K)
    {F G : K → K} (hF : Planar.IsPlanar F) (hG : G ≠ 0) :
    DegreeBoundInequality p n F G :=
  degreeBound_under_setup
    (Arithmetic.concretePackage hn hcard hpodd)
    (Arithmetic.concretePackage_stickelberger hn hcard hpodd)
    hn hcard hF hG

/-- General algebraic-degree bound for composition with a planar function. -/
theorem degreeBound
    {p n : ℕ} {K : Type u}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p]
    (hn : 0 < n) (hcard : HasFieldOrder p n K)
    {F G : K → K} (hF : Planar.IsPlanar F) (hG : G ≠ 0) :
    DegreeBoundInequality p n F G := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with hp2 | hpodd
  · subst p
    exact (not_isPlanar_charTwo F hF).elim
  · exact degreeBound_odd hpodd hn hcard hF hG

end PlanarDegreeBound
