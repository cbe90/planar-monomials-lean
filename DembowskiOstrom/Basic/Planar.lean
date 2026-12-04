module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Planar functions

`IsPlanarFn` is definitionally the predicate `DembowskiOstrom.IsPlanar` of
`Challenge.lean`/`Solution.lean`.  It has a different name because
`Solution.lean` must declare `IsPlanar` itself (Palomar/comparator compares the
two declarations), and `Solution.lean` imports this library.

Note: `PlanarDegreeBound` uses the normalised variant `Planar.IsPlanar`
(`x ↦ f (x + a) - f x - f a`), which is equivalent (translate the outputs).
-/

namespace DembowskiOstrom

/-- A function is planar if every nonzero shift gives a bijective difference map.
(Same body as `DembowskiOstrom.IsPlanar` in `Challenge.lean`.) -/
def IsPlanarFn {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ a ≠ (0 : F), Function.Bijective (fun x : F ↦ f (x + a) - f x)

end DembowskiOstrom
