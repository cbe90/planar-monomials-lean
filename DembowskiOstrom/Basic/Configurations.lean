module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import DembowskiOstrom.Basic.Circle
public import DembowskiOstrom.Basic.Exponents

@[expose] public section

/-!
# Configurations, digits, heights and the height inequality

Write-up: the definitions of `digits.tex` (Chapter "Digit sums and admissible exponents")
that are shared by the lifting, strip, criterion and small-radical chapters,
together with circulants (`overview.tex`, Section "Integral circulants and the
lifting theorem").

* `configurations p σ` is `H_{G,σ}`, the group of `p`-configurations
  (`def:configuration`); `shift a` is `S^a`; `pullback π` is `π^*`.
* `toConfig p n z` is `x_n(z) = (p^g ⟨z⟩ / N_n mod 1)_{g ∈ ℤ/nℤ}`.
* `digit p x g` is the digit `D_g(x)` (`def:digit`), `value p σ a` the value
  `Λ(a)` of a bounded integer family (`def:value`), `elementaryConfig` is `u^{(j)}`
  (`def:elementary`).
* `familyHeight`, `realHeight` are heights (`def:heightconf`); `fracLower`,
  `fracUpper` the minorant/majorant of the fractional part (`def:smoothed`);
  `HeightIneqWithDefect` is `def:defect`.
* `multGraph p n d` is the graph `U_d` of multiplication by `d`.
* `circulant c` is the circulant `Γ = ∑_a c_a S^a`.
-/

namespace DembowskiOstrom

section General

variable {G : Type*} [AddCommGroup G]

/-- The shift `S^a`: `(S^a x)_g = x_{g+a}`.  Used on `(ℝ/ℤ)^G`, `ℝ^G` and `ℤ^G`. -/
def shift {α : Type*} (a : G) (x : G → α) : G → α :=
  fun g => x (g + a)

/-- The pullback `π^* x' = (x'_{π(g)})_{g ∈ G}` along a homomorphism `π : G → G'`. -/
def pullback {G' α : Type*} [AddCommGroup G'] (π : G →+ G') (x : G' → α) : G → α :=
  fun g => x (π g)

/-- `H_{G,σ}`: the group of `p`-configurations on `(G, σ)`, i.e. of families
`x : G → ℝ/ℤ` with `p x_g = x_{g+σ}` for all `g`. -/
def configurations (p : ℕ) (σ : G) : AddSubgroup (G → UnitAddCircle) where
  carrier := {x | ∀ g, p • x g = x (g + σ)}
  add_mem' := by
    intro x y hx hy g
    simp only [Set.mem_ofPred_eq] at hx hy
    simp [smul_add, hx g, hy g]
  zero_mem' := by
    intro g
    simp
  neg_mem' := by
    intro x hx g
    simp only [Set.mem_ofPred_eq] at hx
    simp [smul_neg, hx g]

/-- The digit `D_g(x)` of a configuration at `g` (`def:digit`).  The write-up
defines `D_g(x) = p {x_g} - {x_{g+σ}}`; by `lem:digits`(a) this equals
`⌊p {x_g}⌋` for configurations, which is the form used here. -/
noncomputable def digit (p : ℕ) (x : G → UnitAddCircle) (g : G) : ℤ :=
  ⌊(p : ℝ) * frac (x g)⌋

/-- `λ_g(a) = ∑_{k ≥ 0} a_{g + kσ} p^{-k-1}` for a bounded family of integers `a`
(`def:value`).  (For unbounded families the series may diverge and `tsum`
returns `0`; all lemmas assume boundedness.) -/
noncomputable def valueAt (p : ℕ) (σ : G) (a : G → ℤ) (g : G) : ℝ :=
  ∑' k : ℕ, (a (g + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹

/-- The value `Λ(a) ∈ (ℝ/ℤ)^G` of a bounded family of integers (`def:value`). -/
noncomputable def value (p : ℕ) (σ : G) (a : G → ℤ) : G → UnitAddCircle :=
  fun g => (valueAt p σ a g : UnitAddCircle)

open Classical in
/-- The elementary configuration `u^{(j)} = Λ(δ^{(j)})` (`def:elementary`). -/
noncomputable def elementaryConfig (p : ℕ) (σ : G) (j : G) : G → UnitAddCircle :=
  value p σ (fun g => if g = j then 1 else 0)

/-- The minorant `{ξ}⁻_δ` of the fractional part (`def:smoothed`). -/
noncomputable def fracLower (δ : ℝ) (ξ : UnitAddCircle) : ℝ :=
  if frac ξ ≤ 1 - δ then frac ξ else (1 - δ) * (1 - frac ξ) / δ

/-- The majorant `{ξ}⁺_δ` of the fractional part (`def:smoothed`). -/
noncomputable def fracUpper (δ : ℝ) (ξ : UnitAddCircle) : ℝ :=
  if frac ξ ≤ δ then 1 - (1 - δ) * frac ξ / δ else frac ξ

section Finite

variable [Fintype G]

/-- The height `ht(x) = |G|⁻¹ ∑_g {x_g}` of a family `x ∈ (ℝ/ℤ)^G`
(`def:heightconf`). -/
noncomputable def familyHeight (x : G → UnitAddCircle) : ℝ :=
  (∑ g, frac (x g)) / (Fintype.card G : ℝ)

/-- The height `|G|⁻¹ ∑_g {x_g}` of a real vector `x ∈ ℝ^G`. -/
noncomputable def realHeight (x : G → ℝ) : ℝ :=
  (∑ g, Int.fract (x g)) / (Fintype.card G : ℝ)

/-- The lower height `ht⁻_δ(x)` (`def:defect`). -/
noncomputable def heightLower (δ : ℝ) (x : G → UnitAddCircle) : ℝ :=
  (∑ g, fracLower δ (x g)) / (Fintype.card G : ℝ)

/-- The upper height `ht⁺_δ(x)` (`def:defect`). -/
noncomputable def heightUpper (δ : ℝ) (x : G → UnitAddCircle) : ℝ :=
  (∑ g, fracUpper δ (x g)) / (Fintype.card G : ℝ)

/-- `U` satisfies the height inequality with defect `ε` (`def:defect`):
`ht⁻_δ(y) - ht⁺_δ(x) ≤ 1/2 + ε/δ` for all `(x,y) ∈ U` and all `0 < δ < 1/2`. -/
def HeightIneqWithDefect (ε : ℝ) (U : Set ((G → UnitAddCircle) × (G → UnitAddCircle))) :
    Prop :=
  ∀ x y, (x, y) ∈ U → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    heightLower δ y - heightUpper δ x ≤ 1 / 2 + ε / δ

/-- The circulant `Γ = ∑_a c_a S^a` with integer coefficients `c : G → ℤ`, acting on
`M^G` for any additive group `M` (in practice `ℝ/ℤ` or `ℝ`):
`(Γ x)_g = ∑_a c_a x_{g+a}`. -/
def circulant {M : Type*} [AddCommGroup M] (c : G → ℤ) (x : G → M) : G → M :=
  fun g => ∑ a, c a • x (g + a)

/-- A real vector `x` is `Γ`-generic if no coordinate of `x` or of `Γ x` is an
integer (`def:generic`). -/
def IsGeneric (c : G → ℤ) (x : G → ℝ) : Prop :=
  ∀ g, (∀ k : ℤ, x g ≠ k) ∧ (∀ k : ℤ, circulant c x g ≠ k)

end Finite

end General

/-- `x_n(z) = (p^g ⟨z⟩ / N_n mod 1)_{g ∈ ℤ/nℤ} ∈ (ℝ/ℤ)^{ℤ/nℤ}`
(`digits.tex`, before `lem:cyclic`). -/
noncomputable def toConfig (p n : ℕ) (z : ZMod (p ^ n - 1)) : ZMod n → UnitAddCircle :=
  fun g => (((p : ℝ) ^ g.val * (z.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)

/-- The graph `U_d = {(x(z), x(dz)) : z ∈ ℤ/N_nℤ}` of multiplication by `d`
(`digits.tex`, Section "Admissible exponents and configurations"). -/
noncomputable def multGraph (p n : ℕ) (d : ZMod (p ^ n - 1)) :
    Set ((ZMod n → UnitAddCircle) × (ZMod n → UnitAddCircle)) :=
  Set.range fun z : ZMod (p ^ n - 1) => (toConfig p n z, toConfig p n (d * z))

end DembowskiOstrom
