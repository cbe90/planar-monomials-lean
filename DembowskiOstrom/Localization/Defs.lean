module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Finsupp.Basic
public import DembowskiOstrom.Basic.CyclicPolyAPI
public import DembowskiOstrom.Basic.Arith

@[expose] public section

/-!
# Localization: residues, intervals, the subring `ℛ'`, collected forms

Write-up: `localization.tex`, Section "Rows and collected forms" (`sec:rows`):
`def:intervals`, `def:width`, the subring `ℛ' = ℤ[Y]/(Y^R - 1)` with `Y = X^{n₀}`,
the elements `z_a` with periodic digits, and the standing assumptions of the chapter.

## Modelling choices

* `n = n₀ R` is a hypothesis (`SubringSetup n n₀ R`), never a type-level product.
* The residue `j̄ ∈ ℤ/n₀ℤ` of `j ∈ ℤ/nℤ` is `residue n₀ j = (⟨j⟩ : ZMod n₀)`.
* `|s| = |[s]_{n₀}|` for `s ∈ ℤ/n₀ℤ` is `cabs s = s.valMinAbs.natAbs`
  (Mathlib's `ZMod.valMinAbs` is the representative in `(-n₀/2, n₀/2]`, i.e. the
  write-up's `[s]_{n₀}`, so Mathlib's `ZMod.natAbs_valMinAbs_add_le`,
  `ZMod.natAbs_valMinAbs_neg`, `ZMod.natAbs_min_of_le_div_two` apply).
* The subring `ℛ'` is modelled as the separate ring `CyclicPoly R = ℤ[ℤ/Rℤ]`
  together with the (additive, and under `n = n₀ R` multiplicative) map
  `incl n n₀ : CyclicPoly R → CyclicPoly n`, `Y^q ↦ X^{n₀ q}`.  The coefficient
  `G_q` of `G ∈ ℛ'` is `G.coeff q`, and `‖G‖₁ = l1Norm G`.
* For `E ∈ ℛ_n` and `0 ≤ i < n₀`, the coordinate `E^{(i)} ∈ ℛ'` of
  `E = ∑_{i<n₀} X^i E^{(i)}` is `coord n₀ R E i`; the collected form `E°` is
  `collected n₀ R p E`.
* `X^j` is `CyclicPoly.xPow j` and sums `∑_{j ∈ ℤ/nℤ} c_j p^j ∈ ℤ/N_nℤ` are
  `CyclicPoly.powSum p n c` (both in `Basic/CyclicPolyAPI`); `z_a` is
  `periodicElt p n n₀ a`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

/-! ### Residues and the absolute value on `ℤ/n₀ℤ` -/

/-- The residue `j̄ ∈ ℤ/n₀ℤ` of `j ∈ ℤ/nℤ` modulo `n₀` (write-up: `sec:rows`), computed
from the representative `⟨j⟩ ∈ {0, …, n-1}`.  When `n₀ ∣ n` this is the reduction map. -/
def residue (n₀ : ℕ) {n : ℕ} (j : ZMod n) : ZMod n₀ :=
  (j.val : ZMod n₀)

/-- The canonical lift `⟨s⟩ ∈ ℤ/nℤ` of `s ∈ ℤ/n₀ℤ`.  Its residue modulo `n₀` is `s`
when `n₀ ∣ n` (`residue_liftRes`).  It is used for the "fixed elements"
`\tilde s_𝔠` of `def:clean`. -/
def liftRes (n : ℕ) {n₀ : ℕ} (s : ZMod n₀) : ZMod n :=
  (s.val : ZMod n)

/-- `|s| = |[s]_m|`, the least absolute value of an integer in the class `s ∈ ℤ/mℤ`
(write-up: `sec:rows`, also used for `|[j - j']_n|` in `lem:separation`). -/
def cabs {m : ℕ} (s : ZMod m) : ℕ :=
  s.valMinAbs.natAbs

/-- `supp₀ E`: the set of the residues modulo `n₀` of the exponents of `E ∈ ℛ_n`
(write-up: `sec:rows`). -/
noncomputable def supp0 (n₀ : ℕ) {n : ℕ} (E : CyclicPoly n) : Finset (ZMod n₀) :=
  (supp E).image (residue n₀)

/-! ### Intervals, components, blocks (`def:intervals`) -/

/-- The interval `[s, s+k) = {s + l : 0 ≤ l < k}` in `ℤ/mℤ` (write-up: `def:intervals`).
It is used both in `ℤ/n₀ℤ` (intervals) and in `ℤ/nℤ`: the *blocks over* an interval
`[s, s+k)` of `ℤ/n₀ℤ` are the sets `cycInterval j₀ k ⊆ ℤ/nℤ` with `residue n₀ j₀ = s`
(write-up: `def:intervals`(b)). -/
def cycInterval {m : ℕ} (s : ZMod m) (k : ℕ) : Finset (ZMod m) :=
  (Finset.range k).image fun l : ℕ => s + (l : ZMod m)

/-- `⋃_{s ∈ K} [s, s+θ)`: the sets `I` and `I'` of `prop:basic`. -/
def thicken {m : ℕ} (K : Finset (ZMod m)) (θ : ℕ) : Finset (ZMod m) :=
  K.biUnion fun s => cycInterval s θ

/-- `[s, s+k)` is a *component* of `K` (write-up: `def:intervals`(a); the write-up only
uses this notion for `K ≠ ℤ/n₀ℤ`): `1 ≤ k < n₀`, `[s, s+k) ⊆ K`, and neither `s - 1`
nor `s + k` belongs to `K`. -/
def IsComponent {n₀ : ℕ} (K : Finset (ZMod n₀)) (s : ZMod n₀) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < n₀ ∧ cycInterval s k ⊆ K ∧ s - 1 ∉ K ∧ s + (k : ZMod n₀) ∉ K

/-! ### The ring `ℛ_n`, the subring `ℛ'`, rows, widths and collected forms -/

/-- The setting `n = n₀ R` with `n₀, R ≥ 1`, in which `ℛ' = ℤ[Y]/(Y^R-1)`, `Y = X^{n₀}`,
is a subring of `ℛ_n` (write-up: `sec:rows`). -/
structure SubringSetup (n n₀ R : ℕ) : Prop where
  n_eq : n = n₀ * R
  n₀_pos : 0 < n₀
  R_pos : 0 < R

/-- The inclusion `ℛ' → ℛ_n`, `∑ G_q Y^q ↦ ∑ G_q X^{n₀ q}` (write-up: `sec:rows`), where
`ℛ' = ℤ[Y]/(Y^R - 1)` is modelled by `CyclicPoly R`.  It is additive for all
`n, n₀, R`, and an injective ring homomorphism when `n = n₀ R` (`incl_mul`,
`incl_injective`). -/
noncomputable def incl (n n₀ : ℕ) {R : ℕ} (G : CyclicPoly R) : CyclicPoly n :=
  AddMonoidAlgebra.mapDomain (fun q : ZMod R => ((n₀ * q.val : ℕ) : ZMod n)) G

/-- The coordinate `E^{(i)} ∈ ℛ'` of `E ∈ ℛ_n` with respect to the basis
`1, X, …, X^{n₀-1}` of the `ℛ'`-module `ℛ_n` (write-up: `sec:rows`, `def:width`):
the term `E_j X^j` with `⟨j⟩ = i + n₀ q`, `0 ≤ i < n₀`, contributes `E_j Y^q` to
`E^{(i)}`.  (For `i ≥ n₀` the coordinate is `0`.) -/
noncomputable def coord (n₀ R : ℕ) {n : ℕ} (E : CyclicPoly n) (i : ℕ) : CyclicPoly R :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapDomain (fun j : ZMod n => ((j.val / n₀ : ℕ) : ZMod R))
      (E.coeff.filter fun j => j.val % n₀ = i)

/-- The collected form `E° = ∑_{i<n₀} p^i E^{(i)} ∈ ℛ'` of `E ∈ ℛ_n`
(write-up: `def:width`). -/
noncomputable def collected (n₀ R p : ℕ) {n : ℕ} (E : CyclicPoly n) : CyclicPoly R :=
  ∑ i ∈ Finset.range n₀, ((p : ℤ) ^ i) • coord n₀ R E i

/-- `E` has width at most `k` (write-up: `def:width`), in the equivalent form stated after
`def:width`: the residues modulo `n₀` of the exponents of `E` lie in `[0, k+1)`.
(The write-up assumes `k < n₀`; `hasWidthLE_iff_coord` gives the equivalence with
`E = ∑_{i ≤ k} X^i E^{(i)}`.) -/
def HasWidthLE (n₀ k : ℕ) {n : ℕ} (E : CyclicPoly n) : Prop :=
  ∀ j ∈ supp E, (residue n₀ j).val ≤ k

/-- `E` is a row (write-up: `def:width`): `E = X^j G` with `j ∈ ℤ/nℤ` and `G ∈ ℛ'`. -/
def IsRow (n₀ R : ℕ) {n : ℕ} (E : CyclicPoly n) : Prop :=
  ∃ (j : ZMod n) (G : CyclicPoly R), E = xPow j * incl n n₀ G

/-- The number `n⁻` of negative coefficients of `G ∈ ℛ'` (write-up: `prop:basic`). -/
noncomputable def negCount {R : ℕ} (G : CyclicPoly R) : ℕ :=
  (G.coeff.support.filter fun q => G.coeff q < 0).card

/-- The part of `E` whose exponents have residues modulo `n₀` in `K`: the sum of the
terms `E_j X^j` with `j̄ ∈ K` (write-up: `B_𝔠` in `def:clean`). -/
noncomputable def restrictRes (n₀ : ℕ) {n : ℕ} (K : Finset (ZMod n₀)) (E : CyclicPoly n) :
    CyclicPoly n :=
  AddMonoidAlgebra.ofCoeff (E.coeff.filter fun j => residue n₀ j ∈ K)

/-- The sum of the terms `E_j X^j` of `E` for which neither `j̄` nor `j̄ - t` belongs to
`K` (write-up: `B^𝔠` in the proof of `prop:clean`(b)). -/
noncomputable def restrictAway (n₀ : ℕ) {n : ℕ} (t : ZMod n₀) (K : Finset (ZMod n₀))
    (E : CyclicPoly n) : CyclicPoly n :=
  AddMonoidAlgebra.ofCoeff (E.coeff.filter fun j => residue n₀ j ∉ K ∧ residue n₀ j - t ∉ K)

/-! ### Sums of powers of `p` and elements with periodic digits -/

/-- The element `z_a = ∑_{j ∈ ℤ/nℤ} a_{j̄} p^j` with periodic digits attached to a family
`a = (a_s)_{s ∈ ℤ/n₀ℤ}` of integers (write-up: `sec:rows`, before `eq:periodicd`). -/
def periodicElt (p n n₀ : ℕ) (a : ZMod n₀ → ℤ) : ZMod (p ^ n - 1) :=
  powSum p n fun j => a (residue n₀ j)

/-! ### The standing assumptions of the chapter -/

/-- **Standing assumptions of `localization.tex`** (write-up: beginning of `sec:rows`):
`p ≥ 5` is prime, `n ≥ 5` is prime to `6`, `R = rad(n)`, `n = n₀ R`, `d ∈ ℤ/N_nℤ`
satisfies (A3), the image of `d` in `ℤ/N_{n₀}ℤ` is `1 + p^t` with `t ∈ ℤ/n₀ℤ`, and
`tt = \tilde t ∈ ℤ/nℤ` is a fixed element with residue `t` modulo `n₀`.  (The positivity
fields of `SubringSetup` are consequences of the others and are included for
convenience.) -/
structure LocHyp (p n n₀ R : ℕ) (d : ZMod (p ^ n - 1)) (t : ZMod n₀) (tt : ZMod n) : Prop
    extends SubringSetup n n₀ R where
  prime : p.Prime
  five_le_p : 5 ≤ p
  five_le_n : 5 ≤ n
  coprime_six : Nat.Coprime n 6
  radical_eq : R = radical n
  a3 : SatisfiesA3 p n d
  image_eq : reduceExponent p n n₀ d = 1 + (p : ZMod (p ^ n₀ - 1)) ^ t.val
  residue_tt : residue n₀ tt = t

end DembowskiOstrom.Localization
