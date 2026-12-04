module

public import Mathlib.FieldTheory.Finite.GaloisField
public import DembowskiOstrom.Basic.Exponents
public import DembowskiOstrom.Basic.Planar
public import DembowskiOstrom.Planarity.PrimeField
public import PlanarDegreeBound.DegreeBound.Monomial

@[expose] public section

/-!
# Condition (A3): the Beierle–Beyne degree bound for planar monomials

Write-up: `overview.tex`, proof of `prop:reduction`, part (A3) (Beierle–Beyne,
Cor. 1.3, reformulated).

The degree bound is formalised in `PlanarDegreeBound/`.  This file translates
`PlanarDegreeBound.monomialDegreeBound` (stated with `Planar.IsPlanar`,
`Planar.star`, `Planar.digitWeight`, `Planar.DegreeInequality`) into `SatisfiesA3`:
for `z ≠ 0` take the multiplier `e = ⟨z⟩`; then `e ⋆ D` is `⟨dz⟩` if `dz ≠ 0` and
`N` otherwise, and `s_p(e ⋆ D) = n(p-1) - w(-dz)` by `digitSum_neg`
(`Overview/DigitSums.lean`).  `Planar.IsPlanar f` is `IsPlanarFn f` with the
outputs translated by `-f a` (`planar_isPlanar_of_isPlanarFn`, `Planarity/PrimeField`).

The complement rule
`w(-y) + w(y) = n(p-1)` is taken from `PlanarDegreeBound.digitWeight_inverseExponent`
(`digitSum_neg_add_digitSum_of_prime`) rather than from `digitSum_neg`.
-/

namespace DembowskiOstrom

/-- **Digit sum of the negative, prime base** (write-up: `eq:rot`, second part, as used
in the proof of `prop:reduction`, (A3)).  For `p` prime and `y ≠ 0` in `ℤ/(p^n-1)ℤ`,
`w(-y) = n(p-1) - w(y)`; this is `PlanarDegreeBound.digitWeight_inverseExponent`. -/
theorem digitSum_neg_eq_sub_of_prime {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {y : ZMod (p ^ n - 1)} (hy : y ≠ 0) :
    digitSum p n (-y) = n * (p - 1) - digitSum p n y := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hNpos : 0 < p ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hp1)
  have : NeZero (p ^ n - 1) := ⟨hNpos.ne'⟩
  have : NeZero y := ⟨hy⟩
  have hj0 : y.val ≠ 0 := (ZMod.val_ne_zero y).mpr hy
  have hjlt : y.val < p ^ n - 1 := ZMod.val_lt y
  have hjtop : y.val ≠ Planar.exponentModulus p n := by
    unfold Planar.exponentModulus
    omega
  have hrange : PlanarDegreeBound.InExponentRange p n y.val := by
    unfold PlanarDegreeBound.InExponentRange Planar.exponentModulus
    omega
  have hneg : (-y).val = PlanarDegreeBound.inverseExponent p n y.val := by
    rw [ZMod.val_neg_of_ne_zero, PlanarDegreeBound.inverseExponent, ite_eq_right hj0,
      ite_eq_right hjtop]
    rfl
  have hw := PlanarDegreeBound.digitWeight_inverseExponent hn hrange hj0 hjtop
  rw [← hneg] at hw
  exact hw

/-- **Digit sums of `y` and `-y`, prime base** (write-up: `eq:rot`, second part).
For `p` prime and `y ≠ 0`, `w(-y) + w(y) = n(p-1)` (the statement of `digitSum_neg`,
proved here for prime `p` from `digitSum_neg_eq_sub_of_prime`). -/
theorem digitSum_neg_add_digitSum_of_prime {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {y : ZMod (p ^ n - 1)} (hy : y ≠ 0) :
    digitSum p n (-y) + digitSum p n y = n * (p - 1) := by
  have h1 := digitSum_neg_eq_sub_of_prime hn hy
  have h2 := digitSum_neg_eq_sub_of_prime hn (neg_ne_zero.mpr hy)
  rw [neg_neg] at h2
  omega

/-- **(A3) for planar monomials, every prime** (write-up: proof of `prop:reduction`, (A3);
Beierle–Beyne 2025, Cor. 1.3).  Proved from the formalised degree bound
`PlanarDegreeBound.monomialDegreeBound`, which holds for every prime `p` and
every exponent `d`: for `z ≠ 0` take the multiplier `e = ⟨z⟩`; then `e ⋆ d` is `⟨dz⟩` if
`dz ≠ 0` and `N = p^n - 1` otherwise, and `w(-dz) = n(p-1) - w(dz)`
(`digitSum_neg_add_digitSum_of_prime`). -/
theorem satisfiesA3_of_isPlanarFn_galoisField {p : ℕ} [Fact p.Prime] {n d : ℕ}
    (hn : 0 < n) (h : IsPlanarFn (fun x : GaloisField p n ↦ x ^ d)) :
    SatisfiesA3 p n (d : ZMod (p ^ n - 1)) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hNpos : 0 < p ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hp1)
  have : NeZero (p ^ n - 1) := ⟨hNpos.ne'⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : PlanarDegreeBound.HasFieldOrder p n (GaloisField p n) := by
    rw [PlanarDegreeBound.HasFieldOrder, PlanarDegreeBound.fieldOrder,
      ← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn.ne'
  intro z hz
  have he0 : z.val ≠ 0 := (ZMod.val_ne_zero z).mpr hz
  have hadm : Planar.AdmissibleMultiplier p n z.val :=
    ⟨Nat.one_le_iff_ne_zero.mpr he0, (ZMod.val_lt z).le⟩
  have hineq := PlanarDegreeBound.monomialDegreeBound hn hcard hadm
    (planar_isPlanar_of_isPlanarFn h)
  unfold Planar.DegreeInequality Planar.delta Planar.digitTop at hineq
  have hyval : ((d : ZMod (p ^ n - 1)) * z).val = (z.val * d) % (p ^ n - 1) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_comm]
  have hzw : digitSum p n z = Planar.digitWeight p z.val := rfl
  by_cases hy : (d : ZMod (p ^ n - 1)) * z = 0
  · have hmod : (z.val * d) % (p ^ n - 1) = 0 := by rw [← hyval, hy, ZMod.val_zero]
    have hstar : Planar.star p n z.val d = Planar.exponentModulus p n := by
      simp [Planar.star, Planar.residue, Planar.distinguishedResidue, Planar.exponentModulus,
        hNpos.ne', hmod]
    rw [hstar, PlanarDegreeBound.digitWeight_exponentModulus hn] at hineq
    have h0 : digitSum p n (-((d : ZMod (p ^ n - 1)) * z)) = 0 := by
      simp [hy, digitSum]
    rw [h0, hzw]
    generalize n * (p - 1) = M at *
    omega
  · have hmod : (z.val * d) % (p ^ n - 1) ≠ 0 := by
      rw [← hyval]
      exact (ZMod.val_ne_zero _).mpr hy
    have hstar : Planar.star p n z.val d = ((d : ZMod (p ^ n - 1)) * z).val := by
      simp [Planar.star, Planar.residue, Planar.distinguishedResidue, Planar.exponentModulus,
        hNpos.ne', hmod, hyval]
    have hyw : digitSum p n ((d : ZMod (p ^ n - 1)) * z) =
        Planar.digitWeight p ((d : ZMod (p ^ n - 1)) * z).val := rfl
    have hneg := digitSum_neg_add_digitSum_of_prime hn hy
    rw [hstar, ← hyw, ← hzw] at hineq
    generalize n * (p - 1) = M at *
    omega

/-- **(A3) for planar monomials** (Beierle–Beyne 2025, Cor. 1.3; write-up:
quoted in the proof of `prop:reduction`).  The case `p ≥ 5`, `d > 0` of
`satisfiesA3_of_isPlanarFn_galoisField` (neither hypothesis is needed). -/
theorem satisfiesA3_of_isPlanarFn {p : ℕ} [Fact p.Prime] (_hp : 5 ≤ p) {n d : ℕ}
    (hn : 0 < n) (_hd : 0 < d) (h : IsPlanarFn (fun x : GaloisField p n ↦ x ^ d)) :
    SatisfiesA3 p n (d : ZMod (p ^ n - 1)) :=
  satisfiesA3_of_isPlanarFn_galoisField hn h

end DembowskiOstrom
