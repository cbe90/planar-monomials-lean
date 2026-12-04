module

public import Mathlib.FieldTheory.Finite.GaloisField
public import DembowskiOstrom.Basic.Exponents
public import DembowskiOstrom.Basic.Planar
public import PlanarDegreeBound.DegreeBound.Monomial

@[expose] public section

/-!
# Condition (A1): planar monomials on prime fields

Write-up: `overview.tex`, proof of `prop:reduction`, part (A1).

Johnson (1987) classified the planar monomials on `𝔽_p`; the write-up only quotes
this.  For `p ≥ 5` it follows from the degree bound on `𝔽_p`
(`PlanarDegreeBound.monomialDegreeBound` with `n = 1`), stated directly on `ZMod p` with
`IsPlanarFn`:

* Let `r ∈ [1, p-1]` be `D mod (p-1)`; then `x^D = x^r` on `𝔽_p`.
* The degree inequality with multiplier `e = 1` gives `r ≤ (p+1)/2`
  (`two_mul_sub_le_of_isPlanarFn_zmod`); with `e = ⌊(p-1)/r⌋` it excludes
  `3 ≤ r ≤ (p-1)/2` (`eq_two_of_isPlanarFn_zmod_of_lt`).
* The exponents `1` and `(p+1)/2` are not planar (`not_isPlanarFn_zmod_pow_one`,
  `not_isPlanarFn_zmod_half_add_one`; for the latter, the quadratic characters of
  `2` and `5` give a collision at `x = 1`, `4` or `9`, and `p = 5` is a direct check).
* (A1) on `𝔽_{p^n}` follows by restricting planarity to the prime field
  (`isPlanarFn_zmod_of_isPlanarFn_galoisField`) and `p - 1 ∣ p^n - 1`.
-/

namespace DembowskiOstrom

/-! ### Translation to the vocabulary of `PlanarDegreeBound` -/

/-- **Planarity in the normalisation of `PlanarDegreeBound`** (write-up: proof of `prop:reduction`, (A1)).
`IsPlanarFn f` implies `Planar.IsPlanar f` (difference maps normalised by `- f a`):
subtracting a constant is a bijection. -/
theorem planar_isPlanar_of_isPlanarFn {F : Type*} [Field F] {f : F → F}
    (h : IsPlanarFn f) : Planar.IsPlanar f := by
  intro a ha
  exact (Equiv.subRight (f a)).bijective.comp (h a ha)

/-- **Digit sum of a single digit** (write-up: proof of `prop:reduction`, (A1)).  A number below the base is its own
base-`p` digit sum (`Planar.digitWeight`). -/
theorem planar_digitWeight_eq_self_of_lt {p m : ℕ} (hm : m < p) :
    Planar.digitWeight p m = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [Planar.digitWeight]
  · simp [Planar.digitWeight, Nat.digits_of_lt p m hm0.ne' hm]

/-- **The operation `⋆` on `𝔽_p`** (write-up: proof of `prop:reduction`, (A1)).  `Planar.star p 1 e r` (the representative
of `e r` in `[1, p-1]`) is `e r` itself when `0 < e r ≤ p - 1`. -/
theorem planar_star_one_eq_mul {p e r : ℕ} (hpos : 0 < e * r) (hle : e * r ≤ p - 1) :
    Planar.star p 1 e r = e * r := by
  have hN : Planar.exponentModulus p 1 = p - 1 := by simp [Planar.exponentModulus]
  unfold Planar.star Planar.residue Planar.distinguishedResidue
  rw [hN, ite_eq_right (by omega)]
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, Nat.mod_self, ite_eq_left rfl]
  · rw [Nat.mod_eq_of_lt hlt, ite_eq_right hpos.ne']

/-- **Degree bound on a prime field** (write-up: proof of `prop:reduction`, (A1)): if `x ↦ x^r` is planar on `𝔽_p` and
`1 ≤ e`, `1 ≤ r`, `e r ≤ p - 1`, then `2 (e r - e) ≤ p - 1`.  This is
`PlanarDegreeBound.monomialDegreeBound` for `n = 1`, where no digit carries occur. -/
theorem two_mul_sub_le_of_isPlanarFn_zmod (p : ℕ) [Fact p.Prime] {r e : ℕ}
    (h : IsPlanarFn (fun x : ZMod p ↦ x ^ r)) (he : 1 ≤ e) (hr : 1 ≤ r)
    (her : e * r ≤ p - 1) :
    2 * (e * r - e) ≤ p - 1 := by
  have hp : p.Prime := Fact.out
  have hcard : PlanarDegreeBound.HasFieldOrder p 1 (ZMod p) := by
    simp [PlanarDegreeBound.HasFieldOrder, PlanarDegreeBound.fieldOrder, ZMod.card]
  have hle : e ≤ e * r := Nat.le_mul_of_pos_right e hr
  have hadm : Planar.AdmissibleMultiplier p 1 e :=
    ⟨he, by simp only [Planar.exponentModulus, pow_one]; omega⟩
  have hineq := PlanarDegreeBound.monomialDegreeBound (K := ZMod p) one_pos hcard hadm
    (planar_isPlanar_of_isPlanarFn h)
  unfold Planar.DegreeInequality Planar.delta at hineq
  rw [planar_star_one_eq_mul (Nat.mul_pos he hr) her,
    planar_digitWeight_eq_self_of_lt (show e * r < p by omega),
    planar_digitWeight_eq_self_of_lt (show e < p by omega)] at hineq
  simp only [Planar.digitTop, one_mul] at hineq
  generalize e * r = m at *
  omega

/-- **The exponent `1` is not planar** (write-up: proof of `prop:reduction`, (A1)): its difference maps are constant. -/
theorem not_isPlanarFn_zmod_pow_one (p : ℕ) [Fact p.Prime] :
    ¬ IsPlanarFn (fun x : ZMod p ↦ x ^ 1) := by
  intro h
  have hinj := (h 1 one_ne_zero).injective
  have h10 : (1 : ZMod p) = 0 := hinj (by simp)
  exact one_ne_zero h10

/-- **Collision for `p = 5`** (write-up: proof of `prop:reduction`, (A1)): `(4+1)^3 - 4^3 = 1` in `𝔽_5`, so `x^3` is not
planar on `𝔽_5`. -/
theorem zmod_five_collision :
    (4 : ZMod 5) ≠ 0 ∧ ((4 : ZMod 5) + 1) ^ 3 - 4 ^ 3 = 1 := by
  decide

/-- **Collision for the exponent `(p+1)/2`** (write-up: proof of `prop:reduction`, (A1)).  For `p ≥ 5` and
`H = (p-1)/2` there is `x ≠ 0` with `(x+1)^(H+1) - x^(H+1) = 1`.  For `p = 5`
take `x = 4`; for `p ≥ 7` one of `x = 1, 4, 9` works, according to the quadratic
characters of `2` and `5` (if both are non-squares then `10` is a square, and
`9, 10` are consecutive squares). -/
theorem exists_ne_zero_pow_half_add_one_sub_eq_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ x : ZMod p, x ≠ 0 ∧
      (x + 1) ^ ((p - 1) / 2 + 1) - x ^ ((p - 1) / 2 + 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  rcases (show p = 5 ∨ 7 ≤ p by omega) with rfl | hp7
  · exact ⟨4, zmod_five_collision.1, zmod_five_collision.2⟩
  set H := (p - 1) / 2 with hH
  have h2H : H * 2 = p - 1 := by omega
  have cast_ne : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n hn hnp hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact absurd (Nat.le_of_dvd hn hz) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne 3 (by norm_num) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne 5 (by norm_num) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3 ^ 2 by norm_num]
    exact pow_ne_zero 2 h3
  have hsq : ∀ x : ZMod p, x ≠ 0 → (x ^ H) ^ 2 = 1 := by
    intro x hx
    rw [← pow_mul, h2H]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hsquare : ∀ x : ZMod p, (x ^ H) ^ 2 = (x ^ 2) ^ H := by
    intro x
    rw [← pow_mul, ← pow_mul, mul_comm]
  rcases sq_eq_one_iff.mp (hsq 2 h2) with htwo | htwo
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [pow_succ, pow_succ, one_add_one_eq_two, htwo]
    ring
  have hfour : (4 : ZMod p) ^ H = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← hsquare, hsq 2 h2]
  rcases sq_eq_one_iff.mp (hsq 5 h5) with hfive | hfive
  · refine ⟨4, h4, ?_⟩
    rw [pow_succ, pow_succ, show (4 : ZMod p) + 1 = 5 by norm_num, hfive, hfour]
    ring
  have hten : (10 : ZMod p) ^ H = 1 := by
    rw [show (10 : ZMod p) = 2 * 5 by norm_num, mul_pow, htwo, hfive]
    ring
  have hnine : (9 : ZMod p) ^ H = 1 := by
    rw [show (9 : ZMod p) = 3 ^ 2 by norm_num, ← hsquare, hsq 3 h3]
  refine ⟨9, h9, ?_⟩
  rw [pow_succ, pow_succ, show (9 : ZMod p) + 1 = 10 by norm_num, hten, hnine]
  ring

/-- **The exponent `(p+1)/2` is not planar** (write-up: proof of `prop:reduction`, (A1)): the exceptional exponent
`(p+1)/2 = (p-1)/2 + 1` left by the degree bound is not planar on `𝔽_p`, `p ≥ 5`. -/
theorem not_isPlanarFn_zmod_half_add_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ¬ IsPlanarFn (fun x : ZMod p ↦ x ^ ((p - 1) / 2 + 1)) := by
  intro h
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_pow_half_add_one_sub_eq_one p hp5
  have hinj := (h 1 one_ne_zero).injective
  apply hx0
  apply hinj
  simp only [zero_add, one_pow, ne_eq, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]
  exact hx

/-- **Planar monomials on `𝔽_p` with exponent in `[1, p-1]`** (write-up: proof of `prop:reduction`, (A1)): the exponent
is `2`.
The degree bound with multiplier `1` gives `r ≤ (p+1)/2`; the exponents `1` and
`(p+1)/2` are not planar; for `3 ≤ r ≤ (p-1)/2` the multiplier `⌊(p-1)/r⌋`
violates the degree bound. -/
theorem eq_two_of_isPlanarFn_zmod_of_lt (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {r : ℕ}
    (hr0 : 0 < r) (hrp : r < p) (h : IsPlanarFn (fun x : ZMod p ↦ x ^ r)) : r = 2 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  have hone := two_mul_sub_le_of_isPlanarFn_zmod p h le_rfl hr0 (by omega)
  rw [one_mul] at hone
  rcases (show r = 1 ∨ r = 2 ∨ r = (p - 1) / 2 + 1 ∨ (3 ≤ r ∧ 2 * r ≤ p - 1) by omega) with
    hr | hr | hr | ⟨hr3, h2r⟩
  · subst hr
    exact (not_isPlanarFn_zmod_pow_one p h).elim
  · exact hr
  · subst hr
    exact (not_isPlanarFn_zmod_half_add_one p hp5 h).elim
  exfalso
  set q := (p - 1) / r with hq
  set s := (p - 1) % r with hs
  have hdecomp : q * r + s = p - 1 := by
    rw [hq, hs, mul_comm]
    exact Nat.div_add_mod (p - 1) r
  have hslt : s < r := Nat.mod_lt _ hr0
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hr0).2 (by omega)
  have hqr : q * r ≤ p - 1 := by omega
  have hbound := two_mul_sub_le_of_isPlanarFn_zmod p h (by omega) hr0 hqr
  have hq_le : q ≤ q * r := Nat.le_mul_of_pos_right q hr0
  have key : 2 * q + s < q * r := by
    by_cases hr3' : r = 3
    · subst hr3'
      by_cases hq3 : 3 ≤ q
      · omega
      · have hq2' : q = 2 := by omega
        by_cases hs1 : s ≤ 1
        · omega
        · exfalso
          have hp9 : p = 9 := by omega
          subst hp9
          exact absurd hp (by decide)
    · have hr4 : 4 ≤ r := by omega
      nlinarith
  generalize q * r = m at *
  omega

/-- **Planar monomials on a prime field** (Johnson 1987; for
general planar functions Gluck, Hiramine, Rónyai–Szőnyi; write-up: quoted in the proof of
`prop:reduction`, part (A1)).  If `x ↦ x^D` is planar on `𝔽_p` (`p ≥ 5` prime,
`D ≥ 1`), then `D ≡ 2 (mod p-1)`.  Proved here from the degree bound
(`PlanarDegreeBound.monomialDegreeBound`, `n = 1`). -/
theorem natCast_eq_two_of_isPlanarFn_zmod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (D : ℕ) (hD : 0 < D) (h : IsPlanarFn (fun x : ZMod p ↦ x ^ D)) :
    ((D : ℕ) : ZMod (p - 1)) = 2 := by
  set r := (D - 1) % (p - 1) + 1 with hr
  set k := (D - 1) / (p - 1) with hk
  have hDk : D = (p - 1) * k + r := by
    have := Nat.div_add_mod (D - 1) (p - 1)
    rw [← hk] at this
    omega
  have hrlt : r < p := by
    have := Nat.mod_lt (D - 1) (show 0 < p - 1 by omega)
    omega
  have hfun : (fun x : ZMod p ↦ x ^ D) = (fun x : ZMod p ↦ x ^ r) := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_pow hD.ne', zero_pow (by omega)]
    · rw [hDk, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  rw [hfun] at h
  have hr2 : r = 2 := eq_two_of_isPlanarFn_zmod_of_lt p hp (by omega) hrlt h
  rw [hDk, hr2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rfl

/-- **Restriction to the prime field** (write-up: proof of `prop:reduction`, (A1)).
If `x ↦ x^d` is planar on `𝔽_{p^n}`, then it is planar on the prime field `𝔽_p`
(embedded by `algebraMap`): the restricted difference maps are injective, hence
bijective. -/
theorem isPlanarFn_zmod_of_isPlanarFn_galoisField {p : ℕ} [Fact p.Prime] {n d : ℕ}
    (h : IsPlanarFn (fun x : GaloisField p n ↦ x ^ d)) :
    IsPlanarFn (fun x : ZMod p ↦ x ^ d) := by
  intro a ha
  let j := algebraMap (ZMod p) (GaloisField p n)
  have hja : j a ≠ 0 := (map_ne_zero j).mpr ha
  have hbig := (h (j a) hja).injective
  have hinj : Function.Injective (fun x : ZMod p ↦ (x + a) ^ d - x ^ d) := by
    intro x y hxy
    apply j.injective
    apply hbig
    have himage := congrArg j hxy
    simpa only [map_sub, map_pow, map_add] using himage
  exact hinj.bijective_of_finite

/-- **(A1) for planar monomials** (write-up: proof of `prop:reduction`).
Restrict to the prime field and apply `natCast_eq_two_of_isPlanarFn_zmod`, then use
`p - 1 ∣ p^n - 1`.  (The hypothesis `0 < n` is not needed.) -/
theorem satisfiesA1_of_isPlanarFn {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {n d : ℕ}
    (_hn : 0 < n) (hd : 0 < d) (h : IsPlanarFn (fun x : GaloisField p n ↦ x ^ d)) :
    SatisfiesA1 p n (d : ZMod (p ^ n - 1)) := by
  have h1 := natCast_eq_two_of_isPlanarFn_zmod p hp d hd
    (isPlanarFn_zmod_of_isPlanarFn_galoisField h)
  unfold SatisfiesA1
  rw [ZMod.val_natCast, ← h1, ZMod.natCast_eq_natCast_iff]
  refine (Nat.mod_modEq d (p ^ n - 1)).of_dvd ?_
  simpa using Nat.sub_dvd_pow_sub_pow p 1 n

end DembowskiOstrom
