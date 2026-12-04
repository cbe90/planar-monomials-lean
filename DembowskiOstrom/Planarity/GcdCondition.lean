module

public import Mathlib.FieldTheory.Finite.GaloisField
public import DembowskiOstrom.Basic.Exponents
public import DembowskiOstrom.Basic.Planar

@[expose] public section

/-!
# Condition (A2): `gcd(d, p^n - 1) = 2` for planar monomials

Write-up: `overview.tex`, proof of `prop:reduction`, part (A2) (quoted from
Coulter–Matthews, Prop. 2.4).

Elementary proof (a variant of the counting argument
`#{(x, y) : f x = f y} = 2q - 1 = 1 + (q-1) gcd(d, q-1)`): look only at the difference
map `Δ(x) = (x+1)^d - x^d`, which is bijective.

* If `u ≠ 1` and `u^d = 1`, then `x = 1/(u-1)` satisfies `x + 1 = u x`, so `Δ(x) = 0`.
  Since `Δ` is injective, there is at most one such `u`
  (`eq_of_pow_eq_one_of_isPlanarFn`).
* Since `Δ` is surjective, `Δ(x) = 0` for some `x`; then `x ≠ 0` and `u = (x+1)/x`
  satisfies `u^d = 1`, `u ≠ 1` (`exists_pow_eq_one_ne_one_of_isPlanarFn`).

So the kernel of `u ↦ u^d` on the cyclic group `𝔽_q^×` has exactly two elements
(`card_ker_powMonoidHom_eq_two_of_isPlanarFn`), and its order is `gcd(q-1, d)`
(`IsCyclic.card_powMonoidHom_ker`).
-/

namespace DembowskiOstrom

/-- **At most one nontrivial `d`-th root of unity** (write-up: proof of
`prop:reduction`, (A2)).  If `x ↦ x^d` is planar on a field `F` and `u, v ≠ 1` are
`d`-th roots of unity, then `u = v`: both `1/(u-1)` and `1/(v-1)` are zeros of the
injective map `x ↦ (x+1)^d - x^d`. -/
theorem eq_of_pow_eq_one_of_isPlanarFn {F : Type*} [Field F] {d : ℕ}
    (h : IsPlanarFn (fun x : F ↦ x ^ d)) {u v : F} (hu : u ^ d = 1) (hv : v ^ d = 1)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) : u = v := by
  have hinj := (h 1 one_ne_zero).injective
  have key : ∀ w : F, w ^ d = 1 → w ≠ 1 →
      ((w - 1)⁻¹ + 1) ^ d - ((w - 1)⁻¹) ^ d = 0 := by
    intro w hw hw1
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hx : (w - 1)⁻¹ + 1 = w * (w - 1)⁻¹ := by
      field_simp
      ring
    rw [hx, mul_pow, hw, one_mul, sub_self]
  have heq : (u - 1)⁻¹ = (v - 1)⁻¹ := by
    apply hinj
    change ((u - 1)⁻¹ + 1) ^ d - ((u - 1)⁻¹) ^ d = ((v - 1)⁻¹ + 1) ^ d - ((v - 1)⁻¹) ^ d
    rw [key u hu hu1, key v hv hv1]
  exact sub_left_inj.mp (inv_injective heq)

/-- **A nontrivial `d`-th root of unity exists** (write-up: proof of `prop:reduction`,
(A2)).  If `x ↦ x^d` is planar on a field `F` and `d > 0`, some `u ≠ 1` has `u^d = 1`:
take a zero `x` of the surjective map `x ↦ (x+1)^d - x^d` and `u = (x+1)/x`. -/
theorem exists_pow_eq_one_ne_one_of_isPlanarFn {F : Type*} [Field F] {d : ℕ} (hd : 0 < d)
    (h : IsPlanarFn (fun x : F ↦ x ^ d)) : ∃ u : F, u ^ d = 1 ∧ u ≠ 1 := by
  obtain ⟨x, hx⟩ := (h 1 one_ne_zero).surjective 0
  have hx' : (x + 1) ^ d = x ^ d := sub_eq_zero.mp hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_add, one_pow, zero_pow hd.ne'] at hx'
    exact one_ne_zero hx'
  refine ⟨(x + 1) / x, ?_, ?_⟩
  · rw [div_pow, hx', div_self (pow_ne_zero d hx0)]
  · intro h1
    rw [div_eq_one_iff_eq hx0] at h1
    exact one_ne_zero (by linear_combination h1)

/-- **The `d`-th roots of unity of a planar monomial** (write-up: proof of
`prop:reduction`, (A2)).  If `x ↦ x^d` is planar on a field `F` and `d > 0`, the kernel
of `u ↦ u^d` on `Fˣ` has exactly two elements. -/
theorem card_ker_powMonoidHom_eq_two_of_isPlanarFn {F : Type*} [Field F] {d : ℕ}
    (hd : 0 < d) (h : IsPlanarFn (fun x : F ↦ x ^ d)) :
    Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker = 2 := by
  rw [Nat.card_eq_two_iff' (1 : (powMonoidHom d : Fˣ →* Fˣ).ker)]
  obtain ⟨u, hu, hu1⟩ := exists_pow_eq_one_ne_one_of_isPlanarFn hd h
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at hu
    exact zero_ne_one hu
  have hker : ∀ w : Fˣ, w ∈ (powMonoidHom d : Fˣ →* Fˣ).ker ↔ (w : F) ^ d = 1 := by
    intro w
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  refine ⟨⟨Units.mk0 u hu0, (hker _).mpr hu⟩, ?_, ?_⟩
  · intro h1
    apply hu1
    simpa using congrArg (fun w : (powMonoidHom d : Fˣ →* Fˣ).ker ↦ ((w : Fˣ) : F)) h1
  · rintro ⟨w, hw⟩ hw1
    have hw1' : (w : F) ≠ 1 := by
      intro h'
      apply hw1
      ext
      simpa using h'
    ext
    simpa using eq_of_pow_eq_one_of_isPlanarFn h ((hker w).mp hw) hu hw1' hu1

/-- **(A2) for planar monomials** (Coulter–Matthews 1997, Prop. 2.4;
write-up: quoted in the proof of `prop:reduction`).  `gcd(d, p^n - 1) = 2`.  Proof in the
module docstring: `card_ker_powMonoidHom_eq_two_of_isPlanarFn` and
`IsCyclic.card_powMonoidHom_ker` for the cyclic group `(GaloisField p n)ˣ`.  (The
hypothesis `5 ≤ p` is not needed.) -/
theorem satisfiesA2_of_isPlanarFn {p : ℕ} [Fact p.Prime] (_hp : 5 ≤ p) {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (h : IsPlanarFn (fun x : GaloisField p n ↦ x ^ d)) :
    SatisfiesA2 p n (d : ZMod (p ^ n - 1)) := by
  have hker := card_ker_powMonoidHom_eq_two_of_isPlanarFn hd h
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, GaloisField.card p n hn.ne'] at hker
  unfold SatisfiesA2
  rw [ZMod.val_natCast, ← Nat.gcd_rec]
  exact hker

end DembowskiOstrom
