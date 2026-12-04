module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Nat.ModEq
public import DembowskiOstrom.Basic.Planar

@[expose] public section

/-!
# Planar Dembowski–Ostrom monomials (Coulter–Matthews)

Write-up: `introduction.tex`, `thm:CM` and the discussion after it; `overview.tex`,
proof of the main theorem (second paragraph).

The statements are made with `IsPlanarFn` on `GaloisField p n`:

* Expanding `(x+a)^{p^i+p^j} - x^{p^i+p^j}` with the Frobenius shows that `x^{p^i+p^j}`
  (`i ≤ j`) is planar iff `z^{p^{j-i}-1} = -1` has no solution `z ≠ 0`
  (`isPlanarFn_pow_add_pow_iff_not_exists`).
* In the cyclic group `𝔽_{p^n}^×`, `-1` is a `(p^k-1)`-th power iff the image of
  `u ↦ u^{p^k-1}` has even order `(p^n-1)/(p^{gcd(n,k)}-1)`, i.e. iff `n / gcd(n,k)` is
  even (`exists_pow_pow_sub_one_eq_neg_one_iff`).  This uses `p ≥ 5` only for
  `-1 ≠ 1` and `p` odd.
* Exponents congruent modulo `p^n - 1` give the same monomial function
  (`pow_eq_pow_of_modEq_galoisField`).
-/

namespace DembowskiOstrom

open Finset

/-- **`-1 ≠ 1` in characteristic `p ≥ 5`** (write-up: `thm:CM`, quoted). -/
theorem neg_one_ne_one_of_charP_of_five_le {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (hp : 5 ≤ p) : (-1 : F) ≠ 1 := by
  intro h
  have htwo : (2 : F) = 0 := by
    calc
      (2 : F) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  have hdiv : p ∣ 2 := by exact_mod_cast (CharP.cast_eq_zero_iff F p 2).mp htwo
  have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
  omega

/-- **`-1` lies in a subgroup of `Fˣ` iff its order is even** (write-up: `thm:CM`,
quoted).  For a finite field of characteristic `p ≥ 5` (so `-1` has order `2`). -/
theorem neg_one_mem_iff_even_card {F : Type*} [Field F] [Finite F] (p : ℕ) [CharP F p]
    (hp : 5 ≤ p) (H : Subgroup Fˣ) :
    (-1 : Fˣ) ∈ H ↔ Even (Nat.card H) := by
  have hneg : (-1 : F) ≠ 1 := neg_one_ne_one_of_charP_of_five_le p hp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype H := Fintype.ofFinite H
  constructor
  · intro hmem
    let x : H := ⟨-1, hmem⟩
    have hxpow : x ^ 2 = 1 := by
      apply Subtype.ext
      apply Units.ext
      simp [x]
    have hxne : x ≠ 1 := by
      intro hx
      apply hneg
      have hcast := congrArg (fun u : H => ((u : Fˣ) : F)) hx
      simpa [x] using hcast
    have horder : orderOf x = 2 := orderOf_eq_prime_iff.2 ⟨hxpow, hxne⟩
    rw [Nat.card_eq_fintype_card, even_iff_two_dvd, ← horder]
    exact orderOf_dvd_card
  · intro heven
    have hdvd : 2 ∣ Fintype.card H := by
      rw [← Nat.card_eq_fintype_card]
      exact even_iff_two_dvd.mp heven
    obtain ⟨x, hxorder⟩ := exists_prime_orderOf_dvd_card 2 hdvd
    have hx := orderOf_eq_prime_iff.mp hxorder
    have hxfield : (((x : H) : Fˣ) : F) ^ 2 = 1 := by
      have hcast := congrArg (fun u : H => ((u : Fˣ) : F)) hx.1
      simpa using hcast
    rcases sq_eq_one_iff.mp hxfield with hone | hnegone
    · exfalso
      apply hx.2
      apply Subtype.ext
      apply Units.ext
      simpa using hone
    · have heq : ((x : H) : Fˣ) = -1 := by
        apply Units.ext
        simpa using hnegone
      rw [← heq]
      exact x.property

/-- **`-1` as a power** (write-up: `thm:CM`, quoted).  In a finite field of
characteristic `p ≥ 5`, `z^k = -1` has a solution `z ≠ 0` iff the image of
`u ↦ u^k` on `Fˣ` has even order. -/
theorem exists_pow_eq_neg_one_iff_even_card_range {F : Type*} [Field F] [Finite F]
    (p k : ℕ) [CharP F p] (hp : 5 ≤ p) :
    (∃ z : F, z ≠ 0 ∧ z ^ k = -1) ↔
      Even (Nat.card (powMonoidHom k : Fˣ →* Fˣ).range) := by
  rw [← neg_one_mem_iff_even_card p hp]
  constructor
  · rintro ⟨z, hz, hpow⟩
    rw [MonoidHom.mem_range]
    refine ⟨Units.mk0 z hz, ?_⟩
    apply Units.ext
    simpa [powMonoidHom_apply] using hpow
  · intro hmem
    rw [MonoidHom.mem_range] at hmem
    obtain ⟨u, hu⟩ := hmem
    refine ⟨(u : F), Units.ne_zero u, ?_⟩
    have hcast := congrArg (fun v : Fˣ => (v : F)) hu
    simpa [powMonoidHom_apply] using hcast

/-- **Parity of a geometric quotient** (write-up: `thm:CM`, quoted).  For odd `p ≥ 2`
and `m ≠ 0`, `(p^m - 1)/(p^{gcd(m,k)} - 1)` is even iff `m / gcd(m,k)` is even (it is a
sum of `m / gcd(m,k)` odd numbers). -/
theorem even_pow_sub_one_div_iff (p m k : ℕ) (hp2 : 2 ≤ p) (hpodd : Odd p) (hm : m ≠ 0) :
    Even ((p ^ m - 1) / (p ^ Nat.gcd m k - 1)) ↔ Even (m / Nat.gcd m k) := by
  set g := Nat.gcd m k with hg
  set s := m / g with hs
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hm)
  have hgs : g * s = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hbase : 2 ≤ p ^ g := le_trans hp2 (Nat.le_self_pow hgpos.ne' p)
  have hquot : (p ^ m - 1) / (p ^ g - 1) = ∑ x ∈ range s, (p ^ g) ^ x := by
    rw [← hgs, pow_mul]
    exact (Nat.geomSum_eq hbase s).symm
  have hpowodd (x : ℕ) : Odd ((p ^ g) ^ x) := hpodd.pow.pow
  have hmod : ∀ t : ℕ, (∑ x ∈ range t, (p ^ g) ^ x) % 2 = t % 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hpowodd t)]
        omega
  rw [hquot, Nat.even_iff, Nat.even_iff, hmod]

/-- **`-1` as a `(p^k-1)`-th power in `𝔽_{p^n}`** (write-up: `thm:CM`, quoted).  For
`p ≥ 5` and `n ≠ 0`, some `z ≠ 0` satisfies `z^{p^k-1} = -1` iff `n / gcd(n,k)` is
even. -/
theorem exists_pow_pow_sub_one_eq_neg_one_iff (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (hp : 5 ≤ p) (hn : n ≠ 0) :
    (∃ z : GaloisField p n, z ≠ 0 ∧ z ^ (p ^ k - 1) = -1) ↔ Even (n / Nat.gcd n k) := by
  calc
    (∃ z : GaloisField p n, z ≠ 0 ∧ z ^ (p ^ k - 1) = -1) ↔
        Even (Nat.card (powMonoidHom (p ^ k - 1) :
          (GaloisField p n)ˣ →* (GaloisField p n)ˣ).range) :=
      exists_pow_eq_neg_one_iff_even_card_range p (p ^ k - 1) hp
    _ ↔ Even ((p ^ n - 1) / Nat.gcd (p ^ n - 1) (p ^ k - 1)) := by
      rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, GaloisField.card p n hn]
    _ ↔ Even ((p ^ n - 1) / (p ^ Nat.gcd n k - 1)) := by
      rw [Nat.pow_sub_one_gcd_pow_sub_one]
    _ ↔ Even (n / Nat.gcd n k) :=
      even_pow_sub_one_div_iff p n k (by omega)
        ((Fact.out : p.Prime).odd_of_ne_two (by omega)) hn

/-- **Difference of a DO monomial** (write-up: `thm:CM`, quoted).  In characteristic
`p`, `(x+a)^{p^i+p^j} - x^{p^i+p^j} = a^{p^i} x^{p^j} + a^{p^j} x^{p^i} + a^{p^i+p^j}`. -/
theorem add_pow_pow_add_pow_sub (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (i j : ℕ) (x a : F) :
    (x + a) ^ (p ^ i + p ^ j) - x ^ (p ^ i + p ^ j) =
      a ^ p ^ i * x ^ p ^ j + a ^ p ^ j * x ^ p ^ i + a ^ (p ^ i + p ^ j) := by
  rw [pow_add, pow_add, pow_add, add_pow_char_pow, add_pow_char_pow]
  ring

/-- **Planarity of `x^{p^i+p^j}` via a Frobenius equation** (write-up: `thm:CM`,
quoted).  For `i ≤ j`, `x^{p^i+p^j}` is planar on `𝔽_{p^n}` iff there is no `z ≠ 0`
with `z^{p^{j-i}-1} = -1`. -/
theorem isPlanarFn_pow_add_pow_iff_not_exists (p : ℕ) [Fact p.Prime] (n i j : ℕ)
    (hij : i ≤ j) :
    IsPlanarFn (fun x : GaloisField p n ↦ x ^ (p ^ i + p ^ j)) ↔
      ¬ ∃ z : GaloisField p n, z ≠ 0 ∧ z ^ (p ^ (j - i) - 1) = -1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hq : 1 ≤ p ^ (j - i) := Nat.one_le_pow _ _ hp_pos
  have hexp : p ^ i * p ^ (j - i) = p ^ j := by
    rw [← pow_add, add_comm, Nat.sub_add_cancel hij]
  constructor
  · rintro hplan ⟨z, hz, hzratio⟩
    have hzfrobenius : z ^ p ^ (j - i) = -z := by
      calc
        z ^ p ^ (j - i) = z ^ (p ^ (j - i) - 1) * z := by
          rw [← pow_succ, Nat.sub_add_cancel hq]
        _ = -z := by rw [hzratio, neg_one_mul]
    have hzlinear : z ^ p ^ j + z ^ p ^ i = 0 := by
      have hzneg : z ^ p ^ j = -(z ^ p ^ i) := by
        calc
          z ^ p ^ j = (z ^ p ^ (j - i)) ^ p ^ i := by
            rw [← pow_mul, mul_comm, hexp]
          _ = (-z) ^ p ^ i := by rw [hzfrobenius]
          _ = -(z ^ p ^ i) := by
            rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]
      exact add_eq_zero_iff_eq_neg.mpr hzneg
    have hinj := (hplan 1 one_ne_zero).injective
    have heq :
        (z + 1) ^ (p ^ i + p ^ j) - z ^ (p ^ i + p ^ j) =
          ((0 : GaloisField p n) + 1) ^ (p ^ i + p ^ j) - 0 ^ (p ^ i + p ^ j) := by
      rw [add_pow_pow_add_pow_sub, add_pow_pow_add_pow_sub]
      simp [hp_pos.ne', hzlinear]
    exact hz (hinj heq)
  · intro hno a ha
    apply Function.Injective.bijective_of_finite
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hxyne
    have hdiff : a ^ p ^ i * (x - y) ^ p ^ j + a ^ p ^ j * (x - y) ^ p ^ i = 0 := by
      have hxy' : (x + a) ^ (p ^ i + p ^ j) - x ^ (p ^ i + p ^ j) =
          (y + a) ^ (p ^ i + p ^ j) - y ^ (p ^ i + p ^ j) := hxy
      rw [add_pow_pow_add_pow_sub p i j x a, add_pow_pow_add_pow_sub p i j y a] at hxy'
      rw [sub_pow_char_pow, sub_pow_char_pow]
      linear_combination hxy'
    set z : GaloisField p n := (x - y) / a with hzdef
    have hz : z ≠ 0 := div_ne_zero hxyne ha
    have hxa : x - y = a * z := by
      rw [hzdef]
      field_simp
    have hfactor : a ^ (p ^ i + p ^ j) * (z ^ p ^ j + z ^ p ^ i) = 0 := by
      calc
        a ^ (p ^ i + p ^ j) * (z ^ p ^ j + z ^ p ^ i) =
            a ^ p ^ i * (x - y) ^ p ^ j + a ^ p ^ j * (x - y) ^ p ^ i := by
          rw [hxa, pow_add, mul_pow, mul_pow]
          ring
        _ = 0 := hdiff
    have hzlinear : z ^ p ^ j + z ^ p ^ i = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero _ ha)
    set w : GaloisField p n := z ^ p ^ i with hwdef
    have hw : w ≠ 0 := pow_ne_zero _ hz
    have hwlinear : w ^ p ^ (j - i) + w = 0 := by
      rw [hwdef, ← pow_mul, hexp]
      exact hzlinear
    have hwfrobenius : w ^ p ^ (j - i) = -w := eq_neg_of_add_eq_zero_left hwlinear
    have hwratio : w ^ (p ^ (j - i) - 1) = -1 := by
      apply mul_right_cancel₀ hw
      rw [← pow_succ, Nat.sub_add_cancel hq, neg_one_mul]
      exact hwfrobenius
    exact hno ⟨w, hw, hwratio⟩

/-- **Coulter–Matthews criterion for `x^{p^i+p^j}`** (write-up: `thm:CM`, quoted).
For `p ≥ 5`, `n ≠ 0` and `i ≤ j`, `x^{p^i+p^j}` is planar on `𝔽_{p^n}` iff
`n / gcd(n, j-i)` is odd. -/
theorem isPlanarFn_pow_add_pow_iff (p : ℕ) [Fact p.Prime] (n i j : ℕ) (hp : 5 ≤ p)
    (hn : n ≠ 0) (hij : i ≤ j) :
    IsPlanarFn (fun x : GaloisField p n ↦ x ^ (p ^ i + p ^ j)) ↔
      Odd (n / Nat.gcd n (j - i)) := by
  rw [isPlanarFn_pow_add_pow_iff_not_exists p n i j hij,
    exists_pow_pow_sub_one_eq_neg_one_iff p n (j - i) hp hn, Nat.not_even_iff_odd]

/-- **Exponents modulo `p^n - 1`** (write-up: proof of the main theorem, `overview.tex`).
If `d ≡ e (mod p^n - 1)` with `d, e > 0`, then `x^d = x^e` on `𝔽_{p^n}` (`n ≠ 0`). -/
theorem pow_eq_pow_of_modEq_galoisField (p : ℕ) [Fact p.Prime] {n d e : ℕ} (hn : n ≠ 0)
    (hd : 0 < d) (he : 0 < e) (hmod : d ≡ e [MOD p ^ n - 1]) (x : GaloisField p n) :
    x ^ d = x ^ e := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow hd.ne', zero_pow he.ne']
  · let : Fintype (GaloisField p n) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p n hn
    have hq1 : x ^ (p ^ n - 1) = 1 := by
      have hpow := FiniteField.pow_card_sub_one_eq_one x hx
      rwa [hcard] at hpow
    have hreduce : ∀ k : ℕ, x ^ k = x ^ (k % (p ^ n - 1)) := by
      intro k
      conv_lhs => rw [← Nat.div_add_mod k (p ^ n - 1)]
      rw [pow_add, pow_mul, hq1, one_pow, one_mul]
    have hmod' : d % (p ^ n - 1) = e % (p ^ n - 1) := hmod
    rw [hreduce d, hreduce e, hmod']

/-- **Coulter–Matthews** (Coulter–Matthews 1997, Thm. 3.3;
write-up: `thm:CM`, quoted).  For a prime `p ≥ 5`, `n ≥ 1` and `α ≥ 0`, the monomial
`x^{p^α + 1}` is planar on `𝔽_{p^n}` iff `n / gcd(α, n)` is odd.  Proved here
(`isPlanarFn_pow_add_pow_iff` with `i = 0`, `j = α`). -/
theorem isPlanarFn_pow_pow_add_one_iff (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (n α : ℕ) (hn : 0 < n) :
    IsPlanarFn (fun x : GaloisField p n ↦ x ^ (p ^ α + 1)) ↔ Odd (n / Nat.gcd α n) := by
  have h := isPlanarFn_pow_add_pow_iff p n 0 α hp hn.ne' (Nat.zero_le α)
  rw [pow_zero, Nat.sub_zero, Nat.add_comm 1, Nat.gcd_comm n α] at h
  exact h

/-- **Planarity of monomials with a DO exponent** (write-up: proof of
the main theorem, `overview.tex` Section "Proof of the main theorem", second
paragraph).  If `d ≡ p^i + p^j (mod p^n - 1)` with `i ≤ j`, `d > 0`, then `x^d` is
planar on `𝔽_{p^n}` iff `n / gcd(j - i, n)` is odd.  Proof: `x^d = x^{p^i+p^j}` on
`𝔽_{p^n}` (`pow_eq_pow_of_modEq_galoisField`) and `isPlanarFn_pow_add_pow_iff`. -/
theorem isPlanarFn_pow_iff_of_modEq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (n d i j : ℕ) (hn : 0 < n) (hd : 0 < d) (hij : i ≤ j)
    (hmod : d ≡ p ^ i + p ^ j [MOD p ^ n - 1]) :
    IsPlanarFn (fun x : GaloisField p n ↦ x ^ d) ↔ Odd (n / Nat.gcd (j - i) n) := by
  have hpos : 0 < p ^ i + p ^ j :=
    Nat.add_pos_left (pow_pos (Fact.out : p.Prime).pos i) _
  have hfun : (fun x : GaloisField p n ↦ x ^ d) = (fun x ↦ x ^ (p ^ i + p ^ j)) :=
    funext (pow_eq_pow_of_modEq_galoisField p hn.ne' hd hpos hmod)
  rw [hfun, isPlanarFn_pow_add_pow_iff p n i j hp hn.ne' hij, Nat.gcd_comm n (j - i)]

end DembowskiOstrom
