module

public import DembowskiOstrom.Configurations.Groups

@[expose] public section

/-!
# Configurations on a cycle and residue classes

Write-up: `digits.tex`, Section "Configurations" (`sec:configurations`), from the
definition of `H_n` and `x_n(z)` to `lem:cyclic`.

* `H_n = H_{ℤ/nℤ, 1}` is `configurations p (1 : ZMod n)`.
* `x_n(z)` is `toConfig p n z` (defined in `Basic/Configurations`).
* The reduction `π : ℤ/nℤ → ℤ/hℤ` for `h ∣ n` is `reductionHom hdvd`.
* The map `μ : ℤ/N_hℤ → ℤ/N_nℤ` induced by multiplication by `N_n/N_h` is
  `inflate p n h` (defined through the representative `⟨z⟩`, so it is a plain function;
  that it is additive for `h ∣ n` is `inflate_add`).  It is also the `μ` of
  `lem:restriction` (overview.tex) and is used in primefactors.tex, localization.tex
  and smallradical.tex.

Standing hypotheses: `2 ≤ p` (the write-up has `p` an odd prime) and `[NeZero n]`
(i.e. `n ≥ 1`, which makes `ZMod n` a `Fintype`).
-/

namespace DembowskiOstrom

/-- The reduction `π : ℤ/nℤ → ℤ/hℤ` modulo a divisor `h` of `n` (write-up:
`lem:cyclic`(c), `prop:graph`(d), digits.tex). -/
def reductionHom {n h : ℕ} (hdvd : h ∣ n) : ZMod n →+ ZMod h :=
  (ZMod.castHom hdvd (ZMod h)).toAddMonoidHom

/-- The map `μ : ℤ/N_hℤ → ℤ/N_nℤ`, `z ↦ (N_n / N_h) ⟨z⟩`, induced by multiplication by
`N_n/N_h` (write-up: `lem:cyclic`(c), digits.tex; also `lem:restriction`,
overview.tex).  It is a homomorphism when `h ∣ n` (`inflate_add`). -/
def inflate (p n h : ℕ) (z : ZMod (p ^ h - 1)) : ZMod (p ^ n - 1) :=
  ((z.val * ((p ^ n - 1) / (p ^ h - 1)) : ℕ) : ZMod (p ^ n - 1))

/-- **`a/N ≡ b/N (mod 1)` when `a ≡ b (mod N)`** (write-up: remark before `lem:cyclic`,
digits.tex; the basic computation behind every assertion of `lem:cyclic`). -/
theorem coe_intCast_div_eq_of_cast_eq {N : ℕ} (hN : 0 < N) {a b : ℤ}
    (h : (a : ZMod N) = (b : ZMod N)) :
    (((a : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) = (((b : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h
  apply coe_eq_coe_of_sub_eq_intCast (k := -j)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj' : (b : ℝ) - a = N * j := by exact_mod_cast hj
  field_simp
  push_cast
  linarith

/-- **`p^{N_m} = 1`, i.e. `p^m = 1` in `ℤ/(p^m - 1)ℤ`** (write-up: "`p^n ≡ 1 (mod N_n)`",
remark before `lem:cyclic`). -/
theorem pow_eq_one_zmod {p : ℕ} (hp : 1 ≤ p) (m : ℕ) : (p : ZMod (p ^ m - 1)) ^ m = 1 := by
  have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp
  have := congrArg (fun k : ℕ ↦ (k : ZMod (p ^ m - 1))) (show p ^ m = p ^ m - 1 + 1 by omega)
  simp only [Nat.cast_pow, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at this
  exact this

/-- **`p^k = p^{k mod m}` in `ℤ/(p^m - 1)ℤ`** (write-up: "`p^a` is a well-defined element of
`ℤ/N_nℤ` for `a ∈ ℤ/nℤ`", remark before `lem:cyclic`). -/
theorem pow_mod_eq_pow_zmod {p : ℕ} (hp : 1 ≤ p) (m k : ℕ) :
    (p : ZMod (p ^ m - 1)) ^ (k % m) = (p : ZMod (p ^ m - 1)) ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, pow_eq_one_zmod hp, one_pow, mul_one]

/-- **`p^k = p^{⟨g⟩}` in `ℤ/N_nℤ` for `k ≡ g (mod n)`** (write-up: remark before
`lem:cyclic`). -/
theorem pow_eq_pow_val_zmod {p n : ℕ} (hp : 1 ≤ p) [NeZero n] {g : ZMod n} {k : ℕ}
    (hk : (k : ZMod n) = g) :
    (p : ZMod (p ^ n - 1)) ^ k = (p : ZMod (p ^ n - 1)) ^ g.val := by
  rw [← hk, ZMod.val_natCast, pow_mod_eq_pow_zmod hp]

variable {p n : ℕ}

/-- `N_n > 0` for `p ≥ 2`, `n ≥ 1`. -/
theorem pow_sub_one_pos_of_neZero (hp : 2 ≤ p) [NeZero n] : 0 < p ^ n - 1 := by
  have : 1 < p ^ n := Nat.one_lt_pow (NeZero.ne n) (by omega)
  omega

/-- **`x_n(z)_g` from a representative of `p^{⟨g⟩} z`** (write-up: remark before
`lem:cyclic`): `x_n(z)_g` is the class of `a / N_n` for every integer `a` congruent to
`p^{⟨g⟩} ⟨z⟩` modulo `N_n`. -/
theorem toConfig_apply_eq_of_cast_eq (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1))
    (g : ZMod n) {a : ℤ} (ha : (a : ZMod (p ^ n - 1)) = (p : ZMod (p ^ n - 1)) ^ g.val * z) :
    toConfig p n z g = (((a : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) := by
  have hN := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  unfold toConfig
  have e : (p : ℝ) ^ g.val * (z.val : ℝ) = (((p ^ g.val * z.val : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [e]
  apply coe_intCast_div_eq_of_cast_eq hN
  rw [ha]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- **Coordinates of `x_n(z)` from arbitrary representatives** (write-up:
remark before `lem:cyclic`, digits.tex).  `x_n(z)_g` is the class of `p^k t / N_n` for
every natural `k` in the class `g` and every integer `t` in the class `z`; this is the
well-definedness statement "`p^g` stands for `p^{g̃}` for any `g̃ ≥ 0` in the class
`g`". -/
theorem toConfig_apply_of_cast_eq (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1))
    (g : ZMod n) {k : ℕ} (hk : (k : ZMod n) = g) {t : ℤ}
    (ht : (t : ZMod (p ^ n - 1)) = z) :
    toConfig p n z g =
      (((p : ℝ) ^ k * (t : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) := by
  have e : (p : ℝ) ^ k * (t : ℝ) = (((p : ℤ) ^ k * t : ℤ) : ℝ) := by push_cast; ring
  rw [e]
  apply toConfig_apply_eq_of_cast_eq hp
  push_cast
  rw [ht, pow_eq_pow_val_zmod (by omega) hk]

/-- **Fractional parts of the coordinates of `x_n(z)`** (write-up: used in
the proofs of `lem:units`(c), `lem:heights`(d); smallradical.tex, `lem:periodoneiso`(c)):
`{x_n(z)_g} = ⟨p^g z⟩ / N_n`. -/
theorem frac_toConfig (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) (g : ZMod n) :
    frac (toConfig p n z g) =
      ((((p : ZMod (p ^ n - 1)) ^ g.val * z).val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ)) := by
  have hN := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  have hN' : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  set w := (p : ZMod (p ^ n - 1)) ^ g.val * z
  have h := toConfig_apply_eq_of_cast_eq hp z g (a := (w.val : ℤ))
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  apply frac_eq_of_mem_Ico (by positivity) _ (by rw [h]; push_cast; rfl)
  rw [div_lt_one hN']
  exact_mod_cast ZMod.val_lt w

/-- `x_n(0) = 0`. -/
theorem toConfig_zero : toConfig p n 0 = 0 := by
  funext g
  simp [toConfig]

/-- **`z ↦ x_n(z)` is additive** (write-up: `lem:cyclic`(a), digits.tex).
Used in lifting.tex, strip.tex, smallradical.tex. -/
theorem toConfig_add (hp : 2 ≤ p) [NeZero n] (z z' : ZMod (p ^ n - 1)) :
    toConfig p n (z + z') = toConfig p n z + toConfig p n z' := by
  have hN := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  funext g
  simp only [Pi.add_apply]
  rw [toConfig_apply_eq_of_cast_eq hp (z + z') g (a := ((p : ℤ) ^ g.val * (z.val + z'.val)))
    (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
  rw [toConfig_apply_eq_of_cast_eq hp z g (a := ((p : ℤ) ^ g.val * z.val))
    (by push_cast; rw [ZMod.natCast_zmod_val])]
  rw [toConfig_apply_eq_of_cast_eq hp z' g (a := ((p : ℤ) ^ g.val * z'.val))
    (by push_cast; rw [ZMod.natCast_zmod_val])]
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- `x_n(-z) = -x_n(z)` (write-up: `lem:cyclic`(a); used in the proof of
`prop:graph`(c)). -/
theorem toConfig_neg (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    toConfig p n (-z) = -toConfig p n z := by
  have h := toConfig_add hp (-z) z
  rw [neg_add_cancel, toConfig_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- `x_n(z - z') = x_n(z) - x_n(z')` (write-up: `lem:cyclic`(a)). -/
theorem toConfig_sub (hp : 2 ≤ p) [NeZero n] (z z' : ZMod (p ^ n - 1)) :
    toConfig p n (z - z') = toConfig p n z - toConfig p n z' := by
  rw [sub_eq_add_neg, toConfig_add hp, toConfig_neg hp, sub_eq_add_neg]

/-- **`x_n(z)` is a configuration** (write-up: `lem:cyclic`(a), digits.tex):
`x_n(z) ∈ H_n`. -/
theorem toConfig_mem_configurations (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    toConfig p n z ∈ configurations p (1 : ZMod n) := by
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos_of_neZero (n := n) hp).ne'⟩
  intro g
  rw [toConfig_apply_of_cast_eq hp z (g + 1) (k := g.val + 1) (t := z.val)
    (by push_cast; rw [ZMod.natCast_zmod_val]) (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])]
  unfold toConfig
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- **`|H_n| = N_n`** (write-up: `lem:Hgroup`(b) for `G = ℤ/nℤ`, `σ = 1`,
as used in the proofs of `lem:cyclic`(a) and `prop:graph`(a)). -/
theorem card_configurations_one (hp : 2 ≤ p) [NeZero n] :
    Nat.card (configurations p (1 : ZMod n)) = p ^ n - 1 := by
  rw [card_configurations hp, ZMod.addOrderOf_one, ZMod.card, Nat.div_self (NeZero.pos n),
    pow_one]

/-- **`z ↦ x_n(z)` is injective** (write-up: `lem:cyclic`(a), digits.tex).
Used in lifting.tex, strip.tex, smallradical.tex. -/
theorem toConfig_injective (hp : 2 ≤ p) [NeZero n] :
    Function.Injective (toConfig p n) := by
  have hN := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  have hN' : ((p ^ n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  intro z z' h
  have h0 : toConfig p n (z - z') = 0 := by rw [toConfig_sub hp, h, sub_self]
  have hf := frac_toConfig hp (z - z') 0
  rw [h0, Pi.zero_apply, frac_zero, ZMod.val_zero, pow_zero, one_mul, eq_comm,
    div_eq_zero_iff] at hf
  rcases hf with hf | hf
  · have : (z - z').val = 0 := by exact_mod_cast hf
    rw [ZMod.val_eq_zero, sub_eq_zero] at this
    exact this
  · exact absurd hf hN'

/-- **Every element of `H_n` is some `x_n(z)`** (write-up: `lem:cyclic`(a),
digits.tex).  Used in strip.tex and smallradical.tex. -/
theorem toConfig_surjective (hp : 2 ≤ p) [NeZero n] {x : ZMod n → UnitAddCircle}
    (hx : x ∈ configurations p (1 : ZMod n)) : ∃ z, toConfig p n z = x := by
  have hN := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  have : Finite (configurations p (1 : ZMod n)) := finite_configurations hp _
  let f : ZMod (p ^ n - 1) → configurations p (1 : ZMod n) := fun z ↦
    ⟨toConfig p n z, toConfig_mem_configurations hp z⟩
  have hf : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun z z' h ↦ toConfig_injective hp (congrArg Subtype.val h), ?_⟩
    rw [Nat.card_zmod, card_configurations_one hp]
  obtain ⟨z, hz⟩ := hf.2 ⟨x, hx⟩
  exact ⟨z, congrArg Subtype.val hz⟩

/-- **`z ↦ x_n(z)` is an isomorphism `ℤ/N_nℤ ≅ H_n`** (write-up:
`lem:cyclic`(a), digits.tex), packaged as an `AddEquiv` whose underlying map is
`toConfig p n`. -/
theorem exists_addEquiv_toConfig (hp : 2 ≤ p) [NeZero n] :
    ∃ e : ZMod (p ^ n - 1) ≃+ configurations p (1 : ZMod n),
      ∀ z, (e z : ZMod n → UnitAddCircle) = toConfig p n z := by
  let f : ZMod (p ^ n - 1) →+ configurations p (1 : ZMod n) :=
    { toFun := fun z ↦ ⟨toConfig p n z, toConfig_mem_configurations hp z⟩
      map_zero' := Subtype.ext toConfig_zero
      map_add' := fun z z' ↦ Subtype.ext (toConfig_add hp z z') }
  have hf : Function.Bijective f := by
    constructor
    · exact fun z z' h ↦ toConfig_injective hp (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨z, hz⟩ := toConfig_surjective hp hx
      exact ⟨z, Subtype.ext hz⟩
  exact ⟨AddEquiv.ofBijective f hf, fun z ↦ rfl⟩

/-- **Multiplication by `p^a` is the shift `S^a`** (write-up:
`lem:cyclic`(b), digits.tex): `x(p^a z) = S^a x(z)`. -/
theorem toConfig_pow_mul (hp : 2 ≤ p) [NeZero n] (a : ZMod n) (z : ZMod (p ^ n - 1)) :
    toConfig p n ((p : ZMod (p ^ n - 1)) ^ a.val * z) = shift a (toConfig p n z) := by
  have hN := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  funext g
  simp only [shift]
  rw [toConfig_apply_eq_of_cast_eq hp _ g (a := ((p : ℤ) ^ (g.val + a.val) * z.val))
    (by push_cast; rw [ZMod.natCast_zmod_val, pow_add, mul_assoc])]
  rw [toConfig_apply_eq_of_cast_eq hp z (g + a) (a := ((p : ℤ) ^ (g.val + a.val) * z.val))
    (by push_cast; rw [ZMod.natCast_zmod_val,
      pow_eq_pow_val_zmod (by omega) (by push_cast; rw [ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val])])]

/-- `x(pz) = S x(z)` (write-up: `lem:cyclic`(b), "in particular",
digits.tex). -/
theorem toConfig_p_mul (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    toConfig p n ((p : ZMod (p ^ n - 1)) * z) = shift (1 : ZMod n) (toConfig p n z) := by
  rw [← toConfig_pow_mul hp]
  congr 2
  rw [← pow_eq_pow_val_zmod (k := 1) (by omega) (by simp), pow_one]

/-- **Circulants and multiplication** (write-up: `lem:cyclic`(b),
digits.tex): `x(∑_a c_a p^a z) = ∑_a c_a S^a x(z)` for integers `c_a`,
`a ∈ ℤ/nℤ`, where `p^a = p^{⟨a⟩}`.  Used in lifting.tex, strip.tex (`eq:AS`),
smallradical.tex. -/
theorem toConfig_sum_mul (hp : 2 ≤ p) [NeZero n] (c : ZMod n → ℤ) (z : ZMod (p ^ n - 1)) :
    toConfig p n
        ((∑ a : ZMod n, (c a : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ a.val) * z) =
      circulant c (toConfig p n z) := by
  let φ : ZMod (p ^ n - 1) →+ (ZMod n → UnitAddCircle) :=
    { toFun := toConfig p n
      map_zero' := toConfig_zero
      map_add' := toConfig_add hp }
  have hφ : ∀ w, φ w = toConfig p n w := fun _ ↦ rfl
  funext g
  rw [Finset.sum_mul, ← hφ, map_sum]
  simp only [Finset.sum_apply, circulant]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Pi.smul_apply, hφ, toConfig_pow_mul hp]
  rfl

/-- **`(N_n / N_h) N_h = N_n` for `h ∣ n`** (write-up: `lem:cyclic`(c), "`μ` is induced by
multiplication by `N_n/N_h`"). -/
theorem inflate_mul_aux {h : ℕ} (hdvd : h ∣ n) :
    (p ^ n - 1) / (p ^ h - 1) * (p ^ h - 1) = p ^ n - 1 := by
  apply Nat.div_mul_cancel
  obtain ⟨r, rfl⟩ := hdvd
  simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ h) 1 r

/-- **`μ` only depends on residues modulo `N_h`** (write-up: `lem:cyclic`(c)):
`(x mod N_h) · N_n/N_h ≡ x · N_n/N_h (mod N_n)`. -/
theorem cast_mod_mul_inflate {h : ℕ} (hdvd : h ∣ n) (x : ℕ) :
    ((x % (p ^ h - 1) * ((p ^ n - 1) / (p ^ h - 1)) : ℕ) : ZMod (p ^ n - 1)) =
      ((x * ((p ^ n - 1) / (p ^ h - 1)) : ℕ) : ZMod (p ^ n - 1)) := by
  have hMN := inflate_mul_aux (p := p) hdvd
  conv_rhs => rw [← Nat.mod_add_div x (p ^ h - 1)]
  rw [add_mul, mul_comm (p ^ h - 1), mul_assoc, mul_comm (p ^ h - 1), hMN, Nat.cast_add,
    Nat.cast_mul (x / (p ^ h - 1)), ZMod.natCast_self, mul_zero, add_zero]

/-- **`μ` is additive** (write-up: `lem:cyclic`(c), "the homomorphism that
is induced by multiplication by `N_n/N_h`"; used in primefactors.tex and
localization.tex). -/
theorem inflate_add (hp : 2 ≤ p) [NeZero n] {h : ℕ} (hdvd : h ∣ n)
    (z z' : ZMod (p ^ h - 1)) : inflate p n h (z + z') = inflate p n h z + inflate p n h z' := by
  have hh : 0 < h := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos n)
  have : NeZero h := ⟨hh.ne'⟩
  have hNh := pow_sub_one_pos_of_neZero (n := h) hp
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  have hMN := inflate_mul_aux (p := p) hdvd
  unfold inflate
  rw [ZMod.val_add, cast_mod_mul_inflate (p := p) hdvd]
  push_cast
  ring

/-- **`μ(d' z') = d μ(z')`** where `d'` is the image of `d` in `ℤ/N_hℤ`
(write-up: proof of `prop:graph`(d), digits.tex; also `lem:restriction`, overview.tex).
Used in primefactors.tex, localization.tex, smallradical.tex. -/
theorem inflate_reduceExponent_mul (hp : 2 ≤ p) [NeZero n] {h : ℕ} (hdvd : h ∣ n)
    (d : ZMod (p ^ n - 1)) (z' : ZMod (p ^ h - 1)) :
    inflate p n h (reduceExponent p n h d * z') = d * inflate p n h z' := by
  have hh : 0 < h := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos n)
  have : NeZero h := ⟨hh.ne'⟩
  have hNh := pow_sub_one_pos_of_neZero (n := h) hp
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos_of_neZero (n := n) hp).ne'⟩
  unfold inflate reduceExponent
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, cast_mod_mul_inflate (p := p) hdvd]
  conv_rhs => rw [← ZMod.natCast_zmod_val d]
  push_cast
  ring

/-- **Pullback along the reduction modulo a divisor** (write-up:
`lem:cyclic`(c), digits.tex).  For `h ∣ n` and `z' ∈ ℤ/N_hℤ`,
`π^* x_h(z') = x_n(μ(z'))`.  Used in smallradical.tex, primefactors.tex,
localization.tex. -/
theorem pullback_toConfig (hp : 2 ≤ p) [NeZero n] {h : ℕ} (hdvd : h ∣ n)
    (z' : ZMod (p ^ h - 1)) :
    pullback (reductionHom hdvd) (toConfig p h z') = toConfig p n (inflate p n h z') := by
  have hh : 0 < h := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos n)
  have : NeZero h := ⟨hh.ne'⟩
  have hNh := pow_sub_one_pos_of_neZero (n := h) hp
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  have hNn := pow_sub_one_pos_of_neZero (n := n) hp
  have : NeZero (p ^ n - 1) := ⟨hNn.ne'⟩
  have hMN := inflate_mul_aux (p := p) hdvd
  funext g
  simp only [pullback]
  -- the coordinate of `x_h(z')` at `π g`, as the class of `p^{⟨g⟩} ⟨z'⟩ / N_h`
  have hπ : ((g.val : ℕ) : ZMod h) = reductionHom hdvd g := by
    change ((g.val : ℕ) : ZMod h) = ZMod.castHom hdvd (ZMod h) g
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [toConfig_apply_of_cast_eq hp z' (reductionHom hdvd g) hπ (t := z'.val)
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])]
  set M := (p ^ n - 1) / (p ^ h - 1) with hM
  rw [toConfig_apply_eq_of_cast_eq hp _ g
    (a := (((p ^ g.val * (z'.val * M) : ℕ) : ℤ)))
    (by unfold inflate; rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow])]
  congr 1
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, zero_mul] at hMN; omega
    · exact h0
  have hNh' : ((p ^ h - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNh.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hMN' : (M : ℝ) * ((p ^ h - 1 : ℕ) : ℝ) = ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hMN
  rw [← hMN']
  push_cast
  field_simp

end DembowskiOstrom
