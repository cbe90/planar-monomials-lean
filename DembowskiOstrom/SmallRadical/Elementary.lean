module

public import Mathlib.Data.Nat.PrimeFin
public import DembowskiOstrom.Basic.CyclicPolyAPI
public import DembowskiOstrom.Overview.DigitSums
public import DembowskiOstrom.Overview.Restriction
public import DembowskiOstrom.Localization.Defs

@[expose] public section

/-!
# Elementary facts used in the proof of `prop:smallradical`

Write-up: `smallradical.tex`, Section "Proof of Proposition `prop:smallradical`"
(`sec:smallradicalproof`), Steps 2, 4, 5 and 7; and the uniqueness of the DO
representation (`overview.tex`, Section "Admissible exponents", after `def:DO`).

These are small arithmetic statements:

* reduction of exponents along divisors (`reduceExponent` is a ring homomorphism and is
  transitive);
* uniqueness of the DO representation for `p ≥ 5` (Step 5);
* multiplication by a power of `p` preserves admissibility, DO exponents, minimal
  counterexamples and sparse relations (Step 2, "normalization");
* elementary properties of `[a]_h = centredResidue h a` (Steps 4 and 5);
* a divisor of `n` in a prescribed range (Step 7).
-/

namespace DembowskiOstrom.SmallRadical

open CyclicPoly

variable {p n : ℕ}

/-! ### Reduction of exponents -/

/-- `N_h ∣ N_n` for `h ∣ n` (write-up: Step 2 of the proof of `prop:smallradical`). -/
theorem pow_sub_one_dvd_of_dvd {h : ℕ} (hdvd : h ∣ n) : p ^ h - 1 ∣ p ^ n - 1 :=
  Nat.pow_sub_one_dvd_pow_sub_one p hdvd

/-- For `h ∣ n` and `n ≥ 1`, `reduceExponent p n h` is the reduction ring homomorphism
`ℤ/N_nℤ → ℤ/N_hℤ` (write-up: Step 2 of the proof of `prop:smallradical`). -/
theorem reduceExponent_eq_castHom (hp : 2 ≤ p) (hn : 0 < n) {h : ℕ} (hdvd : h ∣ n)
    (x : ZMod (p ^ n - 1)) :
    reduceExponent p n h x =
      ZMod.castHom (pow_sub_one_dvd_of_dvd (p := p) hdvd) (ZMod (p ^ h - 1)) x := by
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos hp hn).ne'⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rfl

/-- **Reduction is multiplicative** (write-up: used in Steps 2 and 5 of the proof of
`prop:smallradical`): for `h ∣ n`, the image of `x y` in `ℤ/N_hℤ` is the product of the
images. -/
theorem reduceExponent_mul (hp : 2 ≤ p) (hn : 0 < n) {h : ℕ} (_hh : 0 < h) (hdvd : h ∣ n)
    (x y : ZMod (p ^ n - 1)) :
    reduceExponent p n h (x * y) = reduceExponent p n h x * reduceExponent p n h y := by
  simp only [reduceExponent_eq_castHom hp hn hdvd, map_mul]

/-- **Reduction of `p^a + p^b`** (write-up: used in Steps 2 and 5 of the proof of
`prop:smallradical`): for `h ∣ n`, the image of `p^a + p^b` in `ℤ/N_hℤ` is `p^a + p^b`. -/
theorem reduceExponent_pow_add_pow (hp : 2 ≤ p) (hn : 0 < n) {h : ℕ} (_hh : 0 < h)
    (hdvd : h ∣ n) (a b : ℕ) :
    reduceExponent p n h ((p : ZMod (p ^ n - 1)) ^ a + (p : ZMod (p ^ n - 1)) ^ b) =
      (p : ZMod (p ^ h - 1)) ^ a + (p : ZMod (p ^ h - 1)) ^ b := by
  simp only [reduceExponent_eq_castHom hp hn hdvd, map_add, map_pow, map_natCast]

/-- **Reduction is transitive** (write-up: Step 5 of the proof of `prop:smallradical`,
"since `n₀` divides `n/ℓ`"): for `h ∣ h' ∣ n`, reducing from `ℤ/N_nℤ` to `ℤ/N_{h'}ℤ` and then
to `ℤ/N_hℤ` is the reduction from `ℤ/N_nℤ` to `ℤ/N_hℤ`. -/
theorem reduceExponent_reduceExponent (hp : 2 ≤ p) (hn : 0 < n) {h h' : ℕ} (_hh : 0 < h)
    (hhh' : h ∣ h') (hh'n : h' ∣ n) (d : ZMod (p ^ n - 1)) :
    reduceExponent p h' h (reduceExponent p n h' d) = reduceExponent p n h d := by
  have hh' : 0 < h' := Nat.pos_of_dvd_of_pos hh'n hn
  rw [reduceExponent_eq_castHom hp hn hh'n, reduceExponent_eq_castHom hp hh' hhh',
    reduceExponent_eq_castHom hp hn (hhh'.trans hh'n), ← RingHom.comp_apply]
  congr 1
  exact RingHom.ext_zmod _ _

/-! ### Uniqueness of the DO representation -/

/-- If `p ≥ 3`, `i ≤ j`, `i' ≤ j'` and `p^i + p^j = p^{i'} + p^{j'}` then `i = i'` and
`j = j'` (write-up: `overview.tex`, uniqueness of the DO representation). -/
theorem eq_of_pow_add_pow_eq_of_le (hp : 3 ≤ p) {i j i' j' : ℕ} (hij : i ≤ j) (hij' : i' ≤ j')
    (h : p ^ i + p ^ j = p ^ i' + p ^ j') : i = i' ∧ j = j' := by
  -- `p^i + p^j = p^i * u` with `p ∤ u`
  have key : ∀ a b : ℕ, a ≤ b → p ^ a + p ^ b = p ^ a * (1 + p ^ (b - a)) ∧
      ¬ p ∣ 1 + p ^ (b - a) := by
    intro a b hab
    refine ⟨by rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hab], ?_⟩
    intro hdvd
    rcases Nat.eq_zero_or_pos (b - a) with h0 | h0
    · rw [h0, pow_zero] at hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · have h2 : p ∣ p ^ (b - a) := dvd_pow_self p h0.ne'
      have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at hdvd)
      have := Nat.le_of_dvd (by norm_num) h3
      omega
  obtain ⟨e1, n1⟩ := key i j hij
  obtain ⟨e2, n2⟩ := key i' j' hij'
  have hp0 : 0 < p := by omega
  have hii : i = i' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · apply n1
      have : p ^ i * (1 + p ^ (j - i)) = p ^ i * (p ^ (i' - i) * (1 + p ^ (j' - i'))) := by
        rw [← e1, h, e2, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [Nat.mul_left_cancel (pow_pos hp0 i) this]
      exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    · apply n2
      have : p ^ i' * (1 + p ^ (j' - i')) = p ^ i' * (p ^ (i - i') * (1 + p ^ (j - i))) := by
        rw [← e2, ← h, e1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [Nat.mul_left_cancel (pow_pos hp0 i') this]
      exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  subst hii
  refine ⟨rfl, ?_⟩
  have : p ^ j = p ^ j' := by omega
  exact Nat.pow_right_injective (by omega) this

/-- If `p ≥ 3` and `p^i + p^j = p^{i'} + p^{j'}` then `{i, j} = {i', j'}` (write-up:
`overview.tex`, uniqueness of the DO representation). -/
theorem eq_or_eq_of_pow_add_pow_eq (hp : 3 ≤ p) {i j i' j' : ℕ}
    (h : p ^ i + p ^ j = p ^ i' + p ^ j') : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  rcases le_total i j with hij | hij <;> rcases le_total i' j' with hij' | hij'
  · exact Or.inl (eq_of_pow_add_pow_eq_of_le hp hij hij' h)
  · obtain ⟨h1, h2⟩ := eq_of_pow_add_pow_eq_of_le hp hij hij' (by rw [h, add_comm])
    exact Or.inr ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := eq_of_pow_add_pow_eq_of_le hp hij hij' (by rw [add_comm, h])
    exact Or.inr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := eq_of_pow_add_pow_eq_of_le hp hij hij' (by rw [add_comm, h, add_comm])
    exact Or.inl ⟨h2, h1⟩

/-- For `p ≥ 4` and `i, j < n`, `p^i + p^j < N_n` (write-up: `overview.tex`, uniqueness of the
DO representation). -/
theorem pow_add_pow_lt_pow_sub_one (hp : 4 ≤ p) {i j : ℕ} (hi : i < n) (hj : j < n) :
    p ^ i + p ^ j < p ^ n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : p ^ i ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p ^ j ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
  have h4 : p ^ (k + 1) = p ^ k * p := pow_succ p k
  have h5 : p ^ k * 4 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
  omega

/-- **Uniqueness of the DO representation** (write-up: `overview.tex`, after `def:DO`;
used in Step 5 of the proof of `prop:smallradical`).  For `p ≥ 5` the integers `p^i + p^j`,
`0 ≤ i ≤ j < n`, are distinct and lie in `[2, N_n - 1]`; hence if `p^a + p^b = p^{a'} + p^{b'}`
in `ℤ/N_nℤ`, then `{a, b} = {a', b'}` modulo `n`. -/
theorem natCast_eq_of_pow_add_pow_eq (hp : 5 ≤ p) (hn : 0 < n) {a b a' b' : ℕ}
    (h : (p : ZMod (p ^ n - 1)) ^ a + (p : ZMod (p ^ n - 1)) ^ b =
      (p : ZMod (p ^ n - 1)) ^ a' + (p : ZMod (p ^ n - 1)) ^ b') :
    ((a : ZMod n) = a' ∧ (b : ZMod n) = b') ∨ ((a : ZMod n) = b' ∧ (b : ZMod n) = a') := by
  have hp0 : 0 < p := by omega
  rw [← p_pow_mod_n hp0 a, ← p_pow_mod_n hp0 b, ← p_pow_mod_n hp0 a',
    ← p_pow_mod_n hp0 b'] at h
  simp only [← Nat.cast_pow, ← Nat.cast_add] at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (pow_add_pow_lt_pow_sub_one (by omega)
      (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)),
    Nat.mod_eq_of_lt (pow_add_pow_lt_pow_sub_one (by omega) (Nat.mod_lt _ hn)
      (Nat.mod_lt _ hn))] at h
  simp only [ZMod.natCast_eq_natCast_iff']
  exact eq_or_eq_of_pow_add_pow_eq (by omega) h

/-! ### Multiplication by powers of `p` (Step 2, normalization) -/

/-- `w(p^k z) = w(z)` (write-up: `eq:rot`, `overview.tex`). -/
theorem digitSum_pow_mul (hp : 2 ≤ p) (hn : 0 < n) (k : ℕ) (z : ZMod (p ^ n - 1)) :
    digitSum p n ((p : ZMod (p ^ n - 1)) ^ k * z) = digitSum p n z := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, digitSum_p_mul hp hn, ih]

/-- `p^k` is prime to `N_n = p^n - 1` for `n ≥ 1` (write-up: Step 2 of the proof of
`prop:smallradical`, (A2) for `p^i d`). -/
theorem coprime_pow_pow_sub_one (hp : 2 ≤ p) (hn : 0 < n) (k : ℕ) :
    Nat.Coprime (p ^ k) (p ^ n - 1) := by
  apply Nat.Coprime.pow_left
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  have hc : Nat.Coprime (p ^ n) (p ^ n - 1) := by
    have := (Nat.coprime_self_sub_right h1).mpr (Nat.coprime_one_right _)
    exact this
  exact Nat.Coprime.coprime_dvd_left (dvd_pow_self p hn.ne') hc

/-- **Admissibility is invariant under `d ↦ p^i d`** (write-up: Step 2 of the proof of
`prop:smallradical`): (A1) because `p ≡ 1 (mod p-1)`, (A2) because `p` is a unit of
`ℤ/N_nℤ`, (A3) by `eq:rot`. -/
theorem IsAdmissible.pow_val_mul (hp : p.Prime) (hn : 0 < n) {d : ZMod (p ^ n - 1)}
    (hd : IsAdmissible p n d) (i : ZMod n) :
    IsAdmissible p n ((p : ZMod (p ^ n - 1)) ^ i.val * d) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hN := pow_sub_one_pos hp2 hn
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  set k := i.val
  have hval : ((p : ZMod (p ^ n - 1)) ^ k * d).val = (p ^ k * d.val) % (p ^ n - 1) := by
    rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_, ?_⟩
  · -- (A1)
    have h1 := hd.a1
    unfold SatisfiesA1 at h1 ⊢
    rw [hval]
    have hdvd : p - 1 ∣ p ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 n
    have hmod : (((p ^ k * d.val) % (p ^ n - 1) : ℕ) : ZMod (p - 1)) =
        ((p ^ k * d.val : ℕ) : ZMod (p - 1)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hdvd]
    have hp1 : ((p : ℕ) : ZMod (p - 1)) = 1 := by
      have : p = (p - 1) + 1 := by omega
      rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [hmod, Nat.cast_mul, Nat.cast_pow, h1, hp1, one_pow, one_mul]
  · -- (A2)
    have h2 := hd.a2
    unfold SatisfiesA2 at h2 ⊢
    rw [hval, ← Nat.gcd_rec, Nat.gcd_comm,
      Nat.Coprime.gcd_mul_left_cancel _ (coprime_pow_pow_sub_one hp2 hn k), h2]
  · -- (A3)
    intro z hz
    have h3 := hd.a3 z hz
    rw [mul_assoc, ← mul_neg, digitSum_pow_mul hp2 hn]
    exact h3

/-- `p^a + p^b` is a DO exponent for all `a, b ∈ ℕ` (`n ≥ 1`): reduce the exponents modulo
`n` (write-up: Step 2 of the proof of `prop:smallradical`). -/
theorem isDOExponent_pow_add_pow (hp : 2 ≤ p) (hn : 0 < n) (a b : ℕ) :
    IsDOExponent p n ((p : ZMod (p ^ n - 1)) ^ a + (p : ZMod (p ^ n - 1)) ^ b) := by
  have hp0 : 0 < p := by omega
  rw [← p_pow_mod_n hp0 a, ← p_pow_mod_n hp0 b]
  rcases le_total (a % n) (b % n) with h | h
  · exact ⟨a % n, b % n, h, Nat.mod_lt _ hn, rfl⟩
  · exact ⟨b % n, a % n, h, Nat.mod_lt _ hn, add_comm _ _⟩

/-- **DO exponents are invariant under `d ↦ p^i d`** (write-up: Step 2 of the proof of
`prop:smallradical`, "`d'` is a DO exponent iff `p^{-ĩ₀} d'` is one"), first direction. -/
theorem IsDOExponent.pow_val_mul (hp : 2 ≤ p) (hn : 0 < n) {d : ZMod (p ^ n - 1)}
    (hd : IsDOExponent p n d) (i : ZMod n) :
    IsDOExponent p n ((p : ZMod (p ^ n - 1)) ^ i.val * d) := by
  obtain ⟨a, b, -, -, rfl⟩ := hd
  rw [mul_add, ← pow_add, ← pow_add]
  exact isDOExponent_pow_add_pow hp hn _ _

/-- `p^{⟨-i⟩} p^{⟨i⟩} = 1` in `ℤ/N_nℤ` (write-up: Step 2 of the proof of
`prop:smallradical`). -/
theorem p_pow_val_neg_mul (hp : 2 ≤ p) (hn : 0 < n) (i : ZMod n) :
    (p : ZMod (p ^ n - 1)) ^ (-i).val * (p : ZMod (p ^ n - 1)) ^ i.val = 1 := by
  rw [← p_pow_val_add (by omega) hn, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- **DO exponents are invariant under `d ↦ p^i d`**, second direction (write-up: Step
2 of the proof of `prop:smallradical`). -/
theorem IsDOExponent.of_pow_val_mul (hp : 2 ≤ p) (hn : 0 < n) {d : ZMod (p ^ n - 1)}
    (i : ZMod n) (hd : IsDOExponent p n ((p : ZMod (p ^ n - 1)) ^ i.val * d)) :
    IsDOExponent p n d := by
  have := IsDOExponent.pow_val_mul hp hn hd (-i)
  rwa [← mul_assoc, p_pow_val_neg_mul hp hn, one_mul] at this

/-- **Minimal counterexamples are invariant under `d ↦ p^i d`** (write-up: Step 2 of
the proof of `prop:smallradical`, "`(n, d^♭)` is a minimal counterexample at `p`"). -/
theorem IsMinimalCounterexample.pow_val_mul (hp : p.Prime) {d : ZMod (p ^ n - 1)}
    (hd : IsMinimalCounterexample p n d) (i : ZMod n) :
    IsMinimalCounterexample p n ((p : ZMod (p ^ n - 1)) ^ i.val * d) := by
  obtain ⟨⟨hn, hadm, hnot⟩, hmin⟩ := hd
  exact ⟨⟨hn, IsAdmissible.pow_val_mul hp hn hadm i,
    fun h => hnot (IsDOExponent.of_pow_val_mul hp.two_le hn i h)⟩, hmin⟩

/-- **Sparse relations under `d ↦ p^i d`** (write-up: Step 2 of the proof of
`prop:smallradical`): if `(A, B)` is a `C`-sparse relation for `d`, then `(A, X^i B)` is a
`C`-sparse relation for `p^i d` (with the same numbers of terms and norms). -/
theorem IsSparseRelation.pow_val_mul (hp : 2 ≤ p) (hn : 0 < n) {C : ℕ}
    {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n} (h : IsSparseRelation p n C d A B)
    (i : ZMod n) :
    IsSparseRelation p n C ((p : ZMod (p ^ n - 1)) ^ i.val * d) A (xPow i * B) := by
  obtain ⟨hrel, hA, hA7, hB, hnorm⟩ := h
  refine ⟨?_, hA, hA7, ?_, ?_⟩
  · unfold IsRelation at hrel ⊢
    rw [evalAtP_mul (by omega) hn, evalAtP_xPow, mul_assoc, hrel]
  · rw [numTerms_eq_card_supp, supp_xPow_mul,
      Finset.card_image_of_injective _ (add_right_injective i), ← numTerms_eq_card_supp]
    exact hB
  · rw [l1Norm_xPow_mul]
    exact hnorm

/-- `p^m = 1` in `ℤ/N_hℤ` when `h ∣ m` (write-up: Step 2 of the proof of
`prop:smallradical`). -/
theorem p_pow_eq_one_of_dvd {h m : ℕ} (hp : 0 < p) (hdvd : h ∣ m) :
    (p : ZMod (p ^ h - 1)) ^ m = 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [pow_mul, p_pow_n_eq_one hp, one_pow]

/-- **Normalization of the image modulo `N_{n₀}`** (write-up: Step 2 of the proof of
`prop:smallradical`).  If `n₀ ∣ n` and the image of `d` in `ℤ/N_{n₀}ℤ` is a DO exponent
`p^{i₀} + p^{j₀}`, then there are `i ∈ ℤ/nℤ` (namely `i = -ĩ₀` for a lift `ĩ₀` of `i₀`) and
`t ∈ ℤ/n₀ℤ` (namely `t = j₀ - i₀`) such that the image of `p^i d` in `ℤ/N_{n₀}ℤ` is
`1 + p^t`. -/
theorem exists_pow_val_mul_reduceExponent_eq (hp : 2 ≤ p) (hn : 0 < n) {n₀ : ℕ}
    (_hn₀ : 0 < n₀) (hdvd : n₀ ∣ n) {d : ZMod (p ^ n - 1)}
    (hDO : IsDOExponent p n₀ (reduceExponent p n n₀ d)) :
    ∃ (i : ZMod n) (t : ZMod n₀),
      reduceExponent p n n₀ ((p : ZMod (p ^ n - 1)) ^ i.val * d) =
        1 + (p : ZMod (p ^ n₀ - 1)) ^ t.val := by
  obtain ⟨i₀, j₀, hij, hj, hred⟩ := hDO
  have hp0 : 0 < p := by omega
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨-(i₀ : ZMod n), ((j₀ - i₀ : ℕ) : ZMod n₀), ?_⟩
  -- `n ∣ ⟨-i₀⟩ + i₀`
  have hdiv : n ∣ (-(i₀ : ZMod n)).val + i₀ := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
  have hdiv₀ : n₀ ∣ (-(i₀ : ZMod n)).val + i₀ := hdvd.trans hdiv
  rw [reduceExponent_eq_castHom hp hn hdvd, map_mul, map_pow, map_natCast,
    ← reduceExponent_eq_castHom hp hn hdvd, hred, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : j₀ - i₀ < n₀), mul_add, ← pow_add,
    p_pow_eq_one_of_dvd hp0 hdiv₀, ← pow_add]
  congr 1
  rw [show (-(i₀ : ZMod n)).val + j₀ = ((-(i₀ : ZMod n)).val + i₀) + (j₀ - i₀) by omega,
    pow_add, p_pow_eq_one_of_dvd hp0 hdiv₀, one_mul]

/-! ### Centred residues -/

/-- `[a]_h ≡ a (mod h)` (write-up: notation `[a]_h`, `introduction.tex`). -/
theorem natCast_dvd_centredResidue_sub (h : ℕ) (a : ℤ) : (h : ℤ) ∣ centredResidue h a - a := by
  unfold centredResidue
  split_ifs
  · have : a % (h : ℤ) - h - a = -(h * (a / h)) - h := by
      have := Int.mul_ediv_add_emod a h
      linarith
    rw [this]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_right _ _)) dvd_rfl
  · have : a % (h : ℤ) - a = -(h * (a / h)) := by
      have := Int.mul_ediv_add_emod a h
      linarith
    rw [this]
    exact dvd_neg.mpr (dvd_mul_right _ _)

/-- `[a]_h` depends only on the class of `a` modulo `h`. -/
theorem centredResidue_congr {h : ℕ} {a b : ℤ} (hab : (h : ℤ) ∣ a - b) :
    centredResidue h a = centredResidue h b := by
  have : a % (h : ℤ) = b % h := Int.modEq_iff_dvd.mpr (by rwa [← dvd_neg, neg_sub])
  unfold centredResidue
  rw [this]

/-- **Minimality of `[a]_h`**: `|[a]_h| ≤ |b|` for every `b ≡ a (mod h)`, also for `h = 0`
(write-up: notation `[a]_h`, `introduction.tex`). -/
theorem abs_centredResidue_le {h : ℕ} {a b : ℤ} (hab : (h : ℤ) ∣ a - b) :
    |centredResidue h a| ≤ |b| := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : a = b := by simpa [sub_eq_zero] using hab
    subst this
    simp [centredResidue]
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  obtain ⟨c, hc⟩ := hab
  have hr0 := Int.emod_nonneg a hh'.ne'
  have hrh := Int.emod_lt_of_pos a hh'
  have hdecomp := Int.mul_ediv_add_emod a h
  -- `b = a % h + h * k` for an integer `k`
  set r := a % (h : ℤ)
  set k := a / (h : ℤ) - c
  have hb : b = r + h * k := by
    simp only [k]
    rw [mul_sub]
    linarith
  unfold centredResidue
  rw [hb]
  split_ifs with h2
  · rcases le_or_gt 0 k with hk | hk
    · have : 0 ≤ (h : ℤ) * k := mul_nonneg hh'.le hk
      rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have : (h : ℤ) * k ≤ -h := by nlinarith
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  · rcases le_or_gt 0 k with hk | hk
    · have : 0 ≤ (h : ℤ) * k := mul_nonneg hh'.le hk
      rw [abs_of_nonneg hr0, abs_of_nonneg (by linarith)]
      linarith
    · have : (h : ℤ) * k ≤ -h := by nlinarith
      rw [abs_of_nonneg hr0, abs_of_neg (by linarith)]
      linarith

/-- `|[-a]_h| = |[a]_h|` (write-up: Step 6 of the proof of `prop:smallradical`). -/
theorem abs_centredResidue_neg (h : ℕ) (a : ℤ) :
    |centredResidue h (-a)| = |centredResidue h a| := by
  apply le_antisymm
  · have := abs_centredResidue_le (h := h) (a := -a) (b := -centredResidue h a)
      (by convert natCast_dvd_centredResidue_sub h a using 1; ring)
    rwa [abs_neg] at this
  · have := abs_centredResidue_le (h := h) (a := a) (b := -centredResidue h (-a))
      (by convert natCast_dvd_centredResidue_sub h (-a) using 1; ring)
    rwa [abs_neg] at this

/-- **Triangle inequality** `|[a + b]_h| ≤ |[a]_h| + |[b]_h|` (write-up: Step 5 of the proof of
`prop:smallradical`). -/
theorem abs_centredResidue_add_le (h : ℕ) (a b : ℤ) :
    |centredResidue h (a + b)| ≤ |centredResidue h a| + |centredResidue h b| := by
  refine (abs_centredResidue_le (b := centredResidue h a + centredResidue h b) ?_).trans
    (abs_add_le _ _)
  have h1 := natCast_dvd_centredResidue_sub h a
  have h2 := natCast_dvd_centredResidue_sub h b
  rw [← dvd_neg] at h1 h2
  convert dvd_add h1 h2 using 1
  ring

/-- **`[e j]_h` only depends on the residue of `j` modulo `n₀`** (write-up: Step 4 of
the proof of `prop:smallradical`, "since `h` divides `n₀`, the integer `[e j]_h` depends, for
`j ∈ ℤ/nℤ`, only on the residue of `j` modulo `n₀`"). -/
theorem centredResidue_mul_val_residue {h n₀ : ℕ} (hh : h ∣ n₀) (_hn₀ : n₀ ∣ n) (e : ℤ)
    (j : ZMod n) :
    centredResidue h (e * ((Localization.residue n₀ j).val : ℤ)) =
      centredResidue h (e * (j.val : ℤ)) := by
  apply centredResidue_congr
  unfold Localization.residue
  rw [ZMod.val_natCast, Int.natCast_mod, Int.emod_def]
  have : e * ((j.val : ℤ) - n₀ * ((j.val : ℤ) / n₀)) - e * j.val =
      n₀ * (-(e * ((j.val : ℤ) / n₀))) := by ring
  rw [this]
  exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hh) _

/-- `|[e |x|]_h| = |[e x]_h|` (used for `ℤ/0ℤ = ℤ`, where `⟨x⟩ = |x|`). -/
theorem abs_centredResidue_mul_natAbs (h : ℕ) (e x : ℤ) :
    |centredResidue h (e * (x.natAbs : ℤ))| = |centredResidue h (e * x)| := by
  rw [Int.natCast_natAbs]
  rcases abs_choice x with hx | hx <;> rw [hx]
  rw [mul_neg, abs_centredResidue_neg]

/-- For `x ∈ ℤ/n₀ℤ` (`n₀ ≥ 1`) and an integer `z` with `z ≡ x`, `n₀ ∣ ⟨x⟩ - z` (write-up:
Steps 5 and 6 of the proof of `prop:smallradical`). -/
theorem natCast_dvd_val_sub {n₀ : ℕ} [NeZero n₀] (x : ZMod n₀) {z : ℤ}
    (hz : (z : ZMod n₀) = x) : (n₀ : ℤ) ∣ (x.val : ℤ) - z := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, hz, sub_self]

/-- **Triangle inequality for `[·]_h`** (write-up: Step 5 of the proof of
`prop:smallradical`, `|[e(y - t)]_h| ≤ |[e y]_h| + |[e t]_h|`), for `y, t ∈ ℤ/n₀ℤ`,
`h ∣ n₀`. -/
theorem abs_centredResidue_mul_val_sub_le {h n₀ : ℕ} (hh : h ∣ n₀) (e : ℤ) (y t : ZMod n₀) :
    |centredResidue h (e * ((y - t).val : ℤ))| ≤
      |centredResidue h (e * (y.val : ℤ))| + |centredResidue h (e * (t.val : ℤ))| := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · -- `ℤ/0ℤ = ℤ` and `⟨x⟩ = |x|`
    revert y t
    change ∀ y t : ℤ, |centredResidue h (e * ((y - t).natAbs : ℤ))| ≤
      |centredResidue h (e * (y.natAbs : ℤ))| + |centredResidue h (e * (t.natAbs : ℤ))|
    intro y t
    rw [abs_centredResidue_mul_natAbs, abs_centredResidue_mul_natAbs,
      abs_centredResidue_mul_natAbs, mul_sub, sub_eq_add_neg]
    refine (abs_centredResidue_add_le h _ _).trans ?_
    rw [abs_centredResidue_neg]
  · have : NeZero n₀ := ⟨hn₀.ne'⟩
    have hd : (h : ℤ) ∣ e * ((y - t).val : ℤ) - (e * (y.val : ℤ) + -(e * (t.val : ℤ))) := by
      have := natCast_dvd_val_sub (y - t) (z := (y.val : ℤ) - t.val) (by push_cast; simp)
      have h2 := Dvd.dvd.mul_left this e
      have h3 : e * (((y - t).val : ℤ) - ((y.val : ℤ) - t.val)) =
          e * ((y - t).val : ℤ) - (e * (y.val : ℤ) + -(e * (t.val : ℤ))) := by ring
      rw [h3] at h2
      exact (Int.natCast_dvd_natCast.mpr hh).trans h2
    rw [centredResidue_congr hd]
    refine (abs_centredResidue_add_le h _ _).trans ?_
    rw [abs_centredResidue_neg]

/-- **`|[e (-t)]_h| = |[e t]_h|`** for `t ∈ ℤ/n₀ℤ`, `h ∣ n₀` (write-up: Step 6 of the
proof of `prop:smallradical`, exponents of `F` with residue `-t`). -/
theorem abs_centredResidue_mul_val_neg {h n₀ : ℕ} (hh : h ∣ n₀) (e : ℤ) (t : ZMod n₀) :
    |centredResidue h (e * ((-t).val : ℤ))| = |centredResidue h (e * (t.val : ℤ))| := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · revert t
    change ∀ t : ℤ,
      |centredResidue h (e * ((-t).natAbs : ℤ))| = |centredResidue h (e * (t.natAbs : ℤ))|
    intro t
    rw [Int.natAbs_neg]
  · have : NeZero n₀ := ⟨hn₀.ne'⟩
    have hd : (h : ℤ) ∣ e * ((-t).val : ℤ) - -(e * (t.val : ℤ)) := by
      have := natCast_dvd_val_sub (-t) (z := -(t.val : ℤ)) (by push_cast; simp)
      have h2 := Dvd.dvd.mul_left this e
      have h3 : e * (((-t).val : ℤ) - -(t.val : ℤ)) = e * ((-t).val : ℤ) - -(e * (t.val : ℤ)) := by
        ring
      rw [h3] at h2
      exact (Int.natCast_dvd_natCast.mpr hh).trans h2
    rw [centredResidue_congr hd, abs_centredResidue_neg]

/-! ### A divisor in a prescribed range (Step 7) -/

/-- **A divisor of `n` in `(X/L, X]`** (write-up: Step 7 of the proof of
`prop:smallradical`). If `1 ≤ X < n` and every prime factor of `n` is at most `L`, then the largest
divisor `n'` of `n` with `n' ≤ X` satisfies `X < n' L`. -/
theorem exists_dvd_le_lt_mul {X L : ℕ} (hX1 : 1 ≤ X) (hX : X < n)
    (hL : ∀ ℓ ∈ n.primeFactors, ℓ ≤ L) :
    ∃ n', n' ∣ n ∧ 0 < n' ∧ n' ≤ X ∧ X < n' * L := by
  set n' := Nat.findGreatest (· ∣ n) X with hn'
  have h1 : 1 ≤ n' := Nat.le_findGreatest hX1 (one_dvd n)
  have hdvd : n' ∣ n := Nat.findGreatest_spec (P := (· ∣ n)) hX1 (one_dvd n)
  have hle : n' ≤ X := Nat.findGreatest_le X
  refine ⟨n', hdvd, h1, hle, ?_⟩
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : c ≠ 1 := by
    rintro rfl
    omega
  obtain ⟨ℓ, hℓ, hℓc⟩ := Nat.exists_prime_and_dvd hc1
  have hn0 : n ≠ 0 := by omega
  have hℓn : ℓ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hℓ, hℓc.trans (Dvd.intro_left _ hc.symm), hn0⟩
  have hlt : X < n' * ℓ := by
    by_contra hcon
    have hle' : n' * ℓ ≤ X := by omega
    have hd' : n' * ℓ ∣ n := by
      rw [hc]
      exact Nat.mul_dvd_mul_left _ hℓc
    have := Nat.le_findGreatest (P := (· ∣ n)) hle' hd'
    rw [← hn'] at this
    have h2 := hℓ.two_le
    have : n' * 2 ≤ n' * ℓ := Nat.mul_le_mul_left _ h2
    omega
  exact hlt.trans_le (Nat.mul_le_mul_left _ (hL ℓ hℓn))

end DembowskiOstrom.SmallRadical
