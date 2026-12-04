module

public import DembowskiOstrom.Criterion.Compare
public import DembowskiOstrom.Strip.Primitive
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Preparations for the proof of the criterion

Write-up: `criterion.tex`, Section "Proof of Theorem `thm:criterion`"
(`sec:criterionproof`).  The final deduction of `thm:criterion` (in
`DembowskiOstrom/Criterion/Criterion.lean`) is split into the following steps:

* `exists_bezout_of_coprime` and `criterionDatum`: the strip datum `(h, m, e, m α', γ)`
  with `α ≡ 0 (mod m)` (step "The strip datum");
* `isDOExponent_one_of_satisfiesA1`: the case `m = 1` of hypothesis (iii) (step "The DO
  triples");
* `exists_triples_of_criterion`: the set `𝒯 = {τ₀} ∪ {τ_ℓ}`, its radius, and condition (b) of
  `lem:tripling` (steps "The DO triples", "The radius", and condition (b));
* `stripDefect_le_of_criterion`: condition (c) of `lem:tripling` (`eq:Jbound`);
* `abs_le_rpow_of_criterion`: the bound `|c| ≤ p^{η n - 1}` (step "Conclusion");
* `isDOExponent_pow_val_add_pow_val`: `p^i + p^j` is a DO exponent.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- Bézout for the strip datum of `thm:criterion` (write-up: step "The strip datum" in the
proof of `thm:criterion`): if `gcd(e, h) = gcd(h, m) = 1`, there are `α', γ` with
`e m α' + h γ = 1`. -/
theorem exists_bezout_of_coprime {e h m : ℕ} (heh : Nat.Coprime e h) (hhm : Nat.Coprime h m) :
    ∃ α' γ : ℤ, (e : ℤ) * m * α' + (h : ℤ) * γ = 1 := by
  have h1 : Nat.Coprime (e * m) h := Nat.coprime_mul_iff_left.mpr ⟨heh, hhm.symm⟩
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h1
  exact ⟨u, v, by push_cast at huv; linear_combination huv⟩

/-- The strip datum `(h, m, e, m α', γ)` for `n = h m` used in the proof of `thm:criterion`
(write-up: step "The strip datum"); here `α = m α' ≡ 0 (mod m)`. -/
def criterionDatum {n h m e : ℕ} (α' γ : ℤ) (hh : 0 < h) (hm : 0 < m) (he : 0 < e)
    (hn : n = h * m) (hb : (e : ℤ) * m * α' + (h : ℤ) * γ = 1) : StripDatum n where
  h := h
  m := m
  e := e
  α := m * α'
  γ := γ
  h_pos := hh
  m_pos := hm
  e_pos := he
  n_eq := hn
  bezout := by rw [← hb]; ring

theorem criterionDatum_m_dvd_alpha {n h m e : ℕ} (α' γ : ℤ) (hh : 0 < h) (hm : 0 < m)
    (he : 0 < e) (hn : n = h * m) (hb : (e : ℤ) * m * α' + (h : ℤ) * γ = 1) :
    ((criterionDatum α' γ hh hm he hn hb).m : ℤ) ∣ (criterionDatum α' γ hh hm he hn hb).α :=
  dvd_mul_right _ _

/-- **The case `m = 1`** (write-up: step "The DO triples" in the proof of `thm:criterion`): by
(A1), the image of `d` in `ℤ/N_1ℤ` is `2 = p^0 + p^0`, a DO exponent. -/
theorem isDOExponent_one_of_satisfiesA1 {p n : ℕ} {d : ZMod (p ^ n - 1)}
    (hd : SatisfiesA1 p n d) : IsDOExponent p 1 (reduceExponent p n 1 d) := by
  refine ⟨0, 0, le_rfl, Nat.zero_lt_one, ?_⟩
  unfold SatisfiesA1 at hd
  rw [show (2 : ZMod (p - 1)) = ((2 : ℕ) : ZMod (p - 1)) by norm_num,
    ZMod.natCast_eq_natCast_iff'] at hd
  rw [reduceExponent, pow_zero, one_add_one_eq_two,
    show (2 : ZMod (p ^ 1 - 1)) = ((2 : ℕ) : ZMod (p ^ 1 - 1)) by norm_num,
    ZMod.natCast_eq_natCast_iff', pow_one]
  exact hd

/-- `p^i + p^j` is a DO exponent for `i, j ∈ ℤ/nℤ` (write-up: step "Conclusion" in the proof
of `thm:criterion`). -/
theorem isDOExponent_pow_val_add_pow_val {p n : ℕ} [NeZero n] (i j : ZMod n) :
    IsDOExponent p n ((p : ZMod (p ^ n - 1)) ^ i.val + (p : ZMod (p ^ n - 1)) ^ j.val) := by
  rcases le_total i.val j.val with h | h
  · exact ⟨i.val, j.val, h, ZMod.val_lt j, rfl⟩
  · exact ⟨j.val, i.val, h, ZMod.val_lt i, add_comm _ _⟩

/-- **The bound `|c| ≤ p^{η n - 1}`** (write-up: step "Conclusion" in the proof of
`thm:criterion`).  If `|c| ≤ (p^{2W/e} (1 + L)(1 + m))^{em}` with `1 + L, 1 + m ≤ p^{J-3}`,
`2W + eJ + 2 ≤ ε₀ h`, `2 ε₀ ≤ η` and `n = h m`, then `|c| ≤ p^{η n - 1}`. -/
theorem abs_le_rpow_of_criterion {p m e h n W J L : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hJ : 3 ≤ J) (hn : n = h * m) (hL : 1 + L ≤ p ^ (J - 3)) (hmJ : 1 + m ≤ p ^ (J - 3))
    {ε₀ η : ℝ} (hε : 2 * ε₀ ≤ η) (hcrit : ((2 * W + e * J + 2 : ℕ) : ℝ) ≤ ε₀ * h) {c : ℝ}
    (hc : |c| ≤ ((p : ℝ) ^ ((2 * W : ℝ) / e) * (1 + L) * (1 + m)) ^ (e * m)) :
    |c| ≤ (p : ℝ) ^ (η * n - 1) := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 3 := ⟨J - 3, by omega⟩
  rw [Nat.add_sub_cancel] at hL hmJ
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hP0 : (0 : ℝ) < p := by linarith
  have hL' : (1 + L : ℝ) ≤ (p : ℝ) ^ J' := by exact_mod_cast hL
  have hm' : (1 + m : ℝ) ≤ (p : ℝ) ^ J' := by exact_mod_cast hmJ
  have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  -- `|c| ≤ (p^{2W/e} p^{J'} p^{J'})^{em}`
  have h1 : ((p : ℝ) ^ ((2 * W : ℝ) / e) * (1 + L) * (1 + m)) ^ (e * m) ≤
      ((p : ℝ) ^ ((2 * W : ℝ) / e) * (p : ℝ) ^ J' * (p : ℝ) ^ J') ^ (e * m) := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) ^ ((2 * W : ℝ) / e) := Real.rpow_nonneg hP0.le _
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL' hpos) hm' (by positivity) (by positivity)
  have h2 : ((p : ℝ) ^ ((2 * W : ℝ) / e) * (p : ℝ) ^ J' * (p : ℝ) ^ J') ^ (e * m) =
      (p : ℝ) ^ (2 * (W : ℝ) * m + 2 * (e * m) * J') := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((2 * W : ℝ) / e) * (p : ℝ) ^ J' * (p : ℝ) ^ J'),
      ← Real.rpow_natCast (p : ℝ) J', ← Real.rpow_add hP0, ← Real.rpow_add hP0,
      ← Real.rpow_mul hP0.le]
    congr 1
    push_cast
    field_simp
    ring
  -- the exponent
  have h3 : 2 * (W : ℝ) * m + 2 * (e * m) * J' ≤ η * n - 1 := by
    have hcrit' : (2 * W + e * (J' + 3) + 2 : ℝ) ≤ ε₀ * h := by exact_mod_cast hcrit
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hem : (1 : ℝ) ≤ e * m := one_le_mul_of_one_le_of_one_le he1 hm0
    have hWm : (0 : ℝ) ≤ W * m := by positivity
    have hemJ : (0 : ℝ) ≤ e * m * J' := by positivity
    have hk1 : (2 * W + e * (J' + 3) + 2 : ℝ) * m ≤ ε₀ * h * m :=
      mul_le_mul_of_nonneg_right hcrit' (by linarith)
    have hk2 : 2 * ε₀ * (h * m) ≤ η * (h * m) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    have hn' : (n : ℝ) = h * m := by exact_mod_cast hn
    rw [hn']
    nlinarith
  calc |c| ≤ _ := hc
    _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP h3

/-- The representative of `x` modulo `k` that lies in `[1, k]` if `x ≠ 0`, and `0` if
`x = 0` (used for the exponents `ã_ℓ, b̃_ℓ` in the step "The DO triples" of the proof of
`thm:criterion`; the choice keeps `p^{ã_ℓ} = p^{a_ℓ}` in `ℤ/N_{n/ℓ}ℤ` even for `p = 0`). -/
def posResidue (k x : ℕ) : ℕ := if x = 0 then 0 else (x - 1) % k + 1

/-- `posResidue k x ≤ k` for `k > 0`. -/
theorem posResidue_le {k : ℕ} (hk : 0 < k) (x : ℕ) : posResidue k x ≤ k := by
  unfold posResidue
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.mod_lt _ hk

/-- `posResidue k x ≡ x (mod k)`. -/
theorem posResidue_modEq (k x : ℕ) : posResidue k x ≡ x [MOD k] := by
  unfold posResidue
  split_ifs with hx
  · rw [hx]
  · have := (Nat.mod_modEq (x - 1) k).add_right 1
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hx)] at this

/-- `posResidue k x = 0` if and only if `x = 0`. -/
theorem posResidue_eq_zero_iff (k x : ℕ) : posResidue k x = 0 ↔ x = 0 := by
  unfold posResidue
  split_ifs with hx <;> simp [hx]

/-- `p^{posResidue k x} = p^x` in `ℤ/N_kℤ` (write-up: step "The DO triples" in the proof of
`thm:criterion`: "choose `ã_ℓ` whose residue modulo `n/ℓ` is `a_ℓ`"). -/
theorem pow_posResidue (p : ℕ) {k : ℕ} (x : ℕ) :
    (p : ZMod (p ^ k - 1)) ^ posResidue k x = (p : ZMod (p ^ k - 1)) ^ x := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · by_cases hx : x = 0
    · rw [hx, (posResidue_eq_zero_iff k 0).2 rfl]
    · rw [Nat.cast_zero, zero_pow hx, zero_pow (fun h => hx ((posResidue_eq_zero_iff k x).1 h))]
  · have h1 : (p : ZMod (p ^ k - 1)) ^ k = 1 := by
      have hpk : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp)).symm
      rw [← Nat.cast_pow, congrArg (Nat.cast : ℕ → ZMod (p ^ k - 1)) hpk, Nat.cast_add,
        ZMod.natCast_self, zero_add, Nat.cast_one]
    exact pow_eq_pow_of_modEq (posResidue_modEq k x) h1

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- **Condition (c) of `lem:tripling`** in the proof of `thm:criterion` (write-up: step "The
hypotheses of `prop:stripcriterion`", from `eq:criterionagain` and `eq:Jbound`). -/
theorem stripDefect_le_of_criterion {p : ℕ} (hp : 2 ≤ p) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W J : ℕ} {ε₀ ε : ℝ} (hε₀ : 2 * ε₀ ≤ ε)
    (hp3 : 2 * ((p : ℝ) ^ 3)⁻¹ ≤ ε) (hJ : 3 ≤ J)
    (hX : l1Norm A + l1Norm B + 3 * 𝒯.card ≤ p ^ (J - 3))
    (hcrit : ((2 * W + S.e * J + 2 : ℕ) : ℝ) ≤ ε₀ * S.h) :
    S.stripDefect p A B 𝒯 W J ≤ ε := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 3 := ⟨J - 3, by omega⟩
  rw [Nat.add_sub_cancel] at hX
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.h_pos
  have hP0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : min 1 (((2 * W + S.e * (J' + 3 - 1) : ℕ) : ℝ) / (S.h : ℝ)) ≤ ε₀ := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hh]
    refine le_trans ?_ hcrit
    exact_mod_cast (by
      have : S.e * (J' + 3 - 1) ≤ S.e * (J' + 3) := Nat.mul_le_mul_left _ (by omega)
      omega)
  have h2 : ((l1Norm A + l1Norm B + 3 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ (J' + 3) ≤
      ((p : ℝ) ^ 3)⁻¹ := by
    rw [div_le_iff₀ (by positivity), pow_add, ← mul_assoc, mul_comm _ ((p : ℝ) ^ J'),
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    exact_mod_cast hX
  unfold stripDefect
  linarith

/-- **The DO triples and the radius in the proof of `thm:criterion`** (write-up: steps "The
DO triples", "The radius" and the verification of condition (b) of `lem:tripling`).  Let
`α ≡ 0 (mod m)`, let the image of `d` in `ℤ/N_mℤ` be a DO exponent, and for every prime
`ℓ ∣ m` let the image of `d` in `ℤ/N_{n/ℓ}ℤ` be `p^{a_ℓ} + p^{b_ℓ}`.  Let `W` bound `|[e x]_h|`
for `x ∈ supp A ∪ supp B` and `|[e a_ℓ]_h|`, `|[e b_ℓ]_h|`.  Then there are a set `𝒯` of DO
triples for `d` with `|𝒯| ≤ 1 + ω(m)` and radius `≤ W`, and a choice `τℓ` with
`S.HasPrimeTriples 𝒯 τℓ` (namely `τ₀ = (m, (1,0), X^{b̂} + X^{b̂'})` from
`lem:DOtriples`(b) and `τ_ℓ = (n/ℓ, (0, m/ℓ), X^{ã_ℓ} + X^{b̃_ℓ})` from `lem:DOtriples`(a)),
such that `𝐔` contains `(x, S^g x + S^{g'} x)` for all `x ∈ 𝐇_1`, with `g = (0, γ b)`,
`g' = (0, γ b')`. -/
theorem exists_triples_of_criterion (hα : (S.m : ℤ) ∣ S.α) {p : ℕ} {d : ZMod (p ^ n - 1)}
    (A B : CyclicPoly n) (hDO : IsDOExponent p S.m (reduceExponent p n S.m d))
    (a b : ℕ → ℕ)
    (hab : ∀ ℓ ∈ S.m.primeFactors, reduceExponent p n (n / ℓ) d =
      (p : ZMod (p ^ (n / ℓ) - 1)) ^ a ℓ + (p : ZMod (p ^ (n / ℓ) - 1)) ^ b ℓ)
    {W : ℕ} (hWAB : ∀ x ∈ supp A ∪ supp B, |centredResidue S.h (S.e * x.val)| ≤ W)
    (hWab : ∀ ℓ ∈ S.m.primeFactors,
      |centredResidue S.h (S.e * a ℓ)| ≤ W ∧ |centredResidue S.h (S.e * b ℓ)| ≤ W) :
    ∃ (𝒯 : Finset (DOTriple S.m n)) (τℓ : ℕ → DOTriple S.m n),
      (∀ τ ∈ 𝒯, S.IsDOTriple p d τ) ∧ S.HasPrimeTriples 𝒯 τℓ ∧
      𝒯.card ≤ 1 + numPrimeFactors S.m ∧ S.radius A B 𝒯 ≤ W ∧
      ∃ g g' : Strip S.m, ∀ x ∈ S.periodicConfigs p 1,
        (x, shift g x + shift g' x) ∈ S.groupU p A B 𝒯 := by
  classical
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hn0 := S.n_pos
  -- the triple `τ₀`
  obtain ⟨i, j, hij, hj, hdij⟩ := hDO
  have hv : ((i : ZMod S.m)).val = i := ZMod.val_natCast_of_lt (by omega)
  have hv' : ((j : ZMod S.m)).val = j := ZMod.val_natCast_of_lt hj
  set τ₀ : DOTriple S.m n :=
    ⟨S.m, ((1 : ℤ), (0 : ZMod S.m)), S.hatEmb (i : ZMod S.m), S.hatEmb (j : ZMod S.m)⟩ with hτ₀def
  have hτ₀ : S.IsDOTriple p d τ₀ :=
    S.isDOTriple_of_dvd_alpha hα (by rw [hv, hv']; exact hdij)
  -- the triples `τ_ℓ`
  set τℓ : ℕ → DOTriple S.m n := fun ℓ => ⟨n / ℓ, ((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m)),
    ((posResidue (n / ℓ) (a ℓ) : ℕ) : ZMod n), ((posResidue (n / ℓ) (b ℓ) : ℕ) : ZMod n)⟩
    with hτℓdef
  have hfacts : ∀ ℓ ∈ S.m.primeFactors, 0 < n / ℓ ∧ n / ℓ < n ∧ (S.h : ℤ) ∣ ((n / ℓ : ℕ) : ℤ) := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓm := Nat.dvd_of_mem_primeFactors hℓ
    have hnℓ : n / ℓ = S.h * (S.m / ℓ) := by rw [← Nat.mul_div_assoc _ hℓm, ← S.n_eq]
    have hmℓ : 0 < S.m / ℓ := Nat.div_pos (Nat.le_of_dvd S.m_pos hℓm) hℓp.pos
    refine ⟨?_, Nat.div_lt_self hn0 hℓp.one_lt, ?_⟩
    · rw [hnℓ]
      exact Nat.mul_pos S.h_pos hmℓ
    · rw [hnℓ]
      exact ⟨((S.m / ℓ : ℕ) : ℤ), by push_cast; ring⟩
  have hval : ∀ ℓ ∈ S.m.primeFactors, ∀ x : ℕ,
      (((posResidue (n / ℓ) x : ℕ) : ZMod n)).val = posResidue (n / ℓ) x := by
    intro ℓ hℓ x
    obtain ⟨h0, h1, -⟩ := hfacts ℓ hℓ
    exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (posResidue_le h0 x) h1)
  have hτℓ : ∀ ℓ ∈ S.m.primeFactors, S.IsDOTriple p d (τℓ ℓ) := by
    intro ℓ hℓ
    refine S.isDOTriple_of_dvd_m (Nat.prime_of_mem_primeFactors hℓ).pos
      (Nat.dvd_of_mem_primeFactors hℓ) ?_
    rw [hval ℓ hℓ, hval ℓ hℓ, pow_posResidue p, pow_posResidue p]
    exact hab ℓ hℓ
  -- the residues modulo `h` of the exponents of the `Q_ℓ`
  have hres : ∀ ℓ ∈ S.m.primeFactors, ∀ x : ℕ,
      centredResidue S.h ((S.e : ℤ) * ((posResidue (n / ℓ) x : ℕ) : ℤ)) =
        centredResidue S.h ((S.e : ℤ) * (x : ℤ)) := by
    intro ℓ hℓ x
    obtain ⟨-, -, hdvd⟩ := hfacts ℓ hℓ
    have h1 : ((n / ℓ : ℕ) : ℤ) ∣ (x : ℤ) - (posResidue (n / ℓ) x : ℕ) :=
      (Nat.modEq_iff_dvd.1 (posResidue_modEq (n / ℓ) x))
    have h2 : (S.h : ℤ) ∣ (S.e : ℤ) * (x : ℤ) - (S.e : ℤ) * ((posResidue (n / ℓ) x : ℕ) : ℤ) := by
      rw [← mul_sub]
      exact Dvd.dvd.mul_left (hdvd.trans h1) _
    have h3 : ((S.e : ℤ) * ((posResidue (n / ℓ) x : ℕ) : ℤ)) % (S.h : ℤ) =
        ((S.e : ℤ) * (x : ℤ)) % (S.h : ℤ) := (Int.modEq_iff_dvd.2 h2).eq
    unfold centredResidue
    rw [h3]
  refine ⟨insert τ₀ (S.m.primeFactors.image τℓ), τℓ, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rcases Finset.mem_insert.1 hτ with rfl | hτ
    · exact hτ₀
    · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hτ
      exact hτℓ ℓ hℓ
  · intro ℓ hℓ
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hℓ), rfl, rfl⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    rw [add_comm, numPrimeFactors]
    exact Nat.add_le_add_left Finset.card_image_le 1
  · refine Finset.sup_le fun x hx => ?_
    have key : |centredResidue S.h ((S.e : ℤ) * (x.val : ℤ))| ≤ W := by
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hWAB x hx
      · obtain ⟨τ, hτ, hxτ⟩ := Finset.mem_biUnion.1 hx
        rcases Finset.mem_insert.1 hτ with rfl | hτ
        · have h0 : ∀ v : ZMod S.m,
              centredResidue S.h ((S.e : ℤ) * ((S.hatEmb v).val : ℤ)) = 0 := by
            intro v
            have := congrArg Prod.fst (S.centredLift_hatEmb hα v)
            rwa [centredLift_fst] at this
          rcases Finset.mem_insert.1 hxτ with rfl | hxτ
          · rw [h0]
            simp
          · rw [Finset.mem_singleton.1 hxτ, h0]
            simp
        · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hτ
          rcases Finset.mem_insert.1 hxτ with rfl | hxτ
          · rw [hval ℓ hℓ, hres ℓ hℓ]
            exact (hWab ℓ hℓ).1
          · rw [Finset.mem_singleton.1 hxτ, hval ℓ hℓ, hres ℓ hℓ]
            exact (hWab ℓ hℓ).2
    rw [Int.abs_eq_natAbs] at key
    exact_mod_cast key
  · refine ⟨((0 : ℤ), (S.γ : ZMod S.m) * (i : ZMod S.m)),
      ((0 : ℤ), (S.γ : ZMod S.m) * (j : ZMod S.m)), fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := (S.mem_periodicConfigs_iff).1 hx
    have hw : shift τ₀.w x = x := by
      rw [hτ₀def]
      simpa using hx2
    have := S.triplePair_mem_groupU A B
      (Finset.mem_insert_self τ₀ (S.m.primeFactors.image τℓ)) hx1 hw
    rwa [S.act_liftPoly_Q, S.centredLift_hatEmb hα, S.centredLift_hatEmb hα] at this

end StripDatum

end DembowskiOstrom
