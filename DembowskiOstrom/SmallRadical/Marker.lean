module

public import Mathlib.Data.Set.Card
public import DembowskiOstrom.Configurations.Cyclic
public import DembowskiOstrom.Configurations.FracBasic
public import DembowskiOstrom.SmallRadical.Elementary
public import DembowskiOstrom.Localization.Residues

@[expose] public section

/-!
# The marker of period `n'`, quiet sites, and a no-wrap lemma

Write-up: `smallradical.tex`, Section "Configurations of period one" (`sec:periodone`):
`def:marker`, `lem:markers`, `lem:nowrap`.

* `marker p n n'` is `z† ∈ ℤ/N_nℤ`, the class of `N_n/N_{n'}`.
* `varpi p n' q = ϖ(q) = p^{⟨q⟩}/N_{n'}` for `q ∈ ℤ/n'ℤ`.
* The reduction `π' : ℤ/nℤ → ℤ/n'ℤ` is written `i ↦ (i.val : ZMod n')` (it is the reduction
  map when `n' ∣ n`).
* `IsQuiet m n' i' j' i`: the site `i ∈ ℤ/nℤ` is quiet, i.e. `⟨π'(i)⟩`, `⟨π'(i) + i'⟩` and
  `⟨π'(i) + j'⟩` are at most `n' - m - 3` (written `… + m + 3 ≤ n'` to stay in `ℕ`).
-/

namespace DembowskiOstrom

/-- **The marker** `z†` of period `n'` (write-up: `def:marker`): the class of the integer
`N_n/N_{n'}` in `ℤ/N_nℤ`. -/
def marker (p n n' : ℕ) : ZMod (p ^ n - 1) :=
  (((p ^ n - 1) / (p ^ n' - 1) : ℕ) : ZMod (p ^ n - 1))

/-- `ϖ(q) = p^{⟨q⟩}/N_{n'}` for `q ∈ ℤ/n'ℤ` (write-up: `def:marker`). -/
noncomputable def varpi (p n' : ℕ) (q : ZMod n') : ℝ :=
  (p : ℝ) ^ q.val / ((p ^ n' - 1 : ℕ) : ℝ)

/-- **Quiet sites** (write-up: `def:marker`): `i ∈ ℤ/nℤ` is quiet if `⟨π'(i)⟩`,
`⟨π'(i) + i'⟩` and `⟨π'(i) + j'⟩` are all at most `n' - m - 3`. -/
def IsQuiet (m n' : ℕ) (i' j' : ZMod n') {n : ℕ} (i : ZMod n) : Prop :=
  ((i.val : ZMod n')).val + m + 3 ≤ n' ∧ ((i.val : ZMod n') + i').val + m + 3 ≤ n' ∧
    ((i.val : ZMod n') + j').val + m + 3 ≤ n'

variable {p n : ℕ}

/-! ### `lem:markers` -/

/-- **Coordinates of `x(x̃ z†)`** (write-up: proof of `lem:markers`(a)): for a natural number
`x̃`, `{x(x̃ z†)_i} = ⟨p^{⟨i⟩} x̃ mod N_{n'}⟩ / N_{n'}`. -/
theorem frac_toConfig_natCast_mul_marker (hp : 2 ≤ p) [NeZero n] {n' : ℕ} (hn' : 0 < n')
    (hdvd : n' ∣ n) (x : ℕ) (i : ZMod n) :
    frac (toConfig p n ((x : ZMod (p ^ n - 1)) * marker p n n') i) =
      (((p ^ i.val * x) % (p ^ n' - 1) : ℕ) : ℝ) / ((p ^ n' - 1 : ℕ) : ℝ) := by
  have hN' : 0 < p ^ n' - 1 := pow_sub_one_pos hp hn'
  have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero (n := n) hp
  obtain ⟨M, hM⟩ : p ^ n' - 1 ∣ p ^ n - 1 := SmallRadical.pow_sub_one_dvd_of_dvd hdvd
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hM; omega
    · exact h
  have hmarker : marker p n n' = (M : ZMod (p ^ n - 1)) := by
    unfold marker
    rw [hM, Nat.mul_div_cancel_left _ hN']
  rw [frac_toConfig hp, hmarker]
  have : (p : ZMod (p ^ n - 1)) ^ i.val * ((x : ZMod (p ^ n - 1)) * (M : ZMod (p ^ n - 1))) =
      ((p ^ i.val * x * M : ℕ) : ZMod (p ^ n - 1)) := by push_cast; ring
  rw [this, ZMod.val_natCast, hM, Nat.mul_mod_mul_right]
  push_cast
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  rw [mul_div_mul_right _ _ hM']

/-- `p^k mod N_{n'} = p^{k mod n'}` for `p ≥ 3` (write-up: proof of `lem:markers`(a)). -/
theorem pow_mod_pow_sub_one (hp : 3 ≤ p) {n' : ℕ} (hn' : 0 < n') (k : ℕ) :
    p ^ k % (p ^ n' - 1) = p ^ (k % n') := by
  have h1 : ((p ^ k : ℕ) : ZMod (p ^ n' - 1)) = ((p ^ (k % n') : ℕ) : ZMod (p ^ n' - 1)) := by
    push_cast
    rw [CyclicPoly.p_pow_mod_n (by omega)]
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1, Nat.mod_eq_of_lt]
  set x := p ^ (k % n')
  have h3 : x * p ≤ p ^ n' := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (Nat.mod_lt _ hn')
  have h4 : 1 ≤ x := Nat.one_le_pow _ _ (by omega)
  have h5 : x * 3 ≤ x * p := Nat.mul_le_mul_left _ hp
  omega

/-- **Coordinates of `x(z†)`** (write-up: `lem:markers`(a), first formula):
`{x(z†)_i} = ϖ(π'(i))`.  Uses `lem:cyclic`(c) (`pullback_toConfig`). -/
theorem frac_toConfig_marker (hp : 5 ≤ p) [NeZero n] {n' : ℕ} (hn' : 0 < n') (hdvd : n' ∣ n)
    (i : ZMod n) :
    frac (toConfig p n (marker p n n') i) = varpi p n' (i.val : ZMod n') := by
  have := frac_toConfig_natCast_mul_marker (by omega : 2 ≤ p) hn' hdvd 1 i
  rw [Nat.cast_one, one_mul, mul_one, pow_mod_pow_sub_one (by omega : 3 ≤ p) hn'] at this
  rw [this, varpi, ZMod.val_natCast]
  push_cast
  rfl

/-- **Coordinates of `x(d z†)`** (write-up: `lem:markers`(a), second formula): if the
image of `d` in `ℤ/N_{n'}ℤ` is `p^{i'} + p^{j'}` (condition (P3)), then
`{x(d z†)_i} = ϖ(π'(i) + i') + ϖ(π'(i) + j')`.  Uses `lem:cyclic` and `ϖ(q) < 1/2`. -/
theorem frac_toConfig_mul_marker (hp : 5 ≤ p) [NeZero n] {n' : ℕ} (hn' : 0 < n')
    (hdvd : n' ∣ n) {d : ZMod (p ^ n - 1)} {i' j' : ZMod n'}
    (hd : reduceExponent p n n' d =
      (p : ZMod (p ^ n' - 1)) ^ i'.val + (p : ZMod (p ^ n' - 1)) ^ j'.val)
    (i : ZMod n) :
    frac (toConfig p n (d * marker p n n') i) =
      varpi p n' ((i.val : ZMod n') + i') + varpi p n' ((i.val : ZMod n') + j') := by
  have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero (n := n) (by omega : 2 ≤ p)
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  have : NeZero n' := ⟨hn'.ne'⟩
  have := frac_toConfig_natCast_mul_marker (by omega : 2 ≤ p) hn' hdvd d.val i
  rw [ZMod.natCast_zmod_val] at this
  rw [this]
  set c := ((i.val : ZMod n') + i').val
  set c' := ((i.val : ZMod n') + j').val
  have hc : c = (i.val + i'.val) % n' := by
    simp only [c]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
  have hc' : c' = (i.val + j'.val) % n' := by
    simp only [c']
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
  have hcong : ((p ^ i.val * d.val : ℕ) : ZMod (p ^ n' - 1)) =
      ((p ^ c + p ^ c' : ℕ) : ZMod (p ^ n' - 1)) := by
    have hd' : ((d.val : ℕ) : ZMod (p ^ n' - 1)) =
        (p : ZMod (p ^ n' - 1)) ^ i'.val + (p : ZMod (p ^ n' - 1)) ^ j'.val := hd
    push_cast
    rw [hd', hc, hc', CyclicPoly.p_pow_mod_n (by omega), CyclicPoly.p_pow_mod_n (by omega)]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at hcong
  have hlt : p ^ c + p ^ c' < p ^ n' - 1 :=
    SmallRadical.pow_add_pow_lt_pow_sub_one (by omega) (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hcong, Nat.mod_eq_of_lt hlt, varpi, varpi]
  push_cast
  rw [add_div]

/-- **Lower bound for `ϖ`** (write-up: `lem:markers`(b), first assertion):
`ϖ(q) > p^{-n'}`. -/
theorem inv_pow_lt_varpi (hp : 2 ≤ p) {n' : ℕ} (hn' : 0 < n') (q : ZMod n') :
    ((p : ℝ) ^ n')⁻¹ < varpi p n' q := by
  have h1 : 1 < p ^ n' := Nat.one_lt_pow hn'.ne' (by omega)
  have hN : ((p ^ n' - 1 : ℕ) : ℝ) = (p : ℝ) ^ n' - 1 := by
    push_cast [Nat.cast_sub h1.le]
    ring
  have hN0 : (0 : ℝ) < (p : ℝ) ^ n' - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ n' := by exact_mod_cast h1
    linarith
  rw [varpi, hN]
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ q.val := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hN0]
  nlinarith

/-- **Upper bound for `ϖ`** (write-up: `lem:markers`(b), second assertion):
`ϖ(q) ≤ 2 p^{-m-3}` if `⟨q⟩ ≤ n' - m - 3`. -/
theorem varpi_le (hp : 2 ≤ p) {n' m : ℕ} {q : ZMod n'} (hq : q.val + m + 3 ≤ n') :
    varpi p n' q ≤ 2 * ((p : ℝ) ^ (m + 3))⁻¹ := by
  have h1 : 2 ≤ p ^ n' := (Nat.le_self_pow (by omega) p).trans' hp |>.trans le_rfl
  have hN : ((p ^ n' - 1 : ℕ) : ℝ) = (p : ℝ) ^ n' - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ n')]
    ring
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ n' := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < (p : ℝ) ^ n' - 1 := by linarith
  rw [varpi, hN, ← div_eq_mul_inv, div_le_div_iff₀ hN0 (by positivity)]
  have h3 : (p : ℝ) ^ q.val * (p : ℝ) ^ (m + 3) ≤ (p : ℝ) ^ n' := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
  linarith

/-- At most `m + 2` elements `q ∈ ℤ/n'ℤ` have `⟨q + c⟩ > n' - m - 3` (write-up: proof of
`lem:markers`(c)). -/
theorem card_filter_not_val_add_le {n' m : ℕ} [NeZero n'] (c : ZMod n') :
    (Finset.univ.filter fun q : ZMod n' => ¬ (q + c).val + m + 3 ≤ n').card ≤ m + 2 := by
  calc (Finset.univ.filter fun q : ZMod n' => ¬ (q + c).val + m + 3 ≤ n').card
      ≤ (Finset.Ico (n' - (m + 2)) n').card := by
        apply Finset.card_le_card_of_injOn (fun q => (q + c).val)
        · intro q hq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt _⟩
        · intro q _ q' _ h
          simpa using ZMod.val_injective _ h
    _ ≤ m + 2 := by
        rw [Nat.card_Ico]
        omega

/-- **Few sites are not quiet** (write-up: `lem:markers`(c)): if `n' ∣ n` and `n' ≥ m +
2`, at most `3 (m+2) n/n'` elements of `ℤ/nℤ` are not quiet. -/
theorem ncard_not_isQuiet_mul_le [NeZero n] {m n' : ℕ} (hn' : 0 < n') (hdvd : n' ∣ n)
    (_hmn : m + 2 ≤ n') (i' j' : ZMod n') :
    {i : ZMod n | ¬ IsQuiet m n' i' j' i}.ncard * n' ≤ 3 * (m + 2) * n := by
  classical
  have : NeZero n' := ⟨hn'.ne'⟩
  obtain ⟨R, hR⟩ := hdvd
  have hRpos : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, mul_zero] at hR; exact absurd hR (NeZero.ne n)
    · exact h
  have hS : Localization.SubringSetup n n' R := ⟨hR, hn', hRpos⟩
  set B' : Finset (ZMod n') := Finset.univ.filter fun q : ZMod n' =>
    ¬ (q.val + m + 3 ≤ n' ∧ (q + i').val + m + 3 ≤ n' ∧ (q + j').val + m + 3 ≤ n') with hB'
  have hB'card : B'.card ≤ 3 * (m + 2) := by
    have hsub : B' ⊆ (Finset.univ.filter fun q : ZMod n' => ¬ (q + 0).val + m + 3 ≤ n') ∪
        (Finset.univ.filter fun q : ZMod n' => ¬ (q + i').val + m + 3 ≤ n') ∪
        (Finset.univ.filter fun q : ZMod n' => ¬ (q + j').val + m + 3 ≤ n') := by
      intro q hq
      simp only [hB', Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
      tauto
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := card_filter_not_val_add_le (m := m) (0 : ZMod n')
    have h2 := card_filter_not_val_add_le (m := m) i'
    have h3 := card_filter_not_val_add_le (m := m) j'
    have := Finset.card_union_le
      (Finset.univ.filter fun q : ZMod n' => ¬ (q + 0).val + m + 3 ≤ n')
      (Finset.univ.filter fun q : ZMod n' => ¬ (q + i').val + m + 3 ≤ n')
    omega
  have hset : {i : ZMod n | ¬ IsQuiet m n' i' j' i} =
      ↑(Finset.univ.filter fun i : ZMod n => Localization.residue n' i ∈ B') := by
    ext i
    simp [IsQuiet, hB', Localization.residue]
  rw [hset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun i : ZMod n => Localization.residue n' i ∈ B')
      (f := fun i => Localization.residue n' i) (t := B')
      (fun i hi => by simpa using hi)]
  have hfib : ∀ q ∈ B', ((Finset.univ.filter fun i : ZMod n => Localization.residue n' i ∈ B').filter
      fun i => Localization.residue n' i = q).card = R := by
    intro q hq
    rw [Finset.filter_filter, ← Localization.card_filter_residue_eq hS q]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hq, h⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hR]
  calc B'.card * R * n' = B'.card * (n' * R) := by ring
    _ ≤ 3 * (m + 2) * (n' * R) := Nat.mul_le_mul_right _ hB'card

/-! ### `lem:nowrap` -/

/-- **No wrapping** (write-up: `lem:nowrap`).  If `ξ, ξ' ∈ ℝ/ℤ` and `‖ξ' - ξ‖ ≤ ε ≤
{ξ}`, then `{ξ'} ≤ {ξ} + ε`. -/
theorem frac_le_frac_add_of_norm_sub_le {ξ ξ' : UnitAddCircle} {ε : ℝ} (h1 : ‖ξ' - ξ‖ ≤ ε)
    (h2 : ε ≤ frac ξ) : frac ξ' ≤ frac ξ + ε := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (ξ' - ξ)
  have ht' : ((t : ℝ) : UnitAddCircle) = ξ' - ξ := ht
  rw [← ht', UnitAddCircle.norm_eq] at h1
  set τ := t - round t
  have hτ : ((τ : ℝ) : UnitAddCircle) = ξ' - ξ := by
    rw [← ht']
    exact coe_eq_coe_of_sub_eq_intCast (k := -round t) (by simp [τ])
  have hξ' : ξ' = (((frac ξ + τ : ℝ)) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_frac, hτ]
    abel
  rw [hξ', frac_coe]
  have hf0 := frac_nonneg ξ
  have hf1 := frac_lt_one ξ
  have hτ1 := (abs_le.mp h1).1
  have hτ2 := (abs_le.mp h1).2
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  rcases lt_or_ge (frac ξ + τ) 1 with h | h
  · rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩]
    linarith
  · have : Int.fract (frac ξ + τ) = frac ξ + τ - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    rw [this]
    linarith

end DembowskiOstrom
