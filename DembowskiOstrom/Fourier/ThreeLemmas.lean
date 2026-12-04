module

public import DembowskiOstrom.Fourier.Basic
public import DembowskiOstrom.Configurations.FracBasic

@[expose] public section

/-!
# Three lemmas: the form of (A3), independence of powers of `p`, marked places

Write-up: `fourier.tex`, Section "Three lemmas" (`lem:A3rep`, `lem:independent`,
`def:marked`, `lem:ET`).

`digitSum_evalAtP_le_l1Norm` is the second inequality of `eq:subadditive`
(`digits.tex`, `digitSum_sum_le`) in the form needed here.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- `w(Ξ(p)) ≤ ‖Ξ‖₁` for `Ξ ∈ ℛ_n^+` (write-up: `eq:subadditive`, second inequality,
`digits.tex`; used in the proof of `lem:A3rep`). -/
theorem digitSum_evalAtP_le_l1Norm [NeZero n] (hp : 3 ≤ p) {Ξ : CyclicPoly n}
    (hΞ : Ξ.IsNonneg) : digitSum p n (evalAtP p n Ξ) ≤ l1Norm Ξ := by
  have h1 : evalAtP p n Ξ = ∑ i : ZMod n, (((Ξ.coeff i).toNat : ℕ) : ZMod (p ^ n - 1)) *
      (p : ZMod (p ^ n - 1)) ^ i.val := by
    rw [evalAtP, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := Int.toNat_of_nonneg (hΞ i)
    congr 1
    rw [← Int.cast_natCast (R := ZMod (p ^ n - 1)), h]
  have h2 : l1Norm Ξ = ∑ i : ZMod n, (Ξ.coeff i).toNat := by
    rw [l1Norm, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hΞ i
    omega
  rw [h1, h2]
  exact digitSum_sum_le hp _

/-- `A(p) = ∑_a A_a p^{⟨a⟩}` as a finite sum over `ℤ/nℤ`. -/
theorem evalAtP_eq_sum_fintype [NeZero n] (A : CyclicPoly n) :
    evalAtP p n A = ∑ a : ZMod n, (A.coeff a : ZMod (p ^ n - 1)) *
      (p : ZMod (p ^ n - 1)) ^ a.val := by
  rw [evalAtP, Finsupp.sum_fintype _ _ (fun _ => by simp)]

/-- `‖A‖₁ = ∑_a |A_a|` as a finite sum over `ℤ/nℤ`. -/
theorem l1Norm_eq_sum_fintype [NeZero n] (A : CyclicPoly n) :
    l1Norm A = ∑ a : ZMod n, (A.coeff a).natAbs := by
  rw [l1Norm, Finsupp.sum_fintype _ _ (fun _ => by simp)]

/-- `(∑_{j<n} p^j) (p - 1) = p^n - 1`. -/
theorem geom_sum_mul_sub_one (hp : 1 ≤ p) (n : ℕ) :
    (∑ j ∈ Finset.range n, p ^ j) * (p - 1) = p ^ n - 1 := by
  have h := geom_sum_mul (p : ℤ) n
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp
  zify [hp, h1]
  exact_mod_cast h

/-- If `Ξ ∈ ℛ_n^+` is nonzero and `Ξ(p) = 0`, then `‖Ξ‖₁ ≥ n(p - 1)` (write-up: proof of
`lem:A3rep`, case `z = 0`). -/
theorem le_l1Norm_of_evalAtP_eq_zero [NeZero n] (hp : 2 ≤ p) {Ξ : CyclicPoly n}
    (hΞ : Ξ.IsNonneg) (hΞ0 : Ξ ≠ 0) (hz : evalAtP p n Ξ = 0) : n * (p - 1) ≤ l1Norm Ξ := by
  have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero hp
  let c : ZMod n → ℕ := fun a => (Ξ.coeff a).toNat
  have hc : ∀ a, ((c a : ℕ) : ℤ) = Ξ.coeff a := fun a => Int.toNat_of_nonneg (hΞ a)
  have hl1 : l1Norm Ξ = ∑ a, c a := by
    rw [l1Norm_eq_sum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hΞ a
    show (Ξ.coeff a).natAbs = (Ξ.coeff a).toNat
    omega
  let S := ∑ j ∈ Finset.range n, p ^ j
  have hsumval : ∀ a : ZMod n, ∑ g : ZMod n, p ^ (a + g).val = S := by
    intro a
    rw [show (∑ g : ZMod n, p ^ (a + g).val) = ∑ g : ZMod n, p ^ g.val from
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun g => rfl)]
    exact sum_zmod_val_eq_sum_range (fun j => p ^ j)
  let m : ZMod n → ℕ := fun g => ∑ a, c a * p ^ (a + g).val
  have hm_cast : ∀ g, (m g : ZMod (p ^ n - 1)) =
      (p : ZMod (p ^ n - 1)) ^ g.val * evalAtP p n Ξ := by
    intro g
    rw [evalAtP_eq_sum_fintype, Finset.mul_sum]
    push_cast [m]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca : ((c a : ℕ) : ZMod (p ^ n - 1)) = (Ξ.coeff a : ZMod (p ^ n - 1)) := by
      rw [← hc a]; push_cast; rfl
    rw [hca]
    have hpow : (p : ZMod (p ^ n - 1)) ^ (a + g).val =
        (p : ZMod (p ^ n - 1)) ^ g.val * (p : ZMod (p ^ n - 1)) ^ a.val := by
      rw [← pow_add]
      refine (pow_eq_pow_val_zmod (by omega) ?_).symm
      push_cast [ZMod.natCast_val, ZMod.cast_id', id]
      ring
    rw [hpow]
    ring
  have hex : ∃ a, Ξ.coeff a ≠ 0 := by
    by_contra h
    push Not at h
    exact hΞ0 (AddMonoidAlgebra.ext (Finsupp.ext fun a => by simp [h a]))
  obtain ⟨a₀, ha₀⟩ := hex
  have hca₀ : 0 < c a₀ := by
    have := hΞ a₀
    have : 0 < Ξ.coeff a₀ := lt_of_le_of_ne this (Ne.symm ha₀)
    show 0 < (Ξ.coeff a₀).toNat
    omega
  have hm_ge : ∀ g, p ^ n - 1 ≤ m g := by
    intro g
    have hpos : 0 < m g := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ => Nat.zero_le _)
        (Finset.mem_univ a₀))
      exact Nat.mul_pos hca₀ (Nat.pow_pos (by omega))
    refine Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
    rw [hm_cast, hz, mul_zero]
  have hsum : ∑ g, m g = l1Norm Ξ * S := by
    simp only [m]
    rw [Finset.sum_comm, hl1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hsumval]
  have h1 : n * (p ^ n - 1) ≤ l1Norm Ξ * S := by
    calc n * (p ^ n - 1) = ∑ _g : ZMod n, (p ^ n - 1) := by simp [ZMod.card]
      _ ≤ ∑ g, m g := Finset.sum_le_sum fun g _ => hm_ge g
      _ = _ := hsum
  have hgeom : S * (p - 1) = p ^ n - 1 := geom_sum_mul_sub_one (by omega) n
  have hS : 0 < S := Finset.sum_pos (fun j _ => Nat.pow_pos (by omega))
    ⟨0, Finset.mem_range.mpr (NeZero.pos n)⟩
  rw [← hgeom] at h1
  have h2 : n * (p - 1) * S ≤ l1Norm Ξ * S := by
    calc n * (p - 1) * S = n * (S * (p - 1)) := by ring
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_right h2 hS

/-- **(A3) for values of nonnegative elements** (write-up: `lem:A3rep`).  If `d`
satisfies (A3) and `Ξ ∈ ℛ_n^+` is nonzero, then with `z = Ξ(p)`:
`‖Ξ‖₁ / (n(p-1)) + ht(-dz) ≥ 1/2`. -/
theorem one_half_le_l1Norm_div_add_height_neg [NeZero n] (hp : 3 ≤ p)
    {d : ZMod (p ^ n - 1)} (hd : SatisfiesA3 p n d) {Ξ : CyclicPoly n} (hΞ : Ξ.IsNonneg)
    (hΞ0 : Ξ ≠ 0) :
    1 / 2 ≤ (l1Norm Ξ : ℝ) / ((n : ℝ) * ((p : ℝ) - 1)) +
      height p n (-(d * evalAtP p n Ξ)) := by
  have hn : 0 < n := NeZero.pos n
  have hden : ((n * (p - 1) : ℕ) : ℝ) = (n : ℝ) * ((p : ℝ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have hpos : (0 : ℝ) < (n : ℝ) * ((p : ℝ) - 1) := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hht : 0 ≤ height p n (-(d * evalAtP p n Ξ)) := by
    unfold height
    positivity
  by_cases hz : evalAtP p n Ξ = 0
  · have key := le_l1Norm_of_evalAtP_eq_zero (by omega) hΞ hΞ0 hz
    have key' : (n : ℝ) * ((p : ℝ) - 1) ≤ l1Norm Ξ := by
      rw [← hden]
      exact_mod_cast key
    have : 1 ≤ (l1Norm Ξ : ℝ) / ((n : ℝ) * ((p : ℝ) - 1)) := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith
  · have h1 := digitSum_evalAtP_le_l1Norm hp hΞ
    have h2 := hd _ hz
    have h2' : (n : ℝ) * ((p : ℝ) - 1) ≤ 2 * ((digitSum p n (evalAtP p n Ξ) : ℝ) +
        (digitSum p n (-(d * evalAtP p n Ξ)) : ℝ)) := by
      rw [← hden]
      exact_mod_cast h2
    have h1' : (digitSum p n (evalAtP p n Ξ) : ℝ) ≤ l1Norm Ξ := by exact_mod_cast h1
    unfold height
    rw [hden, ← add_div, le_div_iff₀ hpos]
    linarith

/-- **Uniqueness of base-`p` expansions with small digits.**  If
`∑_{i<k} c_i p^i = 0` with `|c_i| < p` for all `i < k`, then all `c_i` vanish. -/
theorem forall_eq_zero_of_sum_mul_pow_eq_zero (hp : 0 < p) :
    ∀ (k : ℕ) (c : ℕ → ℤ), (∀ i < k, |c i| < p) →
      ∑ i ∈ Finset.range k, c i * (p : ℤ) ^ i = 0 → ∀ i < k, c i = 0 := by
  intro k
  induction k with
  | zero => intro c _ _ i hi; omega
  | succ k ih =>
    intro c hc hsum
    rw [Finset.sum_range_succ'] at hsum
    set S := ∑ i ∈ Finset.range k, c (i + 1) * (p : ℤ) ^ i with hSdef
    have hfactor : ∑ i ∈ Finset.range k, c (i + 1) * (p : ℤ) ^ (i + 1) = p * S := by
      rw [hSdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor, pow_zero, mul_one] at hsum
    have hc0 : c 0 = -(p * S) := by linarith
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    have hS : S = 0 := by
      have h0 := hc 0 (Nat.succ_pos k)
      rw [hc0, abs_neg, abs_mul, abs_of_pos hp'] at h0
      have : |S| < 1 := by
        by_contra h
        push Not at h
        nlinarith
      exact Int.abs_lt_one_iff.mp this
    intro i hi
    rcases i with _ | i
    · rw [hc0, hS]
      simp
    · exact ih (fun i => c (i + 1)) (fun i hi => hc (i + 1) (by omega)) hS i (by omega)

/-- **No short relations between powers of `p`** (write-up: `lem:independent`).  If
`‖W‖₁ ≤ 8` and `W(p) = 0` in `ℤ/Nℤ` then `W = 0` (for `p ≥ 11`). -/
theorem eq_zero_of_l1Norm_le_eight_of_evalAtP_eq_zero [NeZero n] (hp : 11 ≤ p)
    {W : CyclicPoly n} (hW : l1Norm W ≤ 8) (h0 : evalAtP p n W = 0) : W = 0 := by
  have hn := NeZero.pos n
  let c : ℕ → ℤ := fun i => W.coeff (i : ZMod n)
  have hev : evalAtP p n W =
      ((∑ i ∈ Finset.range n, c i * (p : ℤ) ^ i : ℤ) : ZMod (p ^ n - 1)) := by
    rw [evalAtP_eq_sum_fintype]
    push_cast
    rw [← sum_zmod_val_eq_sum_range
      (fun i => ((c i : ℤ) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [c]
  have hl1 : ∑ i ∈ Finset.range n, |c i| = (l1Norm W : ℤ) := by
    rw [l1Norm_eq_sum_fintype, ← sum_zmod_val_eq_sum_range (fun i => |c i|)]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [c]
  have hl1' : ∑ i ∈ Finset.range n, |c i| ≤ 8 := by rw [hl1]; exact_mod_cast hW
  have hcabs : ∀ i < n, |c i| ≤ 8 := fun i hi =>
    (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_range.mpr hi)).trans hl1'
  set m := ∑ i ∈ Finset.range n, c i * (p : ℤ) ^ i with hmdef
  have hdvd : ((p ^ n - 1 : ℕ) : ℤ) ∣ m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m (p ^ n - 1)).mp (hev ▸ h0)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow_le : ∀ i < n, (p : ℤ) ^ i ≤ (p : ℤ) ^ (n - 1) := fun i hi =>
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
  have hbound : |m| < ((p ^ n - 1 : ℕ) : ℤ) := by
    have h1 : |m| ≤ ∑ i ∈ Finset.range n, |c i| * (p : ℤ) ^ (n - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_pow, abs_of_pos hp0]
      exact mul_le_mul_of_nonneg_left (hpow_le i (Finset.mem_range.mp hi)) (abs_nonneg _)
    rw [← Finset.sum_mul] at h1
    have h2 : |m| ≤ 8 * (p : ℤ) ^ (n - 1) :=
      h1.trans (mul_le_mul_of_nonneg_right hl1' (by positivity))
    have h3 : ((p ^ n - 1 : ℕ) : ℤ) = (p : ℤ) ^ (n - 1) * p - 1 := by
      have : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub this]
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [h3]
    have hp11 : (11 : ℤ) ≤ p := by exact_mod_cast hp
    have hpos : (1 : ℤ) ≤ (p : ℤ) ^ (n - 1) := one_le_pow₀ (by omega)
    nlinarith
  have hm0 : m = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hbound
  have hall := forall_eq_zero_of_sum_mul_pow_eq_zero (show 0 < p by omega) n c
    (fun i hi => lt_of_le_of_lt (hcabs i hi) (by exact_mod_cast (show 8 < p by omega))) hm0
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  have := hall a.val (ZMod.val_lt a)
  simpa [c] using this

/-- `g` is marked with respect to `y` and `T`: `‖x(y)_g‖ > 1/(2T)`
(write-up: `def:marked`). -/
def IsMarked (p n : ℕ) (T : ℝ) (y : ZMod (p ^ n - 1)) (g : ZMod n) : Prop :=
  1 / (2 * T) < ‖toConfig p n y g‖

open Classical in
/-- The set of places that are marked with respect to `y` and `T` (write-up:
`def:marked`); its cardinality is the number `k` of `lem:ET`. -/
noncomputable def markedSet (p n : ℕ) [NeZero n] (T : ℝ) (y : ZMod (p ^ n - 1)) :
    Finset (ZMod n) :=
  Finset.univ.filter (IsMarked p n T y)

/-- A representative of `ξ ∈ ℝ/ℤ` of absolute value `‖ξ‖`. -/
theorem exists_coe_eq_and_abs_eq_norm (ξ : UnitAddCircle) :
    ∃ x : ℝ, (x : UnitAddCircle) = ξ ∧ |x| = ‖ξ‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  refine ⟨t - round t, ?_, ?_⟩
  · exact coe_eq_coe_of_sub_eq_intCast (k := -round t) (by push_cast; ring)
  · exact (UnitAddCircle.norm_eq (x := t)).symm

/-- `‖m ξ‖ = m ‖ξ‖` if `m ‖ξ‖ ≤ 1/2`. -/
theorem norm_nsmul_eq_mul_norm {m : ℕ} {ξ : UnitAddCircle} (h : (m : ℝ) * ‖ξ‖ ≤ 1 / 2) :
    ‖m • ξ‖ = m * ‖ξ‖ := by
  obtain ⟨x, rfl, hx⟩ := exists_coe_eq_and_abs_eq_norm ξ
  rw [← hx] at h ⊢
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have habs : |(m : ℝ) * x| = m * |x| := by rw [abs_mul, Nat.abs_cast]
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
    rw [habs, abs_one]; exact h), habs]

/-- `g` is marked iff `‖x(y)_g‖ > 1/(2T)` (write-up: `def:marked`). -/
theorem mem_markedSet_iff [NeZero n] {T : ℝ} {y : ZMod (p ^ n - 1)} {g : ZMod n} :
    g ∈ markedSet p n T y ↔ 1 / (2 * T) < ‖toConfig p n y g‖ := by
  simp [markedSet, IsMarked]

/-- An unmarked place: `t_{g+1} = p t_g` (write-up: `eq:unmarkedstep`). -/
theorem norm_toConfig_add_one_of_not_mem [NeZero n] (hp : 2 ≤ p) {T : ℝ}
    (hT : (p : ℝ) ≤ T) (y : ZMod (p ^ n - 1)) {g : ZMod n} (hg : g ∉ markedSet p n T y) :
    ‖toConfig p n y (g + 1)‖ = p * ‖toConfig p n y g‖ := by
  rw [mem_markedSet_iff, not_lt] at hg
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hT0 : 0 < T := lt_of_lt_of_le hp0 hT
  rw [← toConfig_mem_configurations hp y g]
  apply norm_nsmul_eq_mul_norm
  calc (p : ℝ) * ‖toConfig p n y g‖ ≤ p * (1 / (2 * T)) := by gcongr
    _ = p / T / 2 := by ring
    _ ≤ 1 / 2 := by
      have : (p : ℝ) / T ≤ 1 := (div_le_one hT0).mpr hT
      linarith

/-- Iterating `eq:unmarkedstep`. -/
theorem norm_toConfig_add_of_forall_not_mem [NeZero n] (hp : 2 ≤ p) {T : ℝ}
    (hT : (p : ℝ) ≤ T) (y : ZMod (p ^ n - 1)) (g : ZMod n) :
    ∀ i : ℕ, (∀ k < i, g + k ∉ markedSet p n T y) →
      ‖toConfig p n y (g + i)‖ = (p : ℝ) ^ i * ‖toConfig p n y g‖ := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih fun k hk => hi k (by omega)
    have h2 := norm_toConfig_add_one_of_not_mem hp hT y (hi i (by omega))
    rw [show g + ((i + 1 : ℕ) : ZMod n) = g + i + 1 by push_cast; ring, h2, h1]
    ring

/-- `E_{T'}(y) ≤ (i₀ + 2) k` whenever `p^{i₀} T ≥ T'` (write-up: proof of `lem:ET`). -/
theorem energy_le_mul_card_markedSet [NeZero n] (hp : 2 ≤ p) {T T' : ℝ}
    (hT : (p : ℝ) ≤ T) (hT' : 0 ≤ T') (i₀ : ℕ) (hi₀ : T' ≤ (p : ℝ) ^ i₀ * T)
    (y : ZMod (p ^ n - 1)) :
    energy p n T' y ≤ (i₀ + 2) * ((markedSet p n T y).card : ℝ) := by
  set M := markedSet p n T y
  set t : ZMod n → ℝ := fun g => ‖toConfig p n y g‖ with ht
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hT0 : 0 < T := lt_of_lt_of_le hp0 hT
  rcases M.eq_empty_or_nonempty with hM | hM
  · -- no marked place: all `t_g` vanish
    have hzero : ∀ g, t g = 0 := by
      intro g
      have h := norm_toConfig_add_of_forall_not_mem hp hT y g n (fun k _ => by simp [M, hM])
      rw [ZMod.natCast_self, add_zero] at h
      have hpn : (1 : ℝ) < (p : ℝ) ^ n := one_lt_pow₀ hp1 (NeZero.ne n)
      have : (1 - (p : ℝ) ^ n) * t g = 0 := by simp only [t]; linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact h'
    have : energy p n T' y = 0 := by
      refine Finset.sum_eq_zero fun g _ => ?_
      have := hzero g
      simp only [t] at this
      simp [this]
    rw [this, hM, Finset.card_empty]
    simp
  · -- the distance to the next marked place
    have hex : ∀ g : ZMod n, ∃ j : ℕ, g + j ∈ M := by
      intro g
      obtain ⟨m, hm⟩ := hM
      exact ⟨(m - g).val, by simpa [ZMod.natCast_zmod_val] using hm⟩
    classical
    let j : ZMod n → ℕ := fun g => Nat.find (hex g)
    have hj_mem : ∀ g, g + (j g : ZMod n) ∈ M := fun g => Nat.find_spec (hex g)
    have hj_min : ∀ g, ∀ k < j g, g + (k : ZMod n) ∉ M := fun g k hk => Nat.find_min (hex g) hk
    have hj_lt : ∀ g, j g < n := by
      intro g
      obtain ⟨m, hm⟩ := hM
      exact lt_of_le_of_lt (Nat.find_min' (hex g) (by simpa [ZMod.natCast_zmod_val] using hm :
        g + ((m - g).val : ZMod n) ∈ M)) (ZMod.val_lt _)
    -- the bound for one place
    let φ : ℕ → ℝ := fun i =>
      if i ≤ i₀ then 1 else T' ^ 2 / (4 * T ^ 2 * ((p : ℝ) ^ (i - 1)) ^ 2)
    have hφ_nonneg : ∀ i, 0 ≤ φ i := by
      intro i
      simp only [φ]
      split_ifs <;> positivity
    have hterm : ∀ g, min 1 (T' ^ 2 * t g ^ 2) ≤ φ (j g) := by
      intro g
      simp only [φ]
      split_ifs with hji
      · exact min_le_left _ _
      · refine (min_le_right _ _).trans ?_
        have hj1 : 1 ≤ j g := by omega
        have hchain := norm_toConfig_add_of_forall_not_mem hp hT y g (j g - 1)
          (fun k hk => hj_min g k (by omega))
        have hunm : g + ((j g - 1 : ℕ) : ZMod n) ∉ M := hj_min g (j g - 1) (by omega)
        rw [mem_markedSet_iff, not_lt, hchain] at hunm
        have hpow : (0 : ℝ) < (p : ℝ) ^ (j g - 1) := pow_pos hp0 _
        have htg : t g ≤ 1 / (2 * T) / (p : ℝ) ^ (j g - 1) := by
          rw [le_div_iff₀ hpow]
          simpa [t, mul_comm] using hunm
        have htg0 : 0 ≤ t g := norm_nonneg _
        calc T' ^ 2 * t g ^ 2 ≤ T' ^ 2 * (1 / (2 * T) / (p : ℝ) ^ (j g - 1)) ^ 2 := by
              gcongr
          _ = T' ^ 2 / (4 * T ^ 2 * ((p : ℝ) ^ (j g - 1)) ^ 2) := by
              field_simp
              ring
    -- summing the bounds for one marked place
    have hsumφ : ∑ i ∈ Finset.range n, φ i ≤ i₀ + 2 := by
      have hsub : ∑ i ∈ Finset.range n, φ i ≤ ∑ i ∈ Finset.range (i₀ + 1 + n), φ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => hφ_nonneg i)
      rw [Finset.sum_range_add] at hsub
      have h1 : ∑ i ∈ Finset.range (i₀ + 1), φ i = i₀ + 1 := by
        rw [Finset.sum_congr rfl fun i hi => show φ i = 1 by
          have hi' : i ≤ i₀ := by have := Finset.mem_range.mp hi; omega
          simp only [φ, hi', ↓reduceIte]]
        simp
      have h2 : ∀ x, φ (i₀ + 1 + x) ≤ (1 / 4) * (1 / 4) ^ x := by
        intro x
        have hc : ¬ (i₀ + 1 + x ≤ i₀) := by omega
        simp only [φ, hc, ↓reduceIte]
        rw [show i₀ + 1 + x - 1 = i₀ + x by omega]
        have hT'0 : T' ^ 2 ≤ ((p : ℝ) ^ i₀ * T) ^ 2 := pow_le_pow_left₀ hT' hi₀ 2
        have hpx : (4 : ℝ) ^ x ≤ ((p : ℝ) ^ x) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by
            have : (2 : ℝ) ≤ p := by exact_mod_cast hp
            nlinarith) x
        rw [div_le_iff₀ (by positivity)]
        calc T' ^ 2 ≤ ((p : ℝ) ^ i₀ * T) ^ 2 := hT'0
          _ = ((p : ℝ) ^ i₀) ^ 2 * T ^ 2 * 1 := by ring
          _ ≤ ((p : ℝ) ^ i₀) ^ 2 * T ^ 2 * ((1 / 4) ^ x * ((p : ℝ) ^ x) ^ 2) := by
              gcongr
              rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity),
                one_mul]
              exact hpx
          _ = 1 / 4 * (1 / 4) ^ x * (4 * T ^ 2 * ((p : ℝ) ^ (i₀ + x)) ^ 2) := by ring
      have h3 : ∑ x ∈ Finset.range n, φ (i₀ + 1 + x) ≤ 1 := by
        refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
        have h4 : ((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
        linarith
      linarith
    -- grouping the places by the next marked place
    have hmaps : ∀ g ∈ (Finset.univ : Finset (ZMod n)), g + (j g : ZMod n) ∈ M :=
      fun g _ => hj_mem g
    calc energy p n T' y = ∑ g, min 1 (T' ^ 2 * t g ^ 2) := rfl
      _ ≤ ∑ g, φ (j g) := Finset.sum_le_sum fun g _ => hterm g
      _ = ∑ m ∈ M, ∑ g ∈ Finset.univ.filter (fun g => g + (j g : ZMod n) = m), φ (j g) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ _m ∈ M, ∑ i ∈ Finset.range n, φ i := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.sum_image (f := φ) (g := j) (s := Finset.univ.filter
            (fun g => g + (j g : ZMod n) = m)) ?_]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hφ_nonneg i)
            intro i hi
            obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_range.mpr (hj_lt g)
          · intro g hg g' hg' hgg'
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
            have : g = m - (j g : ZMod n) := by rw [← hg]; ring
            rw [this, hgg', ← hg']
            ring
      _ ≤ ∑ _m ∈ M, ((i₀ : ℝ) + 2) := Finset.sum_le_sum fun _ _ => hsumφ
      _ = (i₀ + 2) * (M.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- `k/4 ≤ E_T(y)` where `k` is the number of marked places
(write-up: `lem:ET`(a), first inequality). -/
theorem card_markedSet_div_four_le_energy [NeZero n] (hp : 2 ≤ p) {T : ℝ}
    (hT : (p : ℝ) ≤ T) (y : ZMod (p ^ n - 1)) :
    ((markedSet p n T y).card : ℝ) / 4 ≤ energy p n T y := by
  have hT0 : 0 < T := lt_of_lt_of_le (by exact_mod_cast (show 0 < p by omega)) hT
  calc ((markedSet p n T y).card : ℝ) / 4 = ∑ _g ∈ markedSet p n T y, (1 / 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ g ∈ markedSet p n T y, min 1 (T ^ 2 * ‖toConfig p n y g‖ ^ 2) := by
        refine Finset.sum_le_sum fun g hg => le_min (by norm_num) ?_
        rw [mem_markedSet_iff] at hg
        have h1 : 1 / 2 < T * ‖toConfig p n y g‖ := by
          rw [div_lt_iff₀ (by positivity)] at hg
          linarith
        nlinarith
    _ ≤ energy p n T y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun g _ _ => le_min zero_le_one (by positivity))

/-- `E_T(y) ≤ 2k` where `k` is the number of marked places
(write-up: `lem:ET`(a), second inequality). -/
theorem energy_le_two_mul_card_markedSet [NeZero n] (hp : 2 ≤ p) {T : ℝ}
    (hT : (p : ℝ) ≤ T) (y : ZMod (p ^ n - 1)) :
    energy p n T y ≤ 2 * ((markedSet p n T y).card : ℝ) := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have := energy_le_mul_card_markedSet hp hT hT0 0 (by simp) y
  simpa using this

/-- **Change of scale** (write-up: `lem:ET`(b)).  For `p ≤ T ≤ T'`:
`E_{T'}(y) ≤ 4 (log_p(T'/T) + 3) E_T(y)`. -/
theorem energy_le_of_le [NeZero n] (hp : 2 ≤ p) {T T' : ℝ} (hT : (p : ℝ) ≤ T)
    (hTT' : T ≤ T') (y : ZMod (p ^ n - 1)) :
    energy p n T' y ≤ 4 * (Real.logb p (T' / T) + 3) * energy p n T y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hT0 : 0 < T := lt_of_lt_of_le (by linarith) hT
  have hratio : 1 ≤ T' / T := by rw [le_div_iff₀ hT0]; linarith
  have hlog0 : 0 ≤ Real.logb p (T' / T) := Real.logb_nonneg hp1 hratio
  set i₀ := ⌈Real.logb p (T' / T)⌉₊
  have hi₀ : T' ≤ (p : ℝ) ^ i₀ * T := by
    have h1 : Real.logb p (T' / T) ≤ i₀ := Nat.le_ceil _
    have h2 : T' / T ≤ (p : ℝ) ^ (i₀ : ℝ) :=
      (Real.logb_le_iff_le_rpow hp1 (by linarith)).mp h1
    rw [Real.rpow_natCast] at h2
    rwa [div_le_iff₀ hT0] at h2
  have hi₀' : (i₀ : ℝ) < Real.logb p (T' / T) + 1 := Nat.ceil_lt_add_one hlog0
  have h1 := energy_le_mul_card_markedSet hp hT (by linarith) i₀ hi₀ y
  have h2 := card_markedSet_div_four_le_energy hp hT y
  have hk0 : (0 : ℝ) ≤ (markedSet p n T y).card := Nat.cast_nonneg _
  have hE0 := energy_nonneg p n T y
  calc energy p n T' y ≤ (i₀ + 2) * ((markedSet p n T y).card : ℝ) := h1
    _ ≤ (Real.logb p (T' / T) + 3) * (4 * energy p n T y) := by
        apply mul_le_mul (by linarith) (by linarith) hk0 (by linarith)
    _ = 4 * (Real.logb p (T' / T) + 3) * energy p n T y := by ring

end DembowskiOstrom
