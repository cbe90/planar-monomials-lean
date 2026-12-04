module

public import DembowskiOstrom.Fourier.OutputHeight

@[expose] public section

/-!
# Proof of the Fourier inequality

Write-up: `fourier.tex`, Section "Proof of the Fourier inequality" (`thm:fourier`), split
into the steps below: the element `Ξ'` with `Ξ'(p) = Z'` (and `eq:pointwiseA3`), the
bound `eq:inputheight` for its expected coefficient sum, and the conclusion.

`inputCost X I η = (‖X‖₁ + 1 + s|I| + D(p-1) |{l ∈ I : η_l ≠ 0}|) / (n(p-1))` is the upper
bound for `‖Ξ'‖₁/(n(p-1))` obtained in the proof.
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-! ### Nonnegative elements and digit polynomials -/

theorem CyclicPoly.IsNonneg.add {A B : CyclicPoly n} (hA : A.IsNonneg) (hB : B.IsNonneg) :
    (A + B).IsNonneg := by
  intro a
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_nonneg (hA a) (hB a)

theorem CyclicPoly.isNonneg_finset_sum {ι : Type*} (s : Finset ι) (f : ι → CyclicPoly n)
    (h : ∀ i ∈ s, (f i).IsNonneg) : (∑ i ∈ s, f i).IsNonneg := by
  intro a
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi a

theorem CyclicPoly.isNonneg_monomial (a : ZMod n) {c : ℤ} (hc : 0 ≤ c) :
    (monomial a c).IsNonneg := by
  intro b
  simp only [monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> omega

/-- `∑_{i<K} δ_i X^{c+i}` with the base-`p` digits `δ_i = ⌊v/p^i⌋ mod p` of `v` (write-up:
proof of `thm:fourier`, construction of `Ξ'`). -/
noncomputable def digitPoly (p : ℕ) (c : ZMod n) (v K : ℕ) : CyclicPoly n :=
  ∑ i ∈ Finset.range K, monomial (c + (i : ZMod n)) ((v / p ^ i % p : ℕ) : ℤ)

theorem digitPoly_isNonneg (c : ZMod n) (v K : ℕ) : (digitPoly p c v K).IsNonneg :=
  isNonneg_finset_sum _ _ fun _ _ => isNonneg_monomial _ (by positivity)

theorem l1Norm_digitPoly_le (hp : 1 ≤ p) (c : ZMod n) (v K : ℕ) :
    l1Norm (digitPoly p c v K) ≤ K * (p - 1) := by
  refine (l1Norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range K, l1Norm (monomial (c + (i : ZMod n)) ((v / p ^ i % p : ℕ) : ℤ))
      = ∑ i ∈ Finset.range K, v / p ^ i % p :=
        Finset.sum_congr rfl fun i _ => by rw [l1Norm_monomial, Int.natAbs_natCast]
    _ ≤ ∑ _i ∈ Finset.range K, (p - 1) := Finset.sum_le_sum fun i _ => by
        have := Nat.mod_lt (v / p ^ i) (by omega : p > 0)
        omega
    _ = K * (p - 1) := by simp

/-- `p^{c + i} = p^c p^i` in `ℤ/Nℤ`. -/
theorem pow_val_add_natCast [NeZero n] (hp : 1 ≤ p) (c : ZMod n) (i : ℕ) :
    (p : ZMod (p ^ n - 1)) ^ (c + (i : ZMod n)).val =
      (p : ZMod (p ^ n - 1)) ^ c.val * (p : ZMod (p ^ n - 1)) ^ i := by
  rw [← pow_add]
  refine (pow_eq_pow_val_zmod hp ?_).symm
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  ring

/-- `p^{a + b} = p^a p^b` in `ℤ/Nℤ` for `a, b ∈ ℤ/nℤ`. -/
theorem pow_val_add [NeZero n] (hp : 1 ≤ p) (a b : ZMod n) :
    (p : ZMod (p ^ n - 1)) ^ (a + b).val =
      (p : ZMod (p ^ n - 1)) ^ a.val * (p : ZMod (p ^ n - 1)) ^ b.val := by
  have := pow_val_add_natCast (n := n) hp a b.val
  rwa [ZMod.natCast_zmod_val] at this

theorem evalAtP_digitPoly [NeZero n] (hp : 1 ≤ p) (c : ZMod n) {v K : ℕ} (hv : v < p ^ K) :
    evalAtP p n (digitPoly p c v K) = (p : ZMod (p ^ n - 1)) ^ c.val * (v : ZMod (p ^ n - 1)) := by
  rw [digitPoly, evalAtP_sum]
  simp_rw [evalAtP_monomial, Int.cast_natCast, pow_val_add_natCast hp]
  have := sum_range_div_pow_mod_mul_pow (p := p) v K
  rw [Nat.mod_eq_of_lt hv] at this
  conv_rhs => rw [← this]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- The bound `(‖X‖₁ + 1 + s|I| + D(p-1)|{l ∈ I : η_l ≠ 0}|)/(n(p-1))` for
`‖Ξ'‖₁/(n(p-1))`. -/
noncomputable def inputCost (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) : ℝ :=
  ((l1Norm X : ℝ) + 1 + W.s * I.card + W.D * ((p : ℝ) - 1) * (I.filter (η · ≠ 0)).card) /
    ((n : ℝ) * ((p : ℝ) - 1))

/-- The element of `ℛ_n^+` with value `p^{j_b+l}(p^{k_b} + e c_b)` for `e ∈ {-1, 0, 1}`
(write-up: proof of `thm:fourier`, construction of `Ξ'`). -/
noncomputable def blockRep (l : ZMod n) (e : ℤ) (b : Fin W.blockDec.len) : CyclicPoly n :=
  if e = 0 then monomial (W.blockDec.place b + l + (W.blockDec.size b : ZMod n)) 1
  else if 0 < e * W.blockDec.coeff b then
    monomial (W.blockDec.place b + l + (W.blockDec.size b : ZMod n)) 1 +
      digitPoly p (W.blockDec.place b + l) (W.blockDec.coeff b).natAbs (W.blockDec.size b)
  else digitPoly p (W.blockDec.place b + l) (p ^ W.blockDec.size b - (W.blockDec.coeff b).natAbs)
    (W.blockDec.size b)

theorem blockRep_isNonneg (l : ZMod n) (e : ℤ) (b : Fin W.blockDec.len) :
    (W.blockRep l e b).IsNonneg := by
  unfold blockRep
  split_ifs
  · exact isNonneg_monomial _ zero_le_one
  · exact (isNonneg_monomial _ zero_le_one).add (digitPoly_isNonneg _ _ _)
  · exact digitPoly_isNonneg _ _ _

theorem l1Norm_blockRep_le (l : ZMod n) (e : ℤ) (b : Fin W.blockDec.len) :
    l1Norm (W.blockRep l e b) ≤ 1 + (if e = 0 then 0 else W.blockDec.size b * (p - 1)) := by
  have hp : 1 ≤ p := by have := W.eleven_le; omega
  unfold blockRep
  split_ifs with h0 h1
  · rw [l1Norm_monomial]; simp
  · refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_monomial]
    have := l1Norm_digitPoly_le (n := n) hp (W.blockDec.place b + l)
      (W.blockDec.coeff b).natAbs (W.blockDec.size b)
    simp only [Int.natAbs_one]
    omega
  · have := l1Norm_digitPoly_le (n := n) hp (W.blockDec.place b + l)
      (p ^ W.blockDec.size b - (W.blockDec.coeff b).natAbs) (W.blockDec.size b)
    omega

theorem evalAtP_blockRep (l : ZMod n) {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1)
    (b : Fin W.blockDec.len) :
    evalAtP p n (W.blockRep l e b) =
      (p : ZMod (p ^ n - 1)) ^ ((W.blockDec.place b + l).val + W.blockDec.size b) +
        (e : ZMod (p ^ n - 1)) * (W.blockDec.coeff b : ZMod (p ^ n - 1)) *
          (p : ZMod (p ^ n - 1)) ^ (W.blockDec.place b + l).val := by
  have hp : 1 ≤ p := by have := W.eleven_le; omega
  set j := W.blockDec.place b + l
  set k := W.blockDec.size b
  set c := W.blockDec.coeff b with hc
  have hc0 : c ≠ 0 := W.blockDec.coeff_ne_zero b
  have hck : |c| < (p : ℤ) ^ k := W.blockDec.abs_coeff_lt b
  have hck' : c.natAbs < p ^ k := by
    have : ((c.natAbs : ℕ) : ℤ) < ((p ^ k : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hck
    exact_mod_cast this
  have hmono : evalAtP p n (monomial (j + (k : ZMod n)) 1) = (p : ZMod (p ^ n - 1)) ^ (j.val + k) := by
    rw [evalAtP_monomial, pow_val_add_natCast hp, pow_add]
    simp
  unfold blockRep
  split_ifs with h0 h1
  · rw [hmono, h0]; simp
  · rw [evalAtP_add, hmono, evalAtP_digitPoly hp _ hck']
    have hec : e * c = (c.natAbs : ℤ) := by
      rcases he with rfl | rfl | rfl
      · rw [Int.natCast_natAbs, abs_of_neg (by linarith)]; ring
      · exact absurd rfl h0
      · rw [Int.natCast_natAbs, abs_of_pos (by linarith)]; ring
    have : (c.natAbs : ZMod (p ^ n - 1)) = (e : ZMod (p ^ n - 1)) * (c : ZMod (p ^ n - 1)) := by
      rw [← Int.cast_natCast, ← hec, Int.cast_mul]
    rw [this, pow_add]
    ring
  · rw [evalAtP_digitPoly hp _ (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega))]
    have hec : e * c = -(c.natAbs : ℤ) := by
      rcases he with rfl | rfl | rfl
      · rw [Int.natCast_natAbs, abs_of_pos (by
          rcases lt_or_gt_of_ne hc0 with h | h
          · exfalso; apply h1; linarith
          · exact h)]; ring
      · exact absurd rfl h0
      · rw [Int.natCast_natAbs, abs_of_neg (by
          rcases lt_or_gt_of_ne hc0 with h | h
          · exact h
          · exfalso; apply h1; linarith)]; ring
    have : (c.natAbs : ZMod (p ^ n - 1)) = -((e : ZMod (p ^ n - 1)) * (c : ZMod (p ^ n - 1))) := by
      rw [← Int.cast_natCast, show ((c.natAbs : ℕ) : ℤ) = -(e * c) by rw [hec]; ring]
      push_cast
      ring
    rw [Nat.cast_sub hck'.le, this, pow_add]
    push_cast
    ring

/-- The element `Ξ' = Ξ + 1 + ∑_{l ∈ I} ∑_b (digits of p^{k_b} + η_l c_b) X^{j_b + l + ·}`. -/
noncomputable def xiPrime (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) :
    CyclicPoly n :=
  X + 1 + ∑ l ∈ I, ∑ b, W.blockRep l (η l) b

/-- **Step 1: a nonnegative representative of `Z'`** (write-up: proof of `thm:fourier`,
construction of `Ξ'` and "The sum of the coefficients of `Ξ'`").  For every outcome there
is a nonzero `Ξ' ∈ ℛ_n^+` with `Ξ'(p) = Z'` and
`‖Ξ'‖₁ ≤ ‖X‖₁ + 1 + s|I| + D(p-1)|{l ∈ I : η_l ≠ 0}|`. -/
theorem exists_nonneg_rep_Z' (X : CyclicPoly n) (hX : X ∈ W.Xi.supp) (I : Finset (ZMod n))
    (η : ZMod n → ℤ) (hη : η ∈ etaSet I) :
    ∃ Ξ' : CyclicPoly n, Ξ'.IsNonneg ∧ Ξ' ≠ 0 ∧ evalAtP p n Ξ' = W.Z' X I η ∧
      (l1Norm Ξ' : ℝ) ≤ (l1Norm X : ℝ) + 1 + W.s * I.card +
        W.D * ((p : ℝ) - 1) * (I.filter (η · ≠ 0)).card := by
  have hp : 1 ≤ p := by have := W.eleven_le; omega
  have hXn := W.nonneg X hX
  have hηI : ∀ l ∈ I, η l = -1 ∨ η l = 0 ∨ η l = 1 := by
    intro l hl
    have := Fintype.mem_piFinset.mp hη l
    simp only [hl, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hone : (1 : CyclicPoly n).IsNonneg := by
    rw [AddMonoidAlgebra.one_def]; exact isNonneg_monomial 0 zero_le_one
  refine ⟨W.xiPrime X I η, ?_, ?_, ?_, ?_⟩
  · exact (hXn.add hone).add (isNonneg_finset_sum _ _ fun l _ =>
      isNonneg_finset_sum _ _ fun b _ => W.blockRep_isNonneg l (η l) b)
  · intro h0
    have h := congrArg (fun A : CyclicPoly n => A.coeff 0) h0
    simp only [xiPrime, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    have h1 : (1 : CyclicPoly n).coeff 0 = 1 := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have h2 := (isNonneg_finset_sum I (fun l => ∑ b, W.blockRep l (η l) b) fun l _ =>
      isNonneg_finset_sum _ _ fun b _ => W.blockRep_isNonneg l (η l) b) 0
    have h3 := hXn 0
    rw [h1] at h
    linarith
  · have hval : ∀ l ∈ I, evalAtP p n (∑ b, W.blockRep l (η l) b) =
        ∑ b, ((p : ZMod (p ^ n - 1)) ^ ((W.blockDec.place b + l).val + W.blockDec.size b) +
          (η l : ZMod (p ^ n - 1)) * (W.blockDec.coeff b : ZMod (p ^ n - 1)) *
            (p : ZMod (p ^ n - 1)) ^ (W.blockDec.place b + l).val) := by
      intro l hl
      rw [evalAtP_sum]
      exact Finset.sum_congr rfl fun b _ => W.evalAtP_blockRep l (hηI l hl) b
    rw [xiPrime, evalAtP_add, evalAtP_add, evalAtP_one, evalAtP_sum, Finset.sum_congr rfl hval]
    unfold Z' Z
    have hb := W.blockDec.eq_sum
    simp only [hb, Finset.sum_add_distrib]
    have hsum : ∀ l ∈ I, ∑ b, (η l : ZMod (p ^ n - 1)) * (W.blockDec.coeff b : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ (W.blockDec.place b + l).val =
        (η l : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ l.val *
          ∑ b, (W.blockDec.coeff b : ZMod (p ^ n - 1)) *
            (p : ZMod (p ^ n - 1)) ^ (W.blockDec.place b).val := by
      intro l _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [pow_val_add hp]; ring
    rw [Finset.sum_congr rfl hsum]
    ring
  · -- the norm
    have hlb : ∀ l ∈ I, ∑ b, l1Norm (W.blockRep l (η l) b) ≤
        W.s + (if η l = 0 then 0 else W.D * (p - 1)) := by
      intro l _
      calc ∑ b, l1Norm (W.blockRep l (η l) b)
          ≤ ∑ b, (1 + (if η l = 0 then 0 else W.blockDec.size b * (p - 1))) :=
            Finset.sum_le_sum fun b _ => W.l1Norm_blockRep_le l (η l) b
        _ = W.blockDec.len + (if η l = 0 then 0 else (∑ b, W.blockDec.size b) * (p - 1)) := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_one]
            split_ifs
            · simp
            · rw [Finset.sum_mul]
        _ ≤ W.s + (if η l = 0 then 0 else W.D * (p - 1)) := by
            have h1 := W.blockDec.len_le
            have h2 := W.blockDec.sum_size_le
            split_ifs
            · omega
            · have := Nat.mul_le_mul_right (p - 1) h2
              omega
    have hN : l1Norm (W.xiPrime X I η) ≤ l1Norm X + 1 + W.s * I.card +
        W.D * (p - 1) * (I.filter (η · ≠ 0)).card := by
      have e1 := l1Norm_add_le (X + 1) (∑ l ∈ I, ∑ b, W.blockRep l (η l) b)
      have e2 := l1Norm_add_le X 1
      have e3 : l1Norm (1 : CyclicPoly n) = 1 := by
        rw [AddMonoidAlgebra.one_def]; exact l1Norm_monomial 0 1
      have e4 : l1Norm (∑ l ∈ I, ∑ b, W.blockRep l (η l) b) ≤
          ∑ l ∈ I, (W.s + (if η l = 0 then 0 else W.D * (p - 1))) :=
        (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl =>
          (l1Norm_sum_le _ _).trans (hlb l hl))
      have e5 : ∑ l ∈ I, (W.s + (if η l = 0 then 0 else W.D * (p - 1))) =
          W.s * I.card + W.D * (p - 1) * (I.filter (η · ≠ 0)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
          Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
        simp only [ne_eq]
        ring
      unfold xiPrime
      omega
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by push_cast [Nat.cast_sub hp]; ring
    have := (Nat.cast_le (α := ℝ)).mpr hN
    push_cast [hp1] at this
    linarith

/-- **Step 2: (A3) for the modified element** (write-up: `eq:pointwiseA3`, from Step 1 and
`lem:A3rep`): `inputCost + ht(-Y') ≥ 1/2` for every outcome. -/
theorem one_half_le_inputCost_add_height (X : CyclicPoly n) (hX : X ∈ W.Xi.supp)
    (I : Finset (ZMod n)) (η : ZMod n → ℤ) (hη : η ∈ etaSet I) :
    1 / 2 ≤ W.inputCost X I η + height p n (-(W.Y' X I η)) := by
  obtain ⟨Ξ', hnn, hne, hval, hnorm⟩ := W.exists_nonneg_rep_Z' X hX I η hη
  have hp : 3 ≤ p := by have := W.eleven_le; omega
  have h := one_half_le_l1Norm_div_add_height_neg hp W.satisfiesA3 hnn hne
  rw [hval] at h
  have hK : 0 < (n : ℝ) * ((p : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hc : (l1Norm Ξ' : ℝ) / ((n : ℝ) * ((p : ℝ) - 1)) ≤ W.inputCost X I η := by
    unfold inputCost
    exact div_le_div_of_nonneg_right hnorm hK.le
  unfold Y'
  linarith

/-! ### Expectations under the modified distribution -/

/-- `𝔼 f(Ξ) = 𝔼_Ξ f`. -/
theorem modExpect_of_X (f : CyclicPoly n → ℝ) :
    W.modExpect (fun X _ _ => f X) = W.Xi.expect f := by
  rw [W.modExpect_of_eta_indep (fun X _ => f X)]
  unfold inputExpect FinDist.expect
  simp_rw [← Finset.sum_smul, W.subsetProb_etaProb_spec.2.1, one_smul]

/-- `𝔼|I| = 2θn`. -/
theorem modExpect_card : W.modExpect (fun _ I _ => (I.card : ℝ)) = 2 * W.theta * n := by
  rw [W.modExpect_of_eta_indep (fun _ I => (I.card : ℝ))]
  unfold inputExpect
  have hI : ∑ I : Finset (ZMod n), W.subsetProb I • (I.card : ℝ) = 2 * W.theta * n := by
    have : ∀ I : Finset (ZMod n), (I.card : ℝ) = ∑ l, (if {l} ⊆ I then (1 : ℝ) else 0) := by
      intro I
      simp only [Finset.singleton_subset_iff]
      rw [Finset.sum_boole]
      simp
    simp_rw [this, Finset.smul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ l : ZMod n, ∑ I : Finset (ZMod n), W.subsetProb I •
        (if {l} ⊆ I then (1 : ℝ) else 0) = 2 * W.theta := by
      intro l
      have := W.sum_subsetProb_of_subset {l}
      rw [Finset.card_singleton, pow_one] at this
      rw [← this]
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    ring
  simp_rw [hI]
  rw [← Finset.sum_smul, W.Xi.sum_wt, one_smul]

/-- **Step 3: the expected coefficient sum** (write-up: `eq:inputheight`):
`𝔼 inputCost ≤ γ + 1/(n(p-1)) + 2θs/(p-1) + C₅^{1/3} ρ D`. -/
theorem modExpect_inputCost_le :
    W.modExpect W.inputCost ≤ W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1)) +
      2 * W.theta * W.s / ((p : ℝ) - 1) + fourierC₅ ^ ((1 : ℝ) / 3) * W.rho * W.D := by
  have hp : 11 ≤ p := W.eleven_le
  have hp1 : (1 : ℝ) < p - 1 := by have : (11 : ℝ) ≤ p := (by exact_mod_cast hp); linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  set K := (n : ℝ) * ((p : ℝ) - 1) with hK
  have hK0 : 0 < K := by positivity
  -- bound the number of places with `η_l ≠ 0`
  have hfilt : ∀ X ∈ W.Xi.supp, ∀ I, ∀ η ∈ etaSet I,
      W.inputCost X I η ≤ ((l1Norm X : ℝ) + 1 + W.s * I.card +
        W.D * ((p : ℝ) - 1) * ∑ l, (if η l ≠ 0 then (1 : ℝ) else 0)) / K := by
    intro X _ I η _
    unfold inputCost
    refine div_le_div_of_nonneg_right ?_ hK0.le
    have hc : ((I.filter (η · ≠ 0)).card : ℝ) ≤ ∑ l, (if η l ≠ 0 then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))
    have hD : 0 ≤ (W.D : ℝ) * ((p : ℝ) - 1) := by positivity
    nlinarith
  refine (W.modExpect_mono hfilt).trans ?_
  -- linearity
  have hsplit : W.modExpect (fun X I η => ((l1Norm X : ℝ) + 1 + W.s * I.card +
        W.D * ((p : ℝ) - 1) * ∑ l, (if η l ≠ 0 then (1 : ℝ) else 0)) / K) =
      (W.modExpect (fun X _ _ => (l1Norm X : ℝ)) + 1 + W.s * W.modExpect (fun _ I _ => (I.card : ℝ)) +
        W.D * ((p : ℝ) - 1) * ∑ l, W.modExpect (fun _ _ η => if η l ≠ 0 then (1 : ℝ) else 0)) / K := by
    simp_rw [div_eq_inv_mul]
    rw [W.modExpect_const_mul K⁻¹, W.modExpect_add, W.modExpect_add, W.modExpect_add,
      W.modExpect_const, W.modExpect_const_mul, W.modExpect_const_mul, W.modExpect_finsetSum]
  rw [hsplit, W.modExpect_of_X, W.modExpect_card]
  -- the probabilities `ℙ(l ∈ I, η_l ≠ 0) ≤ C₅^{1/3} ρ`
  have hη : ∀ l, W.modExpect (fun _ _ η => if η l ≠ 0 then (1 : ℝ) else 0) ≤
      fourierC₅ ^ ((1 : ℝ) / 3) * W.rho := by
    intro l
    rw [W.modExpect_eta_ne_zero]
    have := W.inputExpect_indicator_le {l} (fun z => W.F l (toConfig p n z) / 2)
      (fourierC₅ ^ ((1 : ℝ) / 3) * W.E ^ (-(1 : ℝ) / 3) / 2) (fun t => by
        have h := (W.expect_F_le_expect_qR_le t l)
        have h2 : W.Xi.expect (fun X => W.F l (toConfig p n (W.Y₀ X + t)) / 2) =
            W.Xi.expect (fun X => W.F l (toConfig p n (W.Y₀ X + t))) / 2 := by
          simp_rw [div_eq_inv_mul]
          rw [FinDist.expect_const_mul]
        rw [h2]
        linarith [h.1, h.2])
    refine this.trans (le_of_eq ?_)
    rw [Finset.card_singleton, pow_one]
    have hE0 : 0 < W.E := by linarith [W.two_le_E]
    have : W.E ^ (-(1 : ℝ) / 3) = (W.E ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hE0.le]
    rw [this, ← W.theta_mul_inv_rpow]
    ring
  have hsum : ∑ l, W.modExpect (fun _ _ η => if η l ≠ 0 then (1 : ℝ) else 0) ≤
      n * (fourierC₅ ^ ((1 : ℝ) / 3) * W.rho) := by
    refine (Finset.sum_le_sum fun l _ => hη l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hD0 : 0 ≤ (W.D : ℝ) * ((p : ℝ) - 1) := by positivity
  have hgamma : W.gamma = W.Xi.expect (fun X => (l1Norm X : ℝ)) / K := rfl
  rw [hgamma, div_le_iff₀ hK0]
  have e1 : (W.Xi.expect (fun X => (l1Norm X : ℝ)) / K + 1 / K + 2 * W.theta * W.s / ((p : ℝ) - 1) +
      fourierC₅ ^ ((1 : ℝ) / 3) * W.rho * W.D) * K = W.Xi.expect (fun X => (l1Norm X : ℝ)) + 1 +
      W.s * (2 * W.theta * n) + W.D * ((p : ℝ) - 1) * (n * (fourierC₅ ^ ((1 : ℝ) / 3) * W.rho)) := by
    rw [hK]
    field_simp
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hsum hD0]

end FourierWeights

/-- The constant `C₀ = 32π max{2, C₅^{1/3}}` of `thm:fourier`. -/
noncomputable def fourierC₀ : ℝ := 32 * Real.pi * max 2 (fourierC₅ ^ ((1 : ℝ) / 3))

/-- **Step 4: conclusion for fixed data** (write-up: proof of `thm:fourier`,
"Conclusion").  If `𝔼 ht(-Y') ≤ 1/2 - E^{-5/6}/(32π)` (`prop:outputheight`), then
`√E ≤ C₀ (D + s E^{1/3}/(p-1) + E^{4/3} (γ + 1/(n(p-1))))`. -/
theorem FourierWeights.sqrt_E_le [NeZero n] (W : FourierWeights p n)
    (hout : W.modExpect (fun X I η => height p n (-(W.Y' X I η))) ≤
      1 / 2 - W.E ^ (-(5 : ℝ) / 6) / (32 * Real.pi)) :
    Real.sqrt W.E ≤ fourierC₀ * ((W.D : ℝ) + (W.s : ℝ) * W.E ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) +
      W.E ^ ((4 : ℝ) / 3) * (W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1)))) := by
  have hp : 11 ≤ p := W.eleven_le
  have hp1 : (1 : ℝ) < p - 1 := by have : (11 : ℝ) ≤ p := (by exact_mod_cast hp); linarith
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  -- `1/2 ≤ 𝔼 inputCost + 𝔼 ht(-Y')`
  have hlow : 1 / 2 ≤ W.modExpect W.inputCost +
      W.modExpect (fun X I η => height p n (-(W.Y' X I η))) := by
    rw [← W.modExpect_add, ← W.modExpect_const (1 / 2)]
    exact W.modExpect_mono fun X hX I η hη => W.one_half_le_inputCost_add_height X hX I η hη
  have hin := W.modExpect_inputCost_le
  have key : W.E ^ (-(5 : ℝ) / 6) / (32 * Real.pi) ≤ W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1)) +
      2 * W.theta * W.s / ((p : ℝ) - 1) + fourierC₅ ^ ((1 : ℝ) / 3) * W.rho * W.D := by
    linarith
  -- multiply by `E^{4/3}`
  have hE43 : 0 < W.E ^ ((4 : ℝ) / 3) := W.E_rpow_pos _
  have r1 : W.E ^ ((4 : ℝ) / 3) * W.E ^ (-(5 : ℝ) / 6) = Real.sqrt W.E := by
    rw [← Real.rpow_add hE0, Real.sqrt_eq_rpow]; norm_num
  have r2 : W.E ^ ((4 : ℝ) / 3) * W.theta = W.E ^ ((1 : ℝ) / 3) := by
    unfold FourierSetup.theta
    rw [← Real.rpow_neg_one, ← Real.rpow_add hE0]; norm_num
  have r3 : W.E ^ ((4 : ℝ) / 3) * W.rho = 1 := by
    unfold FourierSetup.rho
    rw [← Real.rpow_add hE0]; norm_num
  have hmul := mul_le_mul_of_nonneg_left key hE43.le
  have hlhs : W.E ^ ((4 : ℝ) / 3) * (W.E ^ (-(5 : ℝ) / 6) / (32 * Real.pi)) =
      Real.sqrt W.E / (32 * Real.pi) := by rw [← r1]; ring
  have hrhs : W.E ^ ((4 : ℝ) / 3) * (W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1)) +
      2 * W.theta * W.s / ((p : ℝ) - 1) + fourierC₅ ^ ((1 : ℝ) / 3) * W.rho * W.D) =
      W.E ^ ((4 : ℝ) / 3) * (W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1))) +
        2 * (W.s * W.E ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1)) + fourierC₅ ^ ((1 : ℝ) / 3) * W.D := by
    rw [← r2]
    have : fourierC₅ ^ ((1 : ℝ) / 3) * W.D = fourierC₅ ^ ((1 : ℝ) / 3) * W.D *
        (W.E ^ ((4 : ℝ) / 3) * W.rho) := by rw [r3, mul_one]
    rw [this]
    ring
  rw [hlhs, hrhs] at hmul
  -- final constants
  have hgamma0 : 0 ≤ W.gamma := by
    unfold FourierSetup.gamma
    refine div_nonneg ?_ (by positivity)
    exact Finset.sum_nonneg fun X hX => smul_nonneg (W.Xi.wt_nonneg X hX) (Nat.cast_nonneg _)
  set M := max 2 (fourierC₅ ^ ((1 : ℝ) / 3))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMC : fourierC₅ ^ ((1 : ℝ) / 3) ≤ M := le_max_right _ _
  have hA : 0 ≤ W.E ^ ((4 : ℝ) / 3) * (W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1))) := by
    have : 0 < (n : ℝ) * ((p : ℝ) - 1) := by positivity
    positivity
  have hB : 0 ≤ W.s * W.E ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) := by
    have := W.E_rpow_pos ((1 : ℝ) / 3)
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  have hDn : (0 : ℝ) ≤ W.D := Nat.cast_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at hmul
  unfold fourierC₀
  have h1 : W.E ^ ((4 : ℝ) / 3) * (W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1))) +
      2 * (W.s * W.E ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1)) + fourierC₅ ^ ((1 : ℝ) / 3) * W.D ≤
      M * ((W.D : ℝ) + W.s * W.E ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) +
        W.E ^ ((4 : ℝ) / 3) * (W.gamma + 1 / ((n : ℝ) * ((p : ℝ) - 1)))) := by
    nlinarith [mul_le_mul_of_nonneg_right hMC hDn]
  nlinarith

/-- **The Fourier inequality** (write-up: `thm:fourier`).  There are absolute
constants `C₀ ≥ 1` and `E₀ ≥ 2` for which the statement `IsFourierConstant C₀ E₀` holds.
(Proof: take `E₀ = E₁` of `exists_outputHeight_bound` and `C₀ = fourierC₀`; build a
`FourierSetup` from the hypotheses, choose `ν` by `FourierSetup.exists_multiplier`, and
apply `FourierWeights.sqrt_E_le`.) -/
theorem exists_fourierConstant : ∃ C₀ E₀ : ℝ, 1 ≤ C₀ ∧ 2 ≤ E₀ ∧ IsFourierConstant C₀ E₀ := by
  obtain ⟨E₁, hE₁2, hE₁⟩ := exists_outputHeight_bound
  refine ⟨fourierC₀, E₁, ?_, hE₁2, ?_⟩
  · unfold fourierC₀
    have := Real.two_le_pi
    have : (2 : ℝ) ≤ max 2 (fourierC₅ ^ ((1 : ℝ) / 3)) := le_max_left _ _
    nlinarith
  · intro p n _ hp hp11 d hd T hT A E hE hEE₀ s D hblocks Xi hnonneg hsmall γ hγ
    subst hE hγ
    let S : FourierSetup p n :=
      { d := d, T := T, A := A, s := s, D := D, Xi := Xi, prime := hp, eleven_le := hp11,
        satisfiesA3 := hd, le_T := hT, two_le_energy := by linarith, blocks := hblocks,
        nonneg := hnonneg, smallCoeff := hsmall }
    obtain ⟨ν, h1, h2, h3⟩ := S.exists_multiplier
    let W : FourierWeights p n := { S with ν := ν, one_le_ν := h1, ν_le := h2, multiplier := h3 }
    exact W.sqrt_E_le (hE₁ p n W hEE₀)

end DembowskiOstrom
