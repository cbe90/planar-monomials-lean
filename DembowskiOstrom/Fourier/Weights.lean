module

public import DembowskiOstrom.Fourier.Setup

@[expose] public section

/-!
# The weights `β_g` and the trigonometric polynomials `P_l`

Write-up: `fourier.tex`, Section "The multiplier and the weights", second part
(`Q`, `β_g`, `eq:beta`, `φ_l`, `P_l`, `eq:Gnorms`, `lem:firstorder`); `lem:secondorder` is
in `Fourier/SecondOrder.lean`.

After `lem:multiplier`(a) the write-up fixes a multiplier `ν`.  `FourierWeights p n`
extends `FourierSetup p n` by such a `ν`; all later objects (`β`, `φ_l`, `P_l`, `q_l`,
`F_l`, the modified random element) are defined from a `FourierWeights`.

Sums over two-element subsets `{l, l'}` of `ℤ/nℤ` are written as sums over
`J ∈ Finset.univ.powersetCard 2`, with `τ_l τ_{l'} = ∏_{l ∈ J} τ_l` and
`P_l P_{l'} = ∏_{l ∈ J} P_l`.
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- **The standing data with a fixed multiplier `ν`** (write-up: `sec:weights`, after
`lem:multiplier`): the hypotheses of `FourierSetup` and an integer `1 ≤ ν ≤ ⌈4T⌉` with the
property of `lem:multiplier`(a). -/
structure FourierWeights (p n : ℕ) [NeZero n] extends FourierSetup p n where
  /-- The multiplier `ν`. -/
  ν : ℕ
  one_le_ν : 1 ≤ ν
  ν_le : ν ≤ ⌈4 * T⌉₊
  multiplier : 9 / 16 * (toFourierSetup.k : ℝ) ≤
    ∑ g ∈ toFourierSetup.marked, toFourierSetup.sh ν 1 g ^ 2

/-! ### Linearity of `c_f` -/

namespace TrigPoly

/-- `c_f` is additive. -/
theorem gridCoeff_add (f : ZMod (p ^ n - 1)) (P P' : TrigPoly n) :
    gridCoeff p n f (P + P') = gridCoeff p n f P + gridCoeff p n f P' := by
  unfold gridCoeff
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by split_ifs <;> simp)]

/-- `c_f(c P) = c c_f(P)`. -/
theorem gridCoeff_smul (f : ZMod (p ^ n - 1)) (c : ℂ) (P : TrigPoly n) :
    gridCoeff p n f (c • P) = c * gridCoeff p n f P := by
  unfold gridCoeff
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by split_ifs <;> simp

/-- `c_f(c e(W · u)) = c [W(p) = -f]`. -/
theorem gridCoeff_single (f : ZMod (p ^ n - 1)) (W : CyclicPoly n) (c : ℂ) :
    gridCoeff p n f (AddMonoidAlgebra.single W c) = if evalAtP p n W = -f then c else 0 := by
  unfold gridCoeff
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- `c_f(0) = 0`. -/
theorem gridCoeff_zero (f : ZMod (p ^ n - 1)) : gridCoeff p n f (0 : TrigPoly n) = 0 := by
  simp [gridCoeff]

/-- `c_f` commutes with finite sums. -/
theorem gridCoeff_finset_sum (f : ZMod (p ^ n - 1)) {ι : Type*} (s : Finset ι)
    (P : ι → TrigPoly n) : gridCoeff p n f (∑ i ∈ s, P i) = ∑ i ∈ s, gridCoeff p n f (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gridCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gridCoeff_add, ih]

/-- `c_f(1) = [f = 0]`. -/
theorem gridCoeff_one (f : ZMod (p ^ n - 1)) :
    gridCoeff p n f (1 : TrigPoly n) = if f = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, gridCoeff_single, evalAtP_zero]
  simp [eq_comm, neg_eq_zero]

end TrigPoly

/-! ### Signed unit monomials `±X^g` -/

/-- The sign `+1` (for `true`) or `-1` (for `false`). -/
def boolSign (b : Bool) : ℤ := if b then 1 else -1

/-- The signed unit monomial `±X^g` for `x = (g, ±)`. -/
noncomputable def unitMono (x : ZMod n × Bool) : CyclicPoly n := monomial x.1 (boolSign x.2)

/-- The coefficient `∓ i/2` of `e(±u_g)` in `sin(2π u_g)`. -/
noncomputable def sinCoeff (b : Bool) : ℂ := if b then -(Complex.I / 2) else Complex.I / 2

theorem coeff_unitMono (x : ZMod n × Bool) (a : ZMod n) :
    (unitMono x).coeff a = if x.1 = a then boolSign x.2 else 0 := by
  simp [unitMono, monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem l1Norm_unitMono (x : ZMod n × Bool) : l1Norm (unitMono x) = 1 := by
  rw [unitMono, l1Norm_monomial]
  cases x.2 <;> rfl

theorem evalAtP_unitMono (x : ZMod n × Bool) :
    evalAtP p n (unitMono x) = (boolSign x.2 : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ x.1.val :=
  evalAtP_monomial _ _

/-- The sum of the coefficients of `±X^g` is `±1`. -/
theorem sum_coeff_unitMono [NeZero n] (x : ZMod n × Bool) :
    ∑ a, (unitMono x).coeff a = boolSign x.2 := by
  simp [coeff_unitMono]

/-- `sin(2π u_g) = ∑_± ∓(i/2) e(±u_g)`. -/
theorem sinPoly_eq_sum (g : ZMod n) :
    sinPoly g = ∑ b : Bool, AddMonoidAlgebra.single (unitMono (g, b)) (sinCoeff b) := by
  rw [Fintype.sum_bool]
  rfl

/-- **Sums of signed unit monomials do not cancel unless they are opposite**: if
`±X^a ± X^b = ±X^c ± X^d ≠ 0`, the two pairs agree up to order. -/
theorem unitMono_pair_eq_or_swap {x y x' y' : ZMod n × Bool}
    (h : unitMono x + unitMono y = unitMono x' + unitMono y')
    (h0 : unitMono x + unitMono y ≠ 0) :
    (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) := by
  obtain ⟨g, b⟩ := x
  obtain ⟨g', b'⟩ := y
  obtain ⟨h₁, c⟩ := x'
  obtain ⟨h₂, c'⟩ := y'
  have H : ∀ a, (if g = a then boolSign b else 0) + (if g' = a then boolSign b' else 0) =
      (if h₁ = a then boolSign c else 0) + (if h₂ = a then boolSign c' else 0) := by
    intro a
    have := congrArg (fun W : CyclicPoly n => W.coeff a) h
    simpa [AddMonoidAlgebra.coeff_add, coeff_unitMono] using this
  have s0 : ∀ b, boolSign b ≠ 0 := by intro b; cases b <;> simp [boolSign]
  have sinj : ∀ b c, boolSign b = boolSign c → b = c := by
    intro b c; cases b <;> cases c <;> simp [boolSign]
  have s2 : ∀ b c, boolSign b + boolSign b ≠ boolSign c := by
    intro b c; cases b <;> cases c <;> simp [boolSign]
  have s2' : ∀ b c c', boolSign c + boolSign c' = boolSign b + boolSign b → c = b ∧ c' = b := by
    intro b c c'; cases b <;> cases c <;> cases c' <;> simp [boolSign]
  have s00 : ∀ b, boolSign b + boolSign b ≠ 0 := by intro b; cases b <;> simp [boolSign]
  by_cases e1 : g = g'
  · subst e1
    have hb : b = b' := by
      by_contra hne
      apply h0
      refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_unitMono,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hga : g = a
      · cases b <;> cases b' <;> simp [hga, boolSign] at hne ⊢
      · simp [hga]
    subst hb
    by_cases e2 : h₁ = h₂
    · subst e2
      have Hg := H g
      by_cases e3 : h₁ = g
      · subst e3
        simp only [↓reduceIte] at Hg
        obtain ⟨hc, hc'⟩ := s2' b c c' Hg.symm
        left
        simp [hc, hc']
      · simp only [↓reduceIte, e3] at Hg
        exact absurd (by simpa using Hg) (s00 b)
    · exfalso
      have Hh := H h₁
      by_cases e3 : g = h₁
      · subst e3
        simp only [↓reduceIte, Ne.symm e2] at Hh
        exact s2 b c (by simpa using Hh)
      · simp only [↓reduceIte, e3, Ne.symm e2] at Hh
        exact s0 c (by simpa using Hh.symm)
  · by_cases e2 : h₁ = h₂
    · exfalso
      subst e2
      have Hg := H g
      have Hg' := H g'
      simp only [↓reduceIte, e1, Ne.symm e1] at Hg Hg'
      by_cases e3 : h₁ = g
      · subst e3
        simp only [↓reduceIte, e1] at Hg'
        exact s0 b' (by simpa using Hg')
      · simp only [↓reduceIte, e3] at Hg
        exact s0 b (by simpa using Hg)
    · have Hh1 := H h₁
      have Hh2 := H h₂
      simp only [↓reduceIte, e2, Ne.symm e2] at Hh1 Hh2
      have hm1 : h₁ = g ∨ h₁ = g' := by
        by_contra hc
        push Not at hc
        simp only [Ne.symm hc.1, Ne.symm hc.2, ↓reduceIte] at Hh1
        exact s0 c (by simpa using Hh1.symm)
      have hm2 : h₂ = g ∨ h₂ = g' := by
        by_contra hc
        push Not at hc
        simp only [Ne.symm hc.1, Ne.symm hc.2, ↓reduceIte] at Hh2
        exact s0 c' (by simpa using Hh2.symm)
      rcases hm1 with rfl | rfl
      · have hh2 : h₂ = g' := by
          rcases hm2 with h' | h'
          · exact absurd h'.symm e2
          · exact h'
        subst hh2
        simp only [↓reduceIte, e1, Ne.symm e1] at Hh1 Hh2
        left
        simp [sinj _ _ (by simpa using Hh1), sinj _ _ (by simpa using Hh2)]
      · have hh2 : h₂ = g := by
          rcases hm2 with h' | h'
          · exact h'
          · exact absurd h'.symm e2
        subst hh2
        simp only [↓reduceIte, e1, Ne.symm e1] at Hh1 Hh2
        right
        simp [sinj _ _ (by simpa using Hh1), sinj _ _ (by simpa using Hh2)]

/-- `±X^a ± X^b ± X^c ≠ 0`: the sum of the coefficients is odd. -/
theorem unitMono_add_add_ne_zero [NeZero n] (x y z : ZMod n × Bool) :
    unitMono x + unitMono y + unitMono z ≠ 0 := by
  intro h
  have := congrArg (fun W : CyclicPoly n => ∑ a, W.coeff a) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib,
    sum_coeff_unitMono] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_const_zero] at this
  cases x.2 <;> cases y.2 <;> cases z.2 <;> simp [boolSign] at this <;> omega

/-- `±X^a ± X^b ≠ 0` unless the signs are opposite and `a = b`; here: `X^a + X^b ≠ 0`. -/
theorem unitMono_true_add_ne_zero [NeZero n] (a b : ZMod n) :
    unitMono (a, true) + unitMono (b, true) ≠ 0 := by
  intro h
  have := congrArg (fun W : CyclicPoly n => ∑ x, W.coeff x) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib,
    sum_coeff_unitMono, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_const_zero] at this
  simp [boolSign] at this

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- `Q = (∑_{g marked} s_1(g)²)^{1/2}`. -/
noncomputable def Q : ℝ := Real.sqrt (∑ g ∈ W.marked, W.sh W.ν 1 g ^ 2)

/-- `β_g = s_1(g)/Q` for marked `g`, and `0` otherwise. -/
noncomputable def beta (g : ZMod n) : ℝ :=
  if g ∈ W.marked then W.sh W.ν 1 g / W.Q else 0

/-- `φ_l(u) = ∑_g β_{g+l} sin(2π u_g)`, as a trigonometric polynomial. -/
noncomputable def phi (l : ZMod n) : TrigPoly n :=
  ∑ g, ((W.beta (g + l) : ℝ) : ℂ) • sinPoly g

/-- `P_l = (1 + φ_l)²`. -/
noncomputable def trigP (l : ZMod n) : TrigPoly n := (1 + W.phi l) ^ 2

/-- The coefficient `β_{g+l} · (∓ i/2)` of `e(±u_g)` in `φ_l`. -/
noncomputable def phiCoeff (l : ZMod n) (x : ZMod n × Bool) : ℂ :=
  (W.beta (x.1 + l) : ℂ) * sinCoeff x.2

/-- `φ_l = ∑_{(g, ±)} β_{g+l} (∓ i/2) e(±u_g)`. -/
theorem phi_eq_sum (l : ZMod n) :
    W.phi l = ∑ x : ZMod n × Bool, AddMonoidAlgebra.single (unitMono x) (W.phiCoeff l x) := by
  rw [phi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sinPoly_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.smul_single', phiCoeff]

/-- `φ_l² = ∑_{x, y} c_x c_y e((±X^a ± X^b) · u)`. -/
theorem phi_mul_phi_eq_sum (l : ZMod n) :
    W.phi l * W.phi l = ∑ x : ZMod n × Bool, ∑ y : ZMod n × Bool,
      AddMonoidAlgebra.single (unitMono x + unitMono y) (W.phiCoeff l x * W.phiCoeff l y) := by
  rw [phi_eq_sum, Finset.sum_mul_sum]
  simp_rw [AddMonoidAlgebra.single_mul_single]

/-- `P_l = 1 + φ_l + φ_l + φ_l²`. -/
theorem trigP_eq (l : ZMod n) : W.trigP l = 1 + W.phi l + W.phi l + W.phi l * W.phi l := by
  rw [trigP]
  ring

/-- `|c_x| = |β_{g+l}|/2`. -/
theorem norm_phiCoeff (l : ZMod n) (x : ZMod n × Bool) :
    ‖W.phiCoeff l x‖ = |W.beta (x.1 + l)| / 2 := by
  rw [phiCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  cases x.2 <;> simp [sinCoeff, div_eq_mul_inv]

/-! #### `eq:beta` -/

theorem Q_sq_eq : W.Q ^ 2 = ∑ g ∈ W.marked, W.sh W.ν 1 g ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `Q² ≥ (9/32) E` (write-up: before `eq:beta`). -/
theorem Q_sq_ge : 9 / 32 * W.E ≤ W.Q ^ 2 := by
  rw [Q_sq_eq]
  have h1 := W.multiplier
  have h2 := (W.toFourierSetup.k_bounds).1
  linarith

theorem Q_pos : 0 < W.Q := by
  have h := W.Q_sq_ge
  have hE := W.two_le_E
  have hQ0 : 0 ≤ W.Q := Real.sqrt_nonneg _
  by_contra hne
  have : W.Q = 0 := le_antisymm (not_lt.mp hne) hQ0
  rw [this] at h
  linarith

/-- `∑_g β_g² = 1` (write-up: `eq:beta`). -/
theorem sum_beta_sq : ∑ g, W.beta g ^ 2 = 1 := by
  have hQ := W.Q_pos
  have h : ∀ g, W.beta g ^ 2 = if g ∈ W.marked then W.sh W.ν 1 g ^ 2 / W.Q ^ 2 else 0 := by
    intro g
    unfold beta
    split_ifs <;> simp [div_pow]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← Q_sq_eq, div_self]
  positivity

/-- `∑_g |β_g| ≤ √k ≤ 2√E` (write-up: `eq:beta`). -/
theorem sum_abs_beta_le :
    ∑ g, |W.beta g| ≤ Real.sqrt W.k ∧ Real.sqrt W.k ≤ 2 * Real.sqrt W.E := by
  have hE := W.two_le_E
  constructor
  · have h0 : ∀ g ∉ W.marked, W.beta g = 0 := fun g hg => by simp [beta, hg]
    have hsub : ∑ g, |W.beta g| = ∑ g ∈ W.marked, |W.beta g| := by
      rw [← Finset.sum_subset (Finset.subset_univ W.marked) fun g _ hg => by simp [h0 g hg]]
    have hsq : ∑ g ∈ W.marked, W.beta g ^ 2 = 1 := by
      rw [← W.sum_beta_sq, ← Finset.sum_subset (Finset.subset_univ W.marked) fun g _ hg => by
        simp [h0 g hg]]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W.marked (fun g => |W.beta g|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, sq_abs, hsq, one_mul] at hcs
    rw [hsub]
    exact Real.le_sqrt_of_sq_le (by unfold FourierSetup.k; exact hcs)
  · have hk := (W.toFourierSetup.k_bounds).2
    calc Real.sqrt W.k ≤ Real.sqrt (4 * W.E) := Real.sqrt_le_sqrt hk
      _ = 2 * Real.sqrt W.E := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- `∑_g β_g s_1(g) = Q ≥ √E / 2` (write-up: `eq:beta`). -/
theorem sum_beta_mul_sh :
    ∑ g, W.beta g * W.sh W.ν 1 g = W.Q ∧ Real.sqrt W.E / 2 ≤ W.Q := by
  have hQ := W.Q_pos
  constructor
  · have h : ∀ g, W.beta g * W.sh W.ν 1 g =
        if g ∈ W.marked then W.sh W.ν 1 g ^ 2 / W.Q else 0 := by
      intro g
      unfold beta
      split_ifs <;> ring
    simp_rw [h]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← Q_sq_eq]
    field_simp
  · have h := W.Q_sq_ge
    have hE := W.two_le_E
    have h1 : Real.sqrt W.E / 2 = Real.sqrt (W.E / 4) := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h1, show W.Q = Real.sqrt (W.Q ^ 2) from (Real.sqrt_sq hQ.le).symm]
    exact Real.sqrt_le_sqrt (by linarith)

/-! #### The polynomials `φ_l`, `P_l` -/

/-- The function `φ_l`. -/
theorem eval_phi (l : ZMod n) (u : Torus n) :
    (W.phi l).eval u = ((∑ g, W.beta (g + l) * sinT (u g) : ℝ) : ℂ) := by
  rw [phi, eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [eval_smul, eval_sinPoly]

/-- `P_l` takes the nonnegative real values `(1 + φ_l(u))²`. -/
theorem eval_trigP (l : ZMod n) (u : Torus n) :
    (W.trigP l).eval u = (((1 + ∑ g, W.beta (g + l) * sinT (u g)) ^ 2 : ℝ) : ℂ) := by
  rw [trigP, sq, eval_mul, eval_add, eval_one, eval_phi]
  push_cast
  ring

/-- `∑_g |β_{g+l}| = ∑_g |β_g|`, and similarly for any function of `β`. -/
theorem sum_shift (l : ZMod n) (F : ℝ → ℝ) : ∑ g, F (W.beta (g + l)) = ∑ g, F (W.beta g) :=
  Fintype.sum_equiv (Equiv.addRight l) _ _ (fun _ => rfl)

/-- `deg (1 + φ_l)^j ≤ j` and `‖(1 + φ_l)^j‖₁ ≤ (3√E)^j` (write-up: `eq:Gnorms`). -/
theorem deg_norm1_one_add_phi_pow (l : ZMod n) (j : ℕ) :
    ((1 + W.phi l) ^ j).deg ≤ j ∧ ((1 + W.phi l) ^ j).norm1 ≤ (3 * Real.sqrt W.E) ^ j := by
  have hE := W.two_le_E
  have hdeg : (1 + W.phi l).deg ≤ 1 := by
    refine (deg_add_le _ _).trans (max_le (by rw [(deg_one_and_norm1_one).1]; omega) ?_)
    refine deg_finset_sum_le _ _ _ fun g _ => ?_
    exact (deg_smul_le_and_norm1_smul _ _).1.trans (deg_sinPoly_le_and_norm1_sinPoly g).1
  have hnorm : (1 + W.phi l).norm1 ≤ 3 * Real.sqrt W.E := by
    refine (norm1_add_le _ _).trans ?_
    rw [(deg_one_and_norm1_one).2]
    have h1 : (W.phi l).norm1 ≤ ∑ g, |W.beta (g + l)| := by
      refine (norm1_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
      rw [(deg_smul_le_and_norm1_smul _ _).2, (deg_sinPoly_le_and_norm1_sinPoly g).2, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    have h2 := W.sum_shift l (fun t => |t|)
    have h3 := W.sum_abs_beta_le
    have h4 : 1 ≤ Real.sqrt W.E := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [h3.1, h3.2]
  refine ⟨(deg_pow_le _ j).trans (by nlinarith), (norm1_pow_le _ j).trans ?_⟩
  exact pow_le_pow_left₀ (norm1_nonneg _) hnorm j

/-! #### `lem:firstorder` -/

/-- `c_f(φ_l) = ∑_x [(±X^g)(p) = -f] c_x`. -/
theorem gridCoeff_phi (f : ZMod (p ^ n - 1)) (l : ZMod n) :
    gridCoeff p n f (W.phi l) = ∑ x : ZMod n × Bool,
      if evalAtP p n (unitMono x) = -f then W.phiCoeff l x else 0 := by
  rw [phi_eq_sum, gridCoeff_finset_sum]
  simp_rw [gridCoeff_single]

/-- `c_f(φ_l²) = ∑_{x,y} [(±X^a ± X^b)(p) = -f] c_x c_y`. -/
theorem gridCoeff_phi_mul_phi (f : ZMod (p ^ n - 1)) (l : ZMod n) :
    gridCoeff p n f (W.phi l * W.phi l) = ∑ x : ZMod n × Bool, ∑ y : ZMod n × Bool,
      if evalAtP p n (unitMono x + unitMono y) = -f then W.phiCoeff l x * W.phiCoeff l y
        else 0 := by
  rw [phi_mul_phi_eq_sum, gridCoeff_finset_sum]
  simp_rw [gridCoeff_finset_sum, gridCoeff_single]

/-- **First-order coefficients** (write-up: `lem:firstorder`(a)):
`c_{p^g}(P_l) = i β_{g+l}`. -/
theorem gridCoeff_pow_trigP (g l : ZMod n) :
    gridCoeff p n ((p : ZMod (p ^ n - 1)) ^ g.val) (W.trigP l) =
      Complex.I * (W.beta (g + l) : ℂ) := by
  have hp := W.eleven_le
  set f := (p : ZMod (p ^ n - 1)) ^ g.val with hf
  have hfx : evalAtP p n (unitMono (g, true)) = f := by
    rw [evalAtP_unitMono]
    simp [boolSign, hf]
  -- `f ≠ 0`
  have hf0 : f ≠ 0 := by
    intro h0
    rw [← hfx] at h0
    have := eq_zero_of_l1Norm_le_eight_of_evalAtP_eq_zero hp
      (by rw [l1Norm_unitMono]; norm_num) h0
    have h1 := congrArg (fun W : CyclicPoly n => ∑ a, W.coeff a) this
    simp [sum_coeff_unitMono, boolSign] at h1
  -- the linear term
  have hlin : gridCoeff p n f (W.phi l) = W.phiCoeff l (g, false) := by
    rw [gridCoeff_phi, Finset.sum_eq_single (g, false)]
    · rw [ite_eq_left]
      rw [evalAtP_unitMono, hf]
      simp [boolSign]
    · rintro ⟨g', b⟩ _ hne
      rw [ite_eq_right]
      intro hev
      cases b
      · -- `-p^{g'} = -p^g` forces `g' = g`
        apply hne
        have hev' : evalAtP p n (unitMono (g', true)) = evalAtP p n (unitMono (g, true)) := by
          rw [evalAtP_unitMono] at hev
          rw [evalAtP_unitMono, evalAtP_unitMono]
          rw [hf] at hev
          simp only [boolSign] at hev ⊢
          push_cast at hev ⊢
          linear_combination -hev
        have := eq_of_evalAtP_eq_of_l1Norm_le_four hp (by rw [l1Norm_unitMono]; norm_num)
          (by rw [l1Norm_unitMono]; norm_num) hev'
        have h2 := congrArg (fun W : CyclicPoly n => W.coeff g') this
        simp only [coeff_unitMono, ↓reduceIte] at h2
        by_cases hgg : g = g'
        · rw [hgg]
        · simp [hgg, boolSign] at h2
      · -- `p^{g'} = -p^g` is impossible
        have h0 : evalAtP p n (unitMono (g', true) + unitMono (g, true)) = 0 := by
          rw [evalAtP_add, hev, hfx, neg_add_cancel]
        exact unitMono_true_add_ne_zero g' g (eq_zero_of_l1Norm_le_eight_of_evalAtP_eq_zero hp
          ((l1Norm_add_le _ _).trans (by rw [l1Norm_unitMono, l1Norm_unitMono]; norm_num)) h0)
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the quadratic term vanishes
  have hquad : gridCoeff p n f (W.phi l * W.phi l) = 0 := by
    rw [gridCoeff_phi_mul_phi]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right]
    intro hev
    have h0 : evalAtP p n (unitMono x + unitMono y + unitMono (g, true)) = 0 := by
      rw [evalAtP_add, hev, hfx, neg_add_cancel]
    exact absurd (eq_zero_of_l1Norm_le_eight_of_evalAtP_eq_zero hp
      ((l1Norm_add_le _ _).trans (by
        have := l1Norm_add_le (unitMono x) (unitMono y)
        rw [l1Norm_unitMono, l1Norm_unitMono] at this
        rw [l1Norm_unitMono]
        omega)) h0) (unitMono_add_add_ne_zero x y (g, true))
  rw [trigP_eq, gridCoeff_add, gridCoeff_add, gridCoeff_add, gridCoeff_one, ite_eq_right hf0,
    hlin, hquad, phiCoeff]
  simp [sinCoeff]
  ring

/-- **Other coefficients of `P_l`** (write-up: `lem:firstorder`(b)).  If `f ≠ 0` and
`f ≠ ±p^g` for all `g`, then `∑_l τ_l |c_f(P_l)| ≤ 1` whenever `0 ≤ τ_l ≤ 2`. -/
theorem sum_mul_norm_gridCoeff_trigP_le {f : ZMod (p ^ n - 1)} (hf0 : f ≠ 0)
    (hf : ∀ g : ZMod n, f ≠ (p : ZMod (p ^ n - 1)) ^ g.val ∧
      f ≠ -(p : ZMod (p ^ n - 1)) ^ g.val)
    (τ : ZMod n → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 2) :
    ∑ l, τ l * ‖gridCoeff p n f (W.trigP l)‖ ≤ 1 := by
  have hp := W.eleven_le
  -- the linear terms vanish
  have hlin : ∀ l, gridCoeff p n f (W.phi l) = 0 := by
    intro l
    rw [gridCoeff_phi]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right]
    intro hev
    obtain ⟨g, b⟩ := x
    rw [evalAtP_unitMono] at hev
    cases b
    · apply (hf g).1
      simp only [boolSign] at hev
      push_cast at hev
      linear_combination hev
    · apply (hf g).2
      simp only [boolSign] at hev
      push_cast at hev
      linear_combination hev
  -- the solutions of `(±X^a ± X^b)(p) = -f`
  classical
  set Sol := (Finset.univ : Finset ((ZMod n × Bool) × (ZMod n × Bool))).filter
    (fun xy => evalAtP p n (unitMono xy.1 + unitMono xy.2) = -f) with hSol
  have hP : ∀ l, gridCoeff p n f (W.trigP l) =
      ∑ xy ∈ Sol, W.phiCoeff l xy.1 * W.phiCoeff l xy.2 := by
    intro l
    rw [trigP_eq, gridCoeff_add, gridCoeff_add, gridCoeff_add, gridCoeff_one, ite_eq_right hf0,
      hlin, gridCoeff_phi_mul_phi, hSol, Finset.sum_filter]
    simp only [zero_add]
    exact (Fintype.sum_prod_type' (fun x y => if evalAtP p n (unitMono x + unitMono y) = -f then
      W.phiCoeff l x * W.phiCoeff l y else 0)).symm
  have hcard : Sol.card ≤ 2 := by
    rcases Sol.eq_empty_or_nonempty with h | ⟨xy₀, hxy₀⟩
    · rw [h]; simp
    · have hsub : Sol ⊆ {xy₀, (xy₀.2, xy₀.1)} := by
        intro xy hxy
        simp only [hSol, Finset.mem_filter, Finset.mem_univ, true_and] at hxy hxy₀
        have hl2 : ∀ x y : ZMod n × Bool, l1Norm (unitMono x + unitMono y) ≤ 4 := by
          intro x y
          have := l1Norm_add_le (unitMono x) (unitMono y)
          rw [l1Norm_unitMono, l1Norm_unitMono] at this
          omega
        have heq := eq_of_evalAtP_eq_of_l1Norm_le_four hp (hl2 xy₀.1 xy₀.2) (hl2 xy.1 xy.2)
          (hxy₀.trans hxy.symm)
        have hne : unitMono xy₀.1 + unitMono xy₀.2 ≠ 0 := by
          intro h0
          rw [h0, evalAtP_zero] at hxy₀
          exact hf0 (neg_eq_zero.mp hxy₀.symm)
        rcases unitMono_pair_eq_or_swap heq hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Prod.ext_iff, h1, h2]
        · simp [Prod.ext_iff, h1, h2]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  -- Cauchy–Schwarz for the shifted weights
  have hcs : ∀ a b : ZMod n, ∑ l, |W.beta (a + l)| * |W.beta (b + l)| ≤ 1 := by
    intro a b
    have hsq : ∀ c : ZMod n, ∑ l, |W.beta (c + l)| ^ 2 = 1 := by
      intro c
      simp_rw [sq_abs]
      rw [show (∑ l, W.beta (c + l) ^ 2) = ∑ l, W.beta l ^ 2 from
        Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun _ => rfl)]
      exact W.sum_beta_sq
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => |W.beta (a + l)|)
      (fun l => |W.beta (b + l)|)
    rw [hsq a, hsq b, one_mul] at h
    have h0 : 0 ≤ ∑ l, |W.beta (a + l)| * |W.beta (b + l)| :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  calc ∑ l, τ l * ‖gridCoeff p n f (W.trigP l)‖
      ≤ ∑ l, 2 * ∑ xy ∈ Sol, |W.beta (xy.1.1 + l)| / 2 * (|W.beta (xy.2.1 + l)| / 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [hP l]
        refine mul_le_mul (hτ l).2 ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
          (by norm_num)
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [norm_mul, norm_phiCoeff, norm_phiCoeff]
    _ = (1 / 2) * ∑ xy ∈ Sol, ∑ l, |W.beta (xy.1.1 + l)| * |W.beta (xy.2.1 + l)| := by
        simp_rw [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun l _ => by ring
    _ ≤ (1 / 2) * ∑ _xy ∈ Sol, (1 : ℝ) := by
        gcongr with xy _
        exact hcs _ _
    _ ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have : (Sol.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        linarith

end FourierWeights

end DembowskiOstrom
