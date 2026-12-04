module

public import DembowskiOstrom.Fourier.Weights
public import DembowskiOstrom.Fourier.TrigIntegral

@[expose] public section

/-!
# Second-order coefficients of the products `P_l P_{l'}`

Write-up: `fourier.tex`, Section "The multiplier and the weights", `lem:secondorder`.
The proof uses `lem:trig`(c), the integral formula for coefficients, `lem:sixth` and
`L^2`/`L^4`/`L^6` norms on `𝕋_n` (Cauchy–Schwarz).
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly MeasureTheory

variable {p n : ℕ}

/-! ### Sums over two-element subsets -/

/-- `∑_{{x,y} ⊆ s} a_x a_y (b_x + b_y) ≤ (∑_x a_x b_x)(∑_y a_y)` for nonnegative `a`, `b`. -/
theorem sum_powersetCard_two_prod_mul_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ J ∈ s.powersetCard 2, (∏ y ∈ J, a y) * (∑ x ∈ J, b x) ≤
      (∑ x ∈ s, a x * b x) * (∑ y ∈ s, a y) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | insert z s hz ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.powersetCard_succ_insert hz, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [Finset.powersetCard_one, Finset.sum_map]
        have hnew : ∑ y ∈ s, (∏ x ∈ insert z ({y} : Finset ι), a x) *
            (∑ x ∈ insert z ({y} : Finset ι), b x) =
            a z * b z * ∑ y ∈ s, a y + a z * ∑ y ∈ s, a y * b y := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hzy : z ∉ ({y} : Finset ι) := by
            simp only [Finset.mem_singleton]
            rintro rfl
            exact hz hy
          rw [Finset.prod_insert hzy, Finset.sum_insert hzy, Finset.prod_singleton,
            Finset.sum_singleton]
          ring
        simp only [Function.Embedding.coeFn_mk]
        rw [hnew, Finset.sum_insert hz, Finset.sum_insert hz]
        have h1 : 0 ≤ ∑ y ∈ s, a y := Finset.sum_nonneg fun y _ => ha y
        have h2 : 0 ≤ ∑ y ∈ s, a y * b y := Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (hb y)
        have h3 := mul_nonneg (mul_nonneg (ha z) (ha z)) (hb z)
        nlinarith [ih]
      · intro J hJ J' hJ' h
        have h1 : z ∉ J := fun h' => hz ((Finset.mem_powersetCard.mp hJ).1 h')
        have h2 : z ∉ J' := fun h' => hz ((Finset.mem_powersetCard.mp hJ').1 h')
        have := congrArg (fun t => t.erase z) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro J hJ hJ'
      obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hJ'
      exact hz ((Finset.mem_powersetCard.mp hJ).1 (Finset.mem_insert_self z K))

/-! ### Trigonometric polynomials avoiding a coordinate -/

/-- All exponents `V` of `P` have `V_a = 0`, i.e. `P` does not depend on `u_a`. -/
def TrigPoly.AvoidsCoord (a : ZMod n) (P : TrigPoly n) : Prop :=
  ∀ V ∈ P.coeff.support, V.coeff a = 0

namespace TrigPoly

theorem avoidsCoord_zero (a : ZMod n) : AvoidsCoord a (0 : TrigPoly n) := by
  intro V hV
  simp at hV

theorem avoidsCoord_one (a : ZMod n) : AvoidsCoord a (1 : TrigPoly n) := by
  intro V hV
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hV
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hV)]
  simp

theorem AvoidsCoord.add {a : ZMod n} {P Q : TrigPoly n} (hP : AvoidsCoord a P)
    (hQ : AvoidsCoord a Q) : AvoidsCoord a (P + Q) := by
  classical
  intro V hV
  rw [AddMonoidAlgebra.coeff_add] at hV
  rcases Finset.mem_union.mp (Finsupp.support_add hV) with h | h
  · exact hP V h
  · exact hQ V h

theorem AvoidsCoord.mul {a : ZMod n} {P Q : TrigPoly n} (hP : AvoidsCoord a P)
    (hQ : AvoidsCoord a Q) : AvoidsCoord a (P * Q) := by
  intro V hV
  obtain ⟨V₁, h₁, V₂, h₂, rfl⟩ := mem_support_mul hV
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP V₁ h₁, hQ V₂ h₂, add_zero]

theorem AvoidsCoord.smul {a : ZMod n} {P : TrigPoly n} (hP : AvoidsCoord a P) (c : ℂ) :
    AvoidsCoord a (c • P) := by
  intro V hV
  rw [AddMonoidAlgebra.coeff_smul] at hV
  exact hP V (Finsupp.support_smul hV)

theorem AvoidsCoord.pow {a : ZMod n} {P : TrigPoly n} (hP : AvoidsCoord a P) (j : ℕ) :
    AvoidsCoord a (P ^ j) := by
  induction j with
  | zero => simpa using avoidsCoord_one a
  | succ j ih => rw [pow_succ]; exact ih.mul hP

theorem avoidsCoord_finset_sum {a : ZMod n} {ι : Type*} (s : Finset ι) (f : ι → TrigPoly n)
    (h : ∀ i ∈ s, AvoidsCoord a (f i)) : AvoidsCoord a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using avoidsCoord_zero a
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem avoidsCoord_sinPoly {a g : ZMod n} (hga : g ≠ a) : AvoidsCoord a (sinPoly g) := by
  classical
  intro V hV
  rw [sinPoly, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single] at hV
  rcases Finset.mem_union.mp (Finsupp.support_add hV) with h | h <;>
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
    simp [monomial, AddMonoidAlgebra.coeff_single, hga]

/-- If `P` avoids the coordinate `a` and `W_a ≠ 0`, then `P̂(W) = 0`. -/
theorem AvoidsCoord.coeff_eq_zero {a : ZMod n} {P : TrigPoly n} (hP : AvoidsCoord a P)
    {W : CyclicPoly n} (hW : W.coeff a ≠ 0) : P.coeff W = 0 := by
  by_contra h
  exact hW (hP W (Finsupp.mem_support_iff.mpr h))

/-- The function `u ↦ P(u)` is continuous. -/
theorem continuous_eval [NeZero n] (P : TrigPoly n) : Continuous P.eval := by
  have : P.eval = fun u => ∑ W ∈ P.coeff.support, P.coeff W * circleExp (dotT W u) := by
    funext u; rfl
  rw [this]
  exact continuous_finsetSum _ fun W _ =>
    continuous_const.mul (continuous_circleExp.comp (continuous_dotT W))

end TrigPoly

/-! ### Elementary moment inequalities -/

/-- `𝕋_n` has total mass `1`. -/
theorem volume_real_univ_torus [NeZero n] : (volume : Measure (Torus n)).real Set.univ = 1 := by
  rw [measureReal_def, show (volume : Measure (Torus n)) = Measure.pi fun _ => volume from rfl,
    Measure.pi_univ]
  simp

/-- **A moment inequality** (write-up: proof of `lem:secondorder`, replacing Hölder):
if `∫ x⁶ ≤ C₂` and `∫ y⁶ ≤ C₂`, then `∫ |x| y² ≤ √C₂`. -/
theorem integral_abs_mul_sq_le [NeZero n] {x y : Torus n → ℝ} (hx : Continuous x)
    (hy : Continuous y) (hx6 : ∫ u, x u ^ 6 ≤ fourierC₂) (hy6 : ∫ u, y u ^ 6 ≤ fourierC₂) :
    ∫ u, |x u| * y u ^ 2 ≤ Real.sqrt fourierC₂ := by
  have hC : 0 < fourierC₂ := by unfold fourierC₂; positivity
  set s := Real.sqrt fourierC₂ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hC
  have hss : s ^ 2 = fourierC₂ := Real.sq_sqrt hC.le
  have hpt : ∀ u, |x u| * y u ^ 2 ≤ (x u ^ 6 + 2 * y u ^ 6 + 3 * s ^ 2) / (6 * s) := by
    intro u
    rw [le_div_iff₀ (by positivity)]
    set X := |x u|
    set Y := |y u|
    have hX : 0 ≤ X := abs_nonneg _
    have hY : 0 ≤ Y := abs_nonneg _
    have hx6' : x u ^ 6 = X ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, ← sq_abs]
    have hy6' : y u ^ 6 = Y ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, ← sq_abs]
    have hy2 : y u ^ 2 = Y ^ 2 := (sq_abs _).symm
    rw [hx6', hy6', hy2]
    have amgm : 3 * (X * Y ^ 2) ≤ X ^ 3 + 2 * Y ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (X - Y)) (add_nonneg hX (mul_nonneg zero_le_two hY))]
    nlinarith [sq_nonneg (X ^ 3 - s), sq_nonneg (Y ^ 3 - s)]
  have hcont : Continuous fun u => (x u ^ 6 + 2 * y u ^ 6 + 3 * s ^ 2) / (6 * s) := by
    fun_prop
  calc ∫ u, |x u| * y u ^ 2 ≤ ∫ u, (x u ^ 6 + 2 * y u ^ 6 + 3 * s ^ 2) / (6 * s) :=
        integral_mono (integrable_of_continuous_torus (by fun_prop))
          (integrable_of_continuous_torus hcont) hpt
    _ = ((∫ u, x u ^ 6) + 2 * (∫ u, y u ^ 6) + 3 * s ^ 2) / (6 * s) := by
        rw [integral_div, integral_add, integral_add, integral_const_mul, integral_const,
          volume_real_univ_torus, one_smul]
        · exact integrable_of_continuous_torus (by fun_prop)
        · exact integrable_of_continuous_torus (by fun_prop)
        · exact integrable_of_continuous_torus (by fun_prop)
        · exact integrable_const _
    _ ≤ (fourierC₂ + 2 * fourierC₂ + 3 * s ^ 2) / (6 * s) := by gcongr
    _ = s := by
        rw [div_eq_iff (by positivity)]
        linear_combination (-3 : ℝ) * hss

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- The constant `C₄ = 4 √C₂` of `lem:secondorder`. -/
noncomputable def _root_.DembowskiOstrom.fourierC₄ : ℝ := 4 * Real.sqrt fourierC₂

/-- The weights of `φ_l` with the coordinate `a` removed. -/
noncomputable def betaDrop (a l g : ZMod n) : ℝ := if g = a then 0 else W.beta (g + l)

/-- `φ'_l = φ_l - β_{a+l} sin(2π u_a)` (write-up: proof of `lem:secondorder`). -/
noncomputable def phiDrop (a l : ZMod n) : TrigPoly n :=
  ∑ g, ((W.betaDrop a l g : ℝ) : ℂ) • sinPoly g

theorem eval_phiDrop (a l : ZMod n) (u : Torus n) :
    (W.phiDrop a l).eval u = ((∑ g, W.betaDrop a l g * sinT (u g) : ℝ) : ℂ) := by
  rw [phiDrop, eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [eval_smul, eval_sinPoly]

theorem sum_betaDrop_sq_le (a l : ZMod n) : ∑ g, W.betaDrop a l g ^ 2 ≤ 1 := by
  calc ∑ g, W.betaDrop a l g ^ 2 ≤ ∑ g, W.beta (g + l) ^ 2 := by
        refine Finset.sum_le_sum fun g _ => ?_
        unfold betaDrop
        split_ifs
        · simp [sq_nonneg]
        · exact le_rfl
    _ = 1 := by rw [W.sum_shift l (fun t => t ^ 2), W.sum_beta_sq]

theorem sum_beta_shift_sq_le (l : ZMod n) : ∑ g, W.beta (g + l) ^ 2 ≤ 1 := by
  rw [W.sum_shift l (fun t => t ^ 2), W.sum_beta_sq]

/-- `φ_l(u) - φ'_l(u) = β_{a+l} sin(2π u_a)`. -/
theorem sum_sub_sum_betaDrop (a l : ZMod n) (u : Torus n) :
    ∑ g, W.beta (g + l) * sinT (u g) - ∑ g, W.betaDrop a l g * sinT (u g) =
      W.beta (a + l) * sinT (u a) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp [betaDrop]
  · intro g _ hg
    simp [betaDrop, hg]
  · simp

theorem avoidsCoord_one_add_phiDrop_sq (a l : ZMod n) :
    AvoidsCoord a ((1 + W.phiDrop a l) ^ 2) := by
  refine ((avoidsCoord_one a).add ?_).pow 2
  refine avoidsCoord_finset_sum _ _ fun g _ => ?_
  by_cases hg : g = a
  · simp [betaDrop, hg, avoidsCoord_zero]
  · exact (avoidsCoord_sinPoly hg).smul _

/-- **The bound for one pair** (write-up: proof of `lem:secondorder`): if `W_a ≠ 0`, then
`|(P_l P_{l'})^(W)| ≤ 2√C₂ (|β_{a+l}| + |β_{a+l'}|)`. -/
theorem norm_coeff_trigP_mul_le {a : ZMod n} {V : CyclicPoly n} (hVa : V.coeff a ≠ 0)
    (l l' : ZMod n) :
    ‖(W.trigP l * W.trigP l').coeff V‖ ≤
      2 * Real.sqrt fourierC₂ * (|W.beta (a + l)| + |W.beta (a + l')|) := by
  set φ : Torus n → ℝ := fun u => ∑ g, W.beta (g + l) * sinT (u g) with hφ
  set φ' : Torus n → ℝ := fun u => ∑ g, W.betaDrop a l g * sinT (u g) with hφ'
  set ψ : Torus n → ℝ := fun u => ∑ g, W.beta (g + l') * sinT (u g) with hψ
  set ψ' : Torus n → ℝ := fun u => ∑ g, W.betaDrop a l' g * sinT (u g) with hψ'
  have cφ : Continuous φ := continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_sinT.comp (continuous_apply g))
  have cφ' : Continuous φ' := continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_sinT.comp (continuous_apply g))
  have cψ : Continuous ψ := continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_sinT.comp (continuous_apply g))
  have cψ' : Continuous ψ' := continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_sinT.comp (continuous_apply g))
  have i6 : ∀ (r : ZMod n → ℝ), ∑ g, r g ^ 2 ≤ 1 →
      ∫ u : Torus n, (1 + ∑ g, r g * sinT (u g)) ^ 6 ≤ fourierC₂ :=
    fun r hr => integral_one_add_sum_sinT_pow_six_le r hr
  have iφ := i6 _ (W.sum_beta_shift_sq_le l)
  have iφ' := i6 _ (W.sum_betaDrop_sq_le a l)
  have iψ := i6 _ (W.sum_beta_shift_sq_le l')
  have iψ' := i6 _ (W.sum_betaDrop_sq_le a l')
  -- the polynomial without the coordinate `a`
  set P' := (1 + W.phiDrop a l) ^ 2 * (1 + W.phiDrop a l') ^ 2 with hP'
  have hP'0 : P'.coeff V = 0 :=
    ((W.avoidsCoord_one_add_phiDrop_sq a l).mul
      (W.avoidsCoord_one_add_phiDrop_sq a l')).coeff_eq_zero hVa
  have hevalP : ∀ u, (W.trigP l * W.trigP l').eval u =
      (((1 + φ u) ^ 2 * (1 + ψ u) ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [eval_mul, eval_trigP, eval_trigP]
    simp only [hφ, hψ]
    push_cast
    ring
  have hevalP' : ∀ u, P'.eval u = (((1 + φ' u) ^ 2 * (1 + ψ' u) ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [hP', eval_mul, sq, sq, eval_mul, eval_mul, eval_add, eval_one, eval_add, eval_one,
      eval_phiDrop, eval_phiDrop]
    simp only [hφ', hψ']
    push_cast
    ring
  -- the coefficient as an integral
  set D : Torus n → ℝ := fun u => (1 + φ u) ^ 2 * (1 + ψ u) ^ 2 -
    (1 + φ' u) ^ 2 * (1 + ψ' u) ^ 2 with hD
  have hcoeff : (W.trigP l * W.trigP l').coeff V =
      ∫ u : Torus n, ((D u : ℝ) : ℂ) * circleExp (-dotT V u) := by
    have h1 := integral_eval_mul_circleExp_neg (W.trigP l * W.trigP l') V
    have h2 := integral_eval_mul_circleExp_neg P' V
    rw [hP'0] at h2
    have hi : ∀ Q : TrigPoly n, Integrable fun u => Q.eval u * circleExp (-dotT V u) :=
      fun Q => integrable_of_continuous_torus ((continuous_eval Q).mul
        (continuous_circleExp.comp (continuous_dotT V).neg))
    rw [← h1, ← sub_zero (∫ u, _ * _), ← h2, ← integral_sub (hi _) (hi _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [hevalP, hevalP', hD]
    push_cast
    ring
  rw [hcoeff]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul, norm_circleExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- the pointwise bound
  have hdiff : ∀ (x x' : ℝ) (b s : ℝ), x - x' = b * s → |s| ≤ 1 →
      |(1 + x) ^ 2 - (1 + x') ^ 2| ≤ |b| * (|1 + x| + |1 + x'|) := by
    intro x x' b s h hs
    have e : (1 + x) ^ 2 - (1 + x') ^ 2 = (x - x') * ((1 + x) + (1 + x')) := by ring
    rw [e, h, abs_mul, abs_mul]
    calc |b| * |s| * |1 + x + (1 + x')| ≤ |b| * 1 * (|1 + x| + |1 + x'|) := by
          gcongr
          exact abs_add_le _ _
      _ = _ := by ring
  have hpt : ∀ u, |D u| ≤ |W.beta (a + l)| * (|1 + φ u| * (1 + ψ u) ^ 2 +
      |1 + φ' u| * (1 + ψ u) ^ 2) + |W.beta (a + l')| * (|1 + ψ u| * (1 + φ' u) ^ 2 +
      |1 + ψ' u| * (1 + φ' u) ^ 2) := by
    intro u
    have h1 := hdiff (φ u) (φ' u) (W.beta (a + l)) (sinT (u a))
      (W.sum_sub_sum_betaDrop a l u) (abs_sinT_le_one _)
    have h2 := hdiff (ψ u) (ψ' u) (W.beta (a + l')) (sinT (u a))
      (W.sum_sub_sum_betaDrop a l' u) (abs_sinT_le_one _)
    have e : D u = ((1 + φ u) ^ 2 - (1 + φ' u) ^ 2) * (1 + ψ u) ^ 2 +
        (1 + φ' u) ^ 2 * ((1 + ψ u) ^ 2 - (1 + ψ' u) ^ 2) := by
      simp only [hD]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (1 + ψ u)),
      abs_of_nonneg (sq_nonneg (1 + φ' u))]
    have hq := sq_nonneg (1 + ψ u)
    have hq' := sq_nonneg (1 + φ' u)
    calc |(1 + φ u) ^ 2 - (1 + φ' u) ^ 2| * (1 + ψ u) ^ 2 +
          (1 + φ' u) ^ 2 * |(1 + ψ u) ^ 2 - (1 + ψ' u) ^ 2|
        ≤ |W.beta (a + l)| * (|1 + φ u| + |1 + φ' u|) * (1 + ψ u) ^ 2 +
          (1 + φ' u) ^ 2 * (|W.beta (a + l')| * (|1 + ψ u| + |1 + ψ' u|)) := by
          gcongr
      _ = _ := by ring
  have c1 : Continuous fun u => 1 + φ u := continuous_const.add cφ
  have c1' : Continuous fun u => 1 + φ' u := continuous_const.add cφ'
  have d1 : Continuous fun u => 1 + ψ u := continuous_const.add cψ
  have d1' : Continuous fun u => 1 + ψ' u := continuous_const.add cψ'
  have k1 := integral_abs_mul_sq_le c1 d1 iφ iψ
  have k2 := integral_abs_mul_sq_le c1' d1 iφ' iψ
  have k3 := integral_abs_mul_sq_le d1 c1' iψ iφ'
  have k4 := integral_abs_mul_sq_le d1' c1' iψ' iφ'
  have int : ∀ (x y : Torus n → ℝ), Continuous x → Continuous y →
      Integrable fun u => |x u| * y u ^ 2 :=
    fun x y hx hy => integrable_of_continuous_torus (by fun_prop)
  calc ∫ u, |D u| ≤ ∫ u, (|W.beta (a + l)| * (|1 + φ u| * (1 + ψ u) ^ 2 +
        |1 + φ' u| * (1 + ψ u) ^ 2) + |W.beta (a + l')| * (|1 + ψ u| * (1 + φ' u) ^ 2 +
        |1 + ψ' u| * (1 + φ' u) ^ 2)) := by
        refine integral_mono (integrable_of_continuous_torus ?_)
          (integrable_of_continuous_torus ?_) hpt
        · have : Continuous D := by simp only [hD]; fun_prop
          exact this.abs
        · fun_prop
    _ = |W.beta (a + l)| * ((∫ u, |1 + φ u| * (1 + ψ u) ^ 2) +
          ∫ u, |1 + φ' u| * (1 + ψ u) ^ 2) + |W.beta (a + l')| *
          ((∫ u, |1 + ψ u| * (1 + φ' u) ^ 2) + ∫ u, |1 + ψ' u| * (1 + φ' u) ^ 2) := by
        rw [integral_add, integral_const_mul, integral_const_mul, integral_add, integral_add]
        all_goals first
          | exact int _ _ (by fun_prop) (by fun_prop)
          | exact ((int _ _ (by fun_prop) (by fun_prop)).add
              (int _ _ (by fun_prop) (by fun_prop))).const_mul _
    _ ≤ |W.beta (a + l)| * (Real.sqrt fourierC₂ + Real.sqrt fourierC₂) +
          |W.beta (a + l')| * (Real.sqrt fourierC₂ + Real.sqrt fourierC₂) := by
        gcongr
    _ = 2 * Real.sqrt fourierC₂ * (|W.beta (a + l)| + |W.beta (a + l')|) := by ring

/-- **Second-order coefficients** (write-up: `lem:secondorder`).  For `f ≠ 0` and
`0 ≤ τ_l ≤ 2`: `∑_{{l,l'}} τ_l τ_{l'} |c_f(P_l P_{l'})| ≤ C₄ (∑_l τ_l)^{3/2}`. -/
theorem sum_pairs_norm_gridCoeff_le {f : ZMod (p ^ n - 1)} (hf0 : f ≠ 0)
    (τ : ZMod n → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 2) :
    ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
        (∏ l ∈ J, τ l) * ‖gridCoeff p n f (∏ l ∈ J, W.trigP l)‖ ≤
      fourierC₄ * (∑ l, τ l) ^ ((3 : ℝ) / 2) := by
  have hp := W.eleven_le
  have hC : 0 < fourierC₂ := by unfold fourierC₂; positivity
  have hτs : 0 ≤ ∑ l, τ l := Finset.sum_nonneg fun l _ => (hτ l).1
  have hRHS : 0 ≤ fourierC₄ * (∑ l, τ l) ^ ((3 : ℝ) / 2) := by
    unfold fourierC₄; positivity
  have hdeg : ∀ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
      (∏ l ∈ J, W.trigP l).deg ≤ 4 := by
    intro J hJ
    obtain ⟨l, l', hll', rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
    rw [Finset.prod_pair hll']
    exact (deg_mul_le _ _).trans (by
      have := (W.deg_norm1_one_add_phi_pow l 2).1
      have := (W.deg_norm1_one_add_phi_pow l' 2).1
      unfold trigP
      omega)
  by_cases hex : ∃ V : CyclicPoly n, l1Norm V ≤ 4 ∧ evalAtP p n V = -f
  · obtain ⟨V, hV4, hVf⟩ := hex
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [evalAtP_zero] at hVf
      exact hf0 (neg_eq_zero.mp hVf.symm)
    obtain ⟨a, ha⟩ : ∃ a, V.coeff a ≠ 0 := by
      by_contra h
      push Not at h
      exact hV0 (AddMonoidAlgebra.ext (Finsupp.ext fun a => by simp [h a]))
    have hpair : ∀ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
        (∏ l ∈ J, τ l) * ‖gridCoeff p n f (∏ l ∈ J, W.trigP l)‖ ≤
          2 * Real.sqrt fourierC₂ * ((∏ l ∈ J, τ l) * ∑ x ∈ J, |W.beta (a + x)|) := by
      intro J hJ
      have hc := (gridCoeff_eq_coeff_of_deg_le_four hp (hdeg J hJ) hf0 hV4 hVf).2
      rw [hc]
      obtain ⟨l, l', hll', rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
      rw [Finset.prod_pair hll', Finset.prod_pair hll', Finset.sum_pair hll']
      have := W.norm_coeff_trigP_mul_le ha l l'
      have hτ0 : 0 ≤ τ l * τ l' := mul_nonneg (hτ l).1 (hτ l').1
      calc τ l * τ l' * ‖(W.trigP l * W.trigP l').coeff V‖
          ≤ τ l * τ l' * (2 * Real.sqrt fourierC₂ * (|W.beta (a + l)| + |W.beta (a + l')|)) :=
            mul_le_mul_of_nonneg_left this hτ0
        _ = _ := by ring
    have hsum := sum_powersetCard_two_prod_mul_sum_le (Finset.univ : Finset (ZMod n)) τ
      (fun x => |W.beta (a + x)|) (fun i => (hτ i).1) (fun i => abs_nonneg _)
    -- Cauchy–Schwarz: `∑ τ_x |β_{a+x}| ≤ (∑ τ²)^{1/2} ≤ (2 ∑ τ)^{1/2}`
    have hcs : ∑ x, τ x * |W.beta (a + x)| ≤ Real.sqrt (2 * ∑ l, τ l) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ τ (fun x => |W.beta (a + x)|)
      have h2 : ∑ x, |W.beta (a + x)| ^ 2 = 1 := by
        simp_rw [sq_abs]
        rw [show (∑ x, W.beta (a + x) ^ 2) = ∑ x, W.beta x ^ 2 from
          Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)]
        exact W.sum_beta_sq
      have h3 : ∑ x, τ x ^ 2 ≤ 2 * ∑ l, τ l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => by nlinarith [(hτ x).1, (hτ x).2]
      rw [h2, mul_one] at h1
      exact Real.le_sqrt_of_sq_le (h1.trans h3)
    have h32 : (∑ l, τ l) ^ ((3 : ℝ) / 2) = (∑ l, τ l) * Real.sqrt (∑ l, τ l) := by
      rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num]
      rcases hτs.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), zero_mul]
      · rw [Real.rpow_add hpos, Real.rpow_one]
    calc ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
          (∏ l ∈ J, τ l) * ‖gridCoeff p n f (∏ l ∈ J, W.trigP l)‖
        ≤ ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
          2 * Real.sqrt fourierC₂ * ((∏ l ∈ J, τ l) * ∑ x ∈ J, |W.beta (a + x)|) :=
          Finset.sum_le_sum hpair
      _ = 2 * Real.sqrt fourierC₂ * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
          (∏ l ∈ J, τ l) * ∑ x ∈ J, |W.beta (a + x)| := by rw [Finset.mul_sum]
      _ ≤ 2 * Real.sqrt fourierC₂ * ((∑ x, τ x * |W.beta (a + x)|) * ∑ l, τ l) := by
          gcongr
      _ ≤ 2 * Real.sqrt fourierC₂ * (Real.sqrt (2 * ∑ l, τ l) * ∑ l, τ l) := by
          gcongr
      _ = 2 * Real.sqrt 2 * Real.sqrt fourierC₂ * ((∑ l, τ l) * Real.sqrt (∑ l, τ l)) := by
          rw [Real.sqrt_mul (by norm_num)]
          ring
      _ ≤ 4 * Real.sqrt fourierC₂ * ((∑ l, τ l) * Real.sqrt (∑ l, τ l)) := by
          have h2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h0 : 0 ≤ Real.sqrt fourierC₂ * ((∑ l, τ l) * Real.sqrt (∑ l, τ l)) := by
            positivity
          nlinarith
      _ = fourierC₄ * (∑ l, τ l) ^ ((3 : ℝ) / 2) := by
          rw [h32, fourierC₄]
  · push Not at hex
    rw [Finset.sum_eq_zero fun J hJ => by
      rw [gridCoeff_eq_zero_of_deg_le_four (hdeg J hJ) hex, norm_zero, mul_zero]]
    exact hRHS

end FourierWeights

end DembowskiOstrom
