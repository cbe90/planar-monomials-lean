module

public import DembowskiOstrom.Fourier.ThreeLemmas

@[expose] public section

/-!
# Trigonometric polynomials in several variables

Write-up: `fourier.tex`, Section "Trigonometric polynomials in several variables"
(`def:trigpol`, `eq:trigproduct`, `eq:charvalue`, `lem:trig`); integrals over `𝕋_n` and
`lem:sixth` are in `Fourier/TrigIntegral.lean`.  Also the one-variable trigonometric
polynomials of `def:onevariable` (`primefactors.tex`): `oneVarEval`, `TrigPoly.ofOneVar`.


Modelling choices.

* `𝕋_n = (ℝ/ℤ)^{ℤ/nℤ}` is `Torus n`; integrals over `𝕋_n` are taken with respect to
  `volume` (the product of the Haar probability measures of `UnitAddCircle`).
* `W · u = ∑_a W_a u_a ∈ ℝ/ℤ` is `dotT W u`.
* A trigonometric polynomial is represented by its family of coefficients
  `P̂ : ℛ_n →₀ ℂ`, i.e. as an element of the group algebra
  `TrigPoly n = ℂ[ℛ_n] = AddMonoidAlgebra ℂ (CyclicPoly n)`; the function is
  `P.eval : 𝕋_n → ℂ`, `P.eval u = ∑_W P̂(W) e(W · u)`.  The product in the group algebra
  is the pointwise product of the functions (`TrigPoly.eval_mul`).  This is equivalent to
  the write-up's definition because the coefficients are determined by the function
  (`TrigPoly.integral_eval_mul_circleExp_neg` in `Fourier/TrigIntegral.lean`).
* `deg P`, `‖P‖₁` and `c_f(P)` are `TrigPoly.deg P`, `TrigPoly.norm1 P` and
  `TrigPoly.gridCoeff p n f P`.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- The torus `𝕋_n = (ℝ/ℤ)^{ℤ/nℤ}` (write-up: `sec:trigpol`). -/
abbrev Torus (n : ℕ) := ZMod n → UnitAddCircle

/-- `W · u = ∑_a W_a u_a ∈ ℝ/ℤ` for `W ∈ ℛ_n` and `u ∈ 𝕋_n` (write-up: `sec:trigpol`). -/
noncomputable def dotT [NeZero n] (W : CyclicPoly n) (u : Torus n) : UnitAddCircle :=
  ∑ a : ZMod n, W.coeff a • u a

/-- Trigonometric polynomials on `𝕋_n` (write-up: `def:trigpol`), represented by their
coefficients `P̂(W)`, `W ∈ ℛ_n`: the group algebra `ℂ[ℛ_n]`. -/
abbrev TrigPoly (n : ℕ) := AddMonoidAlgebra ℂ (CyclicPoly n)

/-! ### The pairing `W · u` -/

/-- `0 · u = 0`. -/
theorem dotT_zero [NeZero n] (u : Torus n) : dotT (0 : CyclicPoly n) u = 0 := by
  simp [dotT]

/-- `(W + W') · u = W · u + W' · u`. -/
theorem dotT_add [NeZero n] (W W' : CyclicPoly n) (u : Torus n) :
    dotT (W + W') u = dotT W u + dotT W' u := by
  simp [dotT, AddMonoidAlgebra.coeff_add, add_smul, Finset.sum_add_distrib]

/-- `(c X^g) · u = c u_g`. -/
theorem dotT_monomial [NeZero n] (g : ZMod n) (c : ℤ) (u : Torus n) :
    dotT (monomial g c) u = c • u g := by
  simp only [dotT, monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- `e(ξ) = 1` iff `ξ = 0`. -/
theorem circleExp_eq_one_iff (ξ : UnitAddCircle) : circleExp ξ = 1 ↔ ξ = 0 := by
  constructor
  · intro h
    have : AddCircle.toCircle ξ = AddCircle.toCircle (0 : UnitAddCircle) := by
      ext
      simpa [circleExp] using h
    exact AddCircle.injective_toCircle one_ne_zero this
  · rintro rfl
    exact circleExp_zero

/-- **Orthogonality of the characters of `ℤ/Nℤ`**:
`∑_{z ∈ ℤ/Nℤ} e(az/N) = N` if `a = 0`, and `0` otherwise. -/
theorem sum_circleExp_divN_mul [NeZero n] [NeZero (p ^ n - 1)] (hp : 2 ≤ p)
    (a : ZMod (p ^ n - 1)) :
    ∑ z : ZMod (p ^ n - 1), circleExp (divN p n (a * z)) =
      if a = 0 then ((p ^ n - 1 : ℕ) : ℂ) else 0 := by
  have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero hp
  split_ifs with ha
  · subst ha
    simp [divN, circleExp_zero, ZMod.card]
  · set χ := fun z : ZMod (p ^ n - 1) => circleExp (divN p n (a * z)) with hχ
    have hmul : ∀ z, χ (z + 1) = χ z * χ 1 := by
      intro z
      simp only [χ]
      rw [mul_add, divN_add hp, circleExp_add]
    have hshift : ∑ z, χ (z + 1) = ∑ z, χ z :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    have h1 : χ 1 ≠ 1 := by
      simp only [χ, mul_one]
      rw [Ne, circleExp_eq_one_iff]
      intro h0
      have hfr := congrArg frac h0
      rw [frac_zero, divN, frac_coe] at hfr
      have hN' : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hN
      have hlt : (a.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hN']
        exact_mod_cast ZMod.val_lt a
      rw [Int.fract_eq_self.mpr ⟨by positivity, hlt⟩] at hfr
      have : (a.val : ℝ) = 0 := by
        rcases div_eq_zero_iff.mp hfr with h | h
        · exact h
        · exact absurd h hN'.ne'
      exact ha ((ZMod.val_eq_zero a).mp (by exact_mod_cast this))
    have : (∑ z, χ z) * (χ 1 - 1) = 0 := by
      rw [mul_sub, mul_one, Finset.sum_mul, ← hshift]
      simp only [hmul, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) h1

namespace TrigPoly

/-- The function `u ↦ P(u) = ∑_W P̂(W) e(W · u)` on `𝕋_n` (write-up: `def:trigpol`). -/
noncomputable def eval [NeZero n] (P : TrigPoly n) (u : Torus n) : ℂ :=
  P.coeff.sum fun W c => c * circleExp (dotT W u)

/-- The degree: the largest `‖W‖₁` with `P̂(W) ≠ 0`, and `0` for `P = 0`
(write-up: `def:trigpol`). -/
noncomputable def deg (P : TrigPoly n) : ℕ :=
  P.coeff.support.sup l1Norm

/-- The norm `‖P‖₁ = ∑_W |P̂(W)|` (write-up: `def:trigpol`). -/
noncomputable def norm1 (P : TrigPoly n) : ℝ :=
  P.coeff.sum fun _ c => ‖c‖

/-- `c_f(P) = ∑_{W(p) = -f} P̂(W)` for `f ∈ ℤ/Nℤ` (write-up: `def:trigpol`). -/
noncomputable def gridCoeff (p n : ℕ) (f : ZMod (p ^ n - 1)) (P : TrigPoly n) : ℂ :=
  P.coeff.sum fun W c => if evalAtP p n W = -f then c else 0

/-- The trigonometric polynomial `u ↦ sin(2π u_g) = (e(u_g) - e(-u_g))/(2i)`. -/
noncomputable def sinPoly (g : ZMod n) : TrigPoly n :=
  AddMonoidAlgebra.single (monomial g 1) (-(Complex.I / 2)) +
    AddMonoidAlgebra.single (monomial g (-1)) (Complex.I / 2)

/-! #### Basic properties -/

/-! ### Evaluation -/

/-- `0(u) = 0`. -/
theorem eval_zero [NeZero n] (u : Torus n) : (0 : TrigPoly n).eval u = 0 := by
  simp [eval]

/-- `eval` is additive. -/
theorem eval_add [NeZero n] (P P' : TrigPoly n) (u : Torus n) :
    (P + P').eval u = P.eval u + P'.eval u := by
  simp only [eval, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]

/-- The value of a monomial `c e(W · u)`. -/
theorem eval_single [NeZero n] (W : CyclicPoly n) (c : ℂ) (u : Torus n) :
    TrigPoly.eval (AddMonoidAlgebra.single W c) u = c * circleExp (dotT W u) := by
  simp [eval, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- `(c P)(u) = c P(u)`. -/
theorem eval_smul [NeZero n] (c : ℂ) (P : TrigPoly n) (u : Torus n) :
    (c • P).eval u = c * P.eval u := by
  simp only [eval, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by ring

/-- The group-algebra product is the pointwise product. -/
theorem eval_mul [NeZero n] (P P' : TrigPoly n) (u : Torus n) :
    (P * P').eval u = P.eval u * P'.eval u := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [eval_zero]
  | add x y hx hy => rw [add_mul, eval_add, eval_add, hx, hy, add_mul]
  | single W c =>
    induction P' using AddMonoidAlgebra.induction_linear with
    | zero => simp [eval_zero]
    | add x y hx hy => rw [mul_add, eval_add, eval_add, hx, hy, mul_add]
    | single W' c' =>
      rw [AddMonoidAlgebra.single_mul_single, eval_single, eval_single, eval_single,
        dotT_add, circleExp_add]
      ring

/-- `1(u) = 1`. -/
theorem eval_one [NeZero n] (u : Torus n) : (1 : TrigPoly n).eval u = 1 := by
  rw [AddMonoidAlgebra.one_def, eval_single, dotT_zero, circleExp_zero, mul_one]

/-- Evaluation commutes with finite sums. -/
theorem eval_finset_sum [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → TrigPoly n)
    (u : Torus n) : (∑ i ∈ s, f i).eval u = ∑ i ∈ s, (f i).eval u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- `sinPoly g` is the function `u ↦ sin(2π u_g)`. -/
theorem eval_sinPoly [NeZero n] (g : ZMod n) (u : Torus n) :
    (sinPoly g).eval u = (sinT (u g) : ℂ) := by
  rw [sinPoly, eval_add, eval_single, eval_single, dotT_monomial, dotT_monomial, one_smul,
    neg_one_zsmul, circleExp_neg, sinT]
  apply Complex.ext
  · simp
    ring
  · simp

/-! ### The norm `‖P‖₁` -/

/-- `‖P‖₁ = ∑_{W ∈ supp P̂} |P̂(W)|`. -/
theorem norm1_eq_sum (P : TrigPoly n) : P.norm1 = ∑ W ∈ P.coeff.support, ‖P.coeff W‖ := rfl

/-- `‖P‖₁` as a sum over any finite set containing the support. -/
theorem norm1_of_support_subset {P : TrigPoly n} {s : Finset (CyclicPoly n)}
    (h : P.coeff.support ⊆ s) : P.norm1 = ∑ W ∈ s, ‖P.coeff W‖ :=
  Finsupp.sum_of_support_subset _ h _ (fun _ _ => norm_zero)

/-- `‖P‖₁ ≥ 0`. -/
theorem norm1_nonneg (P : TrigPoly n) : 0 ≤ P.norm1 :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- `‖0‖₁ = 0`. -/
theorem norm1_zero : (0 : TrigPoly n).norm1 = 0 := by
  simp [norm1]

/-- `‖c e(W · u)‖₁ = |c|`. -/
theorem norm1_single (W : CyclicPoly n) (c : ℂ) :
    TrigPoly.norm1 (AddMonoidAlgebra.single W c : TrigPoly n) = ‖c‖ := by
  simp [norm1, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- `|P(u)| ≤ ‖P‖₁` (write-up: used after `def:onevariable`). -/
theorem norm_eval_le_norm1 [NeZero n] (P : TrigPoly n) (u : Torus n) :
    ‖P.eval u‖ ≤ P.norm1 := by
  unfold eval norm1 Finsupp.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun W _ => ?_)
  rw [norm_mul, norm_circleExp, mul_one]

/-- `‖P + P'‖₁ ≤ ‖P‖₁ + ‖P'‖₁`. -/
theorem norm1_add_le (P P' : TrigPoly n) : (P + P').norm1 ≤ P.norm1 + P'.norm1 := by
  classical
  set s := P.coeff.support ∪ P'.coeff.support
  rw [norm1_of_support_subset (s := s) (by rw [AddMonoidAlgebra.coeff_add]; exact
      Finsupp.support_add), norm1_of_support_subset (s := s) Finset.subset_union_left,
    norm1_of_support_subset (s := s) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun W _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact norm_add_le _ _

/-- `‖∑_i P_i‖₁ ≤ ∑_i ‖P_i‖₁`. -/
theorem norm1_sum_le {ι : Type*} (s : Finset ι) (f : ι → TrigPoly n) :
    (∑ i ∈ s, f i).norm1 ≤ ∑ i ∈ s, (f i).norm1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm1_add_le _ _).trans (by linarith)

/-! ### The degree -/

/-- Every `W` with `P̂(W) ≠ 0` has `‖W‖₁ ≤ deg P`. -/
theorem l1Norm_le_deg {P : TrigPoly n} {W : CyclicPoly n} (hW : W ∈ P.coeff.support) :
    l1Norm W ≤ P.deg :=
  Finset.le_sup hW

/-- `deg (c e(W · u)) ≤ ‖W‖₁`. -/
theorem deg_single_le (W : CyclicPoly n) (c : ℂ) :
    TrigPoly.deg (AddMonoidAlgebra.single W c : TrigPoly n) ≤ l1Norm W := by
  unfold deg
  rw [AddMonoidAlgebra.coeff_single]
  exact Finset.sup_le fun V hV => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hV)]

/-- `deg (P + P') ≤ max (deg P) (deg P')`. -/
theorem deg_add_le (P P' : TrigPoly n) : (P + P').deg ≤ max P.deg P'.deg := by
  classical
  unfold deg
  rw [AddMonoidAlgebra.coeff_add, ← Finset.sup_union]
  exact Finset.sup_mono Finsupp.support_add

/-- `deg (∑_i P_i) ≤ k` if `deg P_i ≤ k` for all `i`. -/
theorem deg_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → TrigPoly n) (k : ℕ)
    (h : ∀ i ∈ s, (f i).deg ≤ k) : (∑ i ∈ s, f i).deg ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (deg_add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- `deg (c • P) ≤ deg P` and `‖c • P‖₁ = |c| ‖P‖₁`. -/
theorem deg_smul_le_and_norm1_smul (c : ℂ) (P : TrigPoly n) :
    (c • P).deg ≤ P.deg ∧ (c • P).norm1 = ‖c‖ * P.norm1 := by
  constructor
  · unfold deg
    rw [AddMonoidAlgebra.coeff_smul]
    exact Finset.sup_mono Finsupp.support_smul
  · rw [norm1_of_support_subset (s := P.coeff.support) (by
      rw [AddMonoidAlgebra.coeff_smul]; exact Finsupp.support_smul), norm1_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]

/-- `deg 1 = 0` and `‖1‖₁ = 1`. -/
theorem deg_one_and_norm1_one : (1 : TrigPoly n).deg = 0 ∧ (1 : TrigPoly n).norm1 = 1 := by
  rw [AddMonoidAlgebra.one_def]
  refine ⟨Nat.le_zero.mp ((deg_single_le _ _).trans (by simp [l1Norm])), ?_⟩
  rw [norm1_single, norm_one]

/-- The exponents of `P P'` are sums of exponents of `P` and of `P'`. -/
theorem mem_support_mul {P P' : TrigPoly n} {W : CyclicPoly n}
    (h : W ∈ (P * P').coeff.support) :
    ∃ W₁ ∈ P.coeff.support, ∃ W₂ ∈ P'.coeff.support, W = W₁ + W₂ := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at h
  unfold Finsupp.sum at h
  obtain ⟨W₁, h₁, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨W₂, h₂, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨W₁, h₁, W₂, h₂, ?_⟩
  by_contra hne
  exact h (by simp [Ne.symm hne])

/-- `deg (P P') ≤ deg P + deg P'` (write-up: `eq:trigproduct`, first
part). -/
theorem deg_mul_le (P P' : TrigPoly n) : (P * P').deg ≤ P.deg + P'.deg := by
  unfold deg
  refine Finset.sup_le fun W hW => ?_
  obtain ⟨W₁, h₁, W₂, h₂, rfl⟩ := mem_support_mul hW
  exact (l1Norm_add_le W₁ W₂).trans (add_le_add (Finset.le_sup h₁) (Finset.le_sup h₂))

/-- `‖P P'‖₁ ≤ ‖P‖₁ ‖P'‖₁` (write-up: `eq:trigproduct`, second part). -/
theorem norm1_mul_le (P P' : TrigPoly n) : (P * P').norm1 ≤ P.norm1 * P'.norm1 := by
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  refine (norm1_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun W₁ _ => norm1_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm1_single, norm_mul]
  rw [norm1_eq_sum, norm1_eq_sum, Finset.sum_mul_sum]

/-- `deg (P^j) ≤ j deg P` (consequence of `eq:trigproduct`). -/
theorem deg_pow_le (P : TrigPoly n) (j : ℕ) : (P ^ j).deg ≤ j * P.deg := by
  induction j with
  | zero => simp [(deg_one_and_norm1_one).1]
  | succ j ih =>
    rw [pow_succ]
    exact (deg_mul_le _ _).trans (by rw [Nat.succ_mul]; omega)

/-- `‖P^j‖₁ ≤ ‖P‖₁^j` (consequence of `eq:trigproduct`). -/
theorem norm1_pow_le (P : TrigPoly n) (j : ℕ) : (P ^ j).norm1 ≤ P.norm1 ^ j := by
  induction j with
  | zero => simp [(deg_one_and_norm1_one).2]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (norm1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm1_nonneg _))

/-- `deg (sinPoly g) ≤ 1` and `‖sinPoly g‖₁ = 1`. -/
theorem deg_sinPoly_le_and_norm1_sinPoly (g : ZMod n) :
    (sinPoly g).deg ≤ 1 ∧ (sinPoly g).norm1 = 1 := by
  classical
  have hne : monomial g (1 : ℤ) ≠ monomial g (-1) := by
    unfold monomial
    rw [Ne, AddMonoidAlgebra.single_right_inj]
    norm_num
  constructor
  · refine (deg_add_le _ _).trans (max_le ?_ ?_)
    · exact (deg_single_le _ _).trans (by rw [l1Norm_monomial]; rfl)
    · exact (deg_single_le _ _).trans (by rw [l1Norm_monomial]; rfl)
  · rw [norm1_of_support_subset (s := {monomial g 1, monomial g (-1)}) ?_]
    · rw [Finset.sum_pair hne]
      simp only [sinPoly, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
        Finsupp.add_apply, Finsupp.single_apply, hne, hne.symm]
      simp
      norm_num
    · rw [sinPoly, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
      · exact Finsupp.support_single_subset.trans (by simp)
      · exact Finsupp.support_single_subset.trans (by simp)

/-! ### The coefficients `c_f(P)` -/

/-- `c_f(P) = ∑_{W ∈ supp P̂, W(p) = -f} P̂(W)`. -/
theorem gridCoeff_eq_sum (f : ZMod (p ^ n - 1)) (P : TrigPoly n) :
    gridCoeff p n f P = ∑ W ∈ P.coeff.support, if evalAtP p n W = -f then P.coeff W else 0 :=
  rfl

end TrigPoly

open TrigPoly

/-- **Characters at configurations** (write-up: `eq:charvalue`):
`e(W · x(z)) = e(W(p) z / N)`. -/
theorem circleExp_dotT_toConfig [NeZero n] (hp : 2 ≤ p) (W : CyclicPoly n)
    (z : ZMod (p ^ n - 1)) :
    circleExp (dotT W (toConfig p n z)) = circleExp (divN p n (evalAtP p n W * z)) := by
  congr 1
  have hW : evalAtP p n W = ∑ a : ZMod n, (W.coeff a : ZMod (p ^ n - 1)) *
      (p : ZMod (p ^ n - 1)) ^ a.val := by
    rw [evalAtP, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [hW, divN_eq_toConfig_zero, toConfig_sum_mul hp (fun a => W.coeff a) z]
  simp [circulant, dotT]

/-- **Fourier coefficients of `z ↦ P(x(z))`** (write-up: `lem:trig`(a)):
`N⁻¹ ∑_{z ∈ ℤ/Nℤ} e(fz/N) P(x(z)) = c_f(P)`. -/
theorem sum_circleExp_mul_eval_toConfig [NeZero n] [NeZero (p ^ n - 1)] (hp : 2 ≤ p)
    (f : ZMod (p ^ n - 1)) (P : TrigPoly n) :
    ((p ^ n - 1 : ℕ) : ℂ)⁻¹ * ∑ z : ZMod (p ^ n - 1),
      circleExp (divN p n (f * z)) * P.eval (toConfig p n z) = gridCoeff p n f P := by
  have hN : ((p ^ n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne _)
  have h1 : ∀ z, circleExp (divN p n (f * z)) * P.eval (toConfig p n z) =
      ∑ W ∈ P.coeff.support, P.coeff W * circleExp (divN p n ((f + evalAtP p n W) * z)) := by
    intro z
    rw [eval, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    dsimp only
    rw [circleExp_dotT_toConfig hp, add_mul, divN_add hp, circleExp_add]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum, gridCoeff_eq_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← Finset.mul_sum, sum_circleExp_divN_mul hp]
  have hiff : f + evalAtP p n W = 0 ↔ evalAtP p n W = -f := by
    rw [add_comm, add_eq_zero_iff_eq_neg]
  split_ifs with h₁ h₂ h₂
  · field_simp
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · simp

/-- If `deg P ≤ 8` then `c_0(P) = P̂(0)` (write-up: `lem:trig`(b); the
equality `P̂(0) = ∫ P` is `TrigPoly.integral_eval`). -/
theorem gridCoeff_zero_of_deg_le_eight [NeZero n] (hp : 11 ≤ p) {P : TrigPoly n}
    (hP : P.deg ≤ 8) : gridCoeff p n 0 P = P.coeff 0 := by
  classical
  rw [gridCoeff_eq_sum, neg_zero]
  have : ∀ W ∈ P.coeff.support,
      (if evalAtP p n W = 0 then P.coeff W else 0) = if W = 0 then P.coeff W else 0 := by
    intro W hW
    by_cases h : W = 0
    · subst h
      simp [evalAtP_zero]
    · have h' : evalAtP p n W ≠ 0 := fun h' =>
        h (eq_zero_of_l1Norm_le_eight_of_evalAtP_eq_zero hp ((l1Norm_le_deg hW).trans hP) h')
      simp [h, h']
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- There is at most one `W` with `‖W‖₁ ≤ 4` and a given value `W(p)`
(write-up: `lem:trig`(c), first assertion). -/
theorem eq_of_evalAtP_eq_of_l1Norm_le_four [NeZero n] (hp : 11 ≤ p) {W W' : CyclicPoly n}
    (hW : l1Norm W ≤ 4) (hW' : l1Norm W' ≤ 4) (h : evalAtP p n W = evalAtP p n W') :
    W = W' := by
  have h8 : l1Norm (W - W') ≤ 8 := (l1Norm_sub_le W W').trans (by omega)
  have h0 : evalAtP p n (W - W') = 0 := by rw [evalAtP_sub, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_l1Norm_le_eight_of_evalAtP_eq_zero hp h8 h0)

/-- If `deg P ≤ 4`, `f ≠ 0` and `W` is an element with `‖W‖₁ ≤ 4` and
`W(p) = -f`, then `W ≠ 0` and `c_f(P) = P̂(W)` (write-up: `lem:trig`(c), second
assertion). -/
theorem gridCoeff_eq_coeff_of_deg_le_four [NeZero n] (hp : 11 ≤ p) {P : TrigPoly n}
    (hP : P.deg ≤ 4) {f : ZMod (p ^ n - 1)} (hf : f ≠ 0) {W : CyclicPoly n}
    (hW : l1Norm W ≤ 4) (hWf : evalAtP p n W = -f) :
    W ≠ 0 ∧ gridCoeff p n f P = P.coeff W := by
  classical
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [evalAtP_zero] at hWf
    exact hf (neg_eq_zero.mp hWf.symm)
  · rw [gridCoeff_eq_sum]
    have : ∀ V ∈ P.coeff.support,
        (if evalAtP p n V = -f then P.coeff V else 0) = if V = W then P.coeff V else 0 := by
      intro V hV
      by_cases h : V = W
      · subst h
        simp [hWf]
      · have h' : evalAtP p n V ≠ -f := fun h' => h
          (eq_of_evalAtP_eq_of_l1Norm_le_four hp ((l1Norm_le_deg hV).trans hP) hW
            (h'.trans hWf.symm))
        simp [h, h']
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm

/-- If `deg P ≤ 4` and no `W` with `‖W‖₁ ≤ 4` has `W(p) = -f`, then
`c_f(P) = 0` (write-up: `lem:trig`(c), last assertion; the hypothesis `f ≠ 0` of the
write-up is not needed). -/
theorem gridCoeff_eq_zero_of_deg_le_four {P : TrigPoly n} (hP : P.deg ≤ 4)
    {f : ZMod (p ^ n - 1)} (hf : ∀ W : CyclicPoly n, l1Norm W ≤ 4 → evalAtP p n W ≠ -f) :
    gridCoeff p n f P = 0 := by
  rw [gridCoeff_eq_sum]
  exact Finset.sum_eq_zero fun V hV => by simp [hf V ((l1Norm_le_deg hV).trans hP)]

/-- The value `V(ξ) = ∑_{|h| ≤ r} V̂(h) e(hξ)` of a one-variable trigonometric polynomial of
degree at most `r` with coefficients `V̂ = V` (write-up: `lem:majorant`;
`def:onevariable` of `primefactors.tex`). -/
noncomputable def oneVarEval (r : ℕ) (V : ℤ → ℂ) (ξ : UnitAddCircle) : ℂ :=
  ∑ h ∈ Finset.Icc (-(r : ℤ)) r, V h * circleExp (h • ξ)

/-- `V^{(g)}`: the trigonometric polynomial `u ↦ V(u_g)` on `𝕋_n`, whose coefficient at
`h X^g` is `V̂(h)` for `|h| ≤ r` (write-up: `def:onevariable`, `primefactors.tex`). -/
noncomputable def TrigPoly.ofOneVar {n : ℕ} (r : ℕ) (V : ℤ → ℂ) (g : ZMod n) : TrigPoly n :=
  ∑ h ∈ Finset.Icc (-(r : ℤ)) r, AddMonoidAlgebra.single (CyclicPoly.monomial g h) (V h)

/-- `V^{(g)}(u) = V(u_g)`, `deg V^{(g)} ≤ r` and
`‖V^{(g)}‖₁ ≤ ∑_{|h| ≤ r} |V̂(h)|` (write-up: after `def:onevariable`, `primefactors.tex`). -/
theorem TrigPoly.ofOneVar_spec {n : ℕ} [NeZero n] (r : ℕ) (V : ℤ → ℂ) (g : ZMod n) :
    (∀ u : Torus n, (TrigPoly.ofOneVar r V g).eval u = oneVarEval r V (u g)) ∧
      (TrigPoly.ofOneVar r V g).deg ≤ r ∧
      (TrigPoly.ofOneVar r V g).norm1 ≤ ∑ h ∈ Finset.Icc (-(r : ℤ)) r, ‖V h‖ := by
  refine ⟨fun u => ?_, ?_, ?_⟩
  · rw [TrigPoly.ofOneVar, eval_finset_sum, oneVarEval]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [eval_single, dotT_monomial]
  · refine deg_finset_sum_le _ _ _ fun h hh => (deg_single_le _ _).trans ?_
    rw [l1Norm_monomial]
    rw [Finset.mem_Icc] at hh
    omega
  · exact (norm1_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h _ => norm1_single _ _))

end DembowskiOstrom
