module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Sort
public import DembowskiOstrom.Fourier.TrigPoly

@[expose] public section

/-!
# Zeros of real trigonometric polynomials of one variable

Tools for the proof of Vaaler's approximation theorem (`exists_vaaler_approx`;
the write-up quotes the theorem in the proof of `lem:majorant`,
`fourier.tex`, and does not prove it).

* `trigSum N c z = ∑_{|k| ≤ N} c_k e^{2πikz}` (a complex variable `z`), and real
  trigonometric polynomials of degree `≤ N`: functions `f : ℝ → ℝ` of the form
  `x ↦ Re (trigSum N c x)` (`IsTrigPolyLE N f`).
* Their derivatives, periodicity and continuity; the real part of `trigSum N c` as a sum of
  cosines and sines (`re_trigSum_eq`); `oneVarEval N c x = trigSum N c x` for real `x`
  (`oneVarEval_coe`).
* **Zero counting** (`IsTrigPolyLE.eq_zero_of_card_lt`): a real trigonometric polynomial of
  degree `≤ N` with more than `2N` zeros in an interval `[a, a + 1)` vanishes identically
  (via a complex polynomial of degree `≤ 2N`).
* **Saturation** (`IsTrigPolyLE.hasDerivAt_ne_zero_of_card_eq`): if such a polynomial is not
  identically zero and has `2N` zeros in `[a, a + 1)`, its derivative does not vanish at
  them (Rolle's theorem on the `2N` cyclic gaps, then zero counting for the derivative).
-/

namespace DembowskiOstrom

open Complex

/-! ### Trigonometric sums -/

/-- The trigonometric sum `∑_{|k| ≤ N} c_k e^{2πikz}` of degree at most `N` with
coefficients `c`, as a function of a complex variable (tool for Vaaler's theorem,
`exists_vaaler_approx`; write-up: proof of `lem:majorant`). -/
noncomputable def trigSum (N : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (2 * Real.pi * Complex.I * k * z)

/-- The coefficients `2πik c_k` of the derivative of `trigSum N c`. -/
noncomputable def trigDerivCoeff (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  2 * Real.pi * Complex.I * k * c k

/-- A real function `f` is a real trigonometric polynomial of degree at most `N`:
`f(x) = Re ∑_{|k| ≤ N} c_k e^{2πikx}` for some coefficients `c` (tool for Vaaler's
theorem, `exists_vaaler_approx`). -/
def IsTrigPolyLE (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ x : ℝ, f x = (trigSum N c x).re

/-- The derivative of a trigonometric sum is the trigonometric sum with coefficients
`2πik c_k`. -/
theorem hasDerivAt_trigSum (N : ℕ) (c : ℤ → ℂ) (z : ℂ) :
    HasDerivAt (trigSum N c) (trigSum N (trigDerivCoeff c) z) z := by
  have h : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      HasDerivAt (fun w : ℂ => c k * Complex.exp (2 * Real.pi * Complex.I * k * w))
        (trigDerivCoeff c k * Complex.exp (2 * Real.pi * Complex.I * k * z)) z := by
    intro k _
    have h1 := (((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * k)).cexp).const_mul (c k)
    refine h1.congr_deriv ?_
    simp only [trigDerivCoeff, id]
    ring
  have := HasDerivAt.fun_sum h
  unfold trigSum
  exact this

/-- The derivative of `x ↦ Re (trigSum N c x)` on `ℝ`. -/
theorem hasDerivAt_re_trigSum (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (trigSum N c y).re) (trigSum N (trigDerivCoeff c) x).re x :=
  (hasDerivAt_trigSum N c x).real_of_complex

/-- `trigSum N c` has period `1` along the real axis. -/
theorem trigSum_add_one (N : ℕ) (c : ℤ → ℂ) (z : ℂ) : trigSum N c (z + 1) = trigSum N c z := by
  unfold trigSum
  refine Finset.sum_congr rfl fun k _ => ?_
  have : 2 * Real.pi * Complex.I * k * (z + 1) =
      2 * Real.pi * Complex.I * k * z + k * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The trigonometric sum with the constant `a` subtracted from the coefficient `c_0`. -/
theorem trigSum_sub_const (N : ℕ) (c : ℤ → ℂ) (a : ℂ) (z : ℂ) :
    trigSum N (fun k => c k - if k = 0 then a else 0) z = trigSum N c z - a := by
  unfold trigSum
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
    rw [Finset.mem_Icc]; omega
  simp [h0]

/-- Reindexing `k ↦ -k` over the symmetric range `[-N, N]`. -/
theorem sum_Icc_neg_reindex {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f (-k) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k := by
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k _; simp
  · intro k _; simp
  · intro k _; simp

/-- The coefficients `(c_k + conj c_{-k}) / 2` of the real part of `trigSum N c` on `ℝ`. -/
noncomputable def trigReCoeff (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  (c k + (starRingEnd ℂ) (c (-k))) / 2

/-- On the real axis, the real part of `trigSum N c` is again a trigonometric sum. -/
theorem ofReal_re_trigSum (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    (((trigSum N c x).re : ℝ) : ℂ) = trigSum N (trigReCoeff c) x := by
  have hconj : (starRingEnd ℂ) (trigSum N c x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (starRingEnd ℂ) (c (-k)) *
        Complex.exp (2 * Real.pi * Complex.I * k * x) := by
    unfold trigSum
    rw [map_sum, ← sum_Icc_neg_reindex N]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_ofReal, map_ofNat]
  rw [Complex.re_eq_add_conj, hconj]
  unfold trigSum trigReCoeff
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Basic properties of real trigonometric polynomials -/

/-- A real trigonometric polynomial has a derivative which is again a real trigonometric
polynomial of the same degree bound. -/
theorem IsTrigPolyLE.exists_hasDerivAt {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyLE N f) :
    ∃ f' : ℝ → ℝ, IsTrigPolyLE N f' ∧ ∀ x, HasDerivAt f (f' x) x := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun x => (trigSum N (trigDerivCoeff c) x).re, ⟨trigDerivCoeff c, fun x => rfl⟩,
    fun x => ?_⟩
  have hfeq : f = fun y : ℝ => (trigSum N c y).re := funext hc
  rw [hfeq]
  exact hasDerivAt_re_trigSum N c x

/-- The derivative of a real trigonometric polynomial of degree `≤ N` is one. -/
theorem IsTrigPolyLE.of_hasDerivAt {N : ℕ} {f f' : ℝ → ℝ} (hf : IsTrigPolyLE N f)
    (hf' : ∀ x, HasDerivAt f (f' x) x) : IsTrigPolyLE N f' := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_hasDerivAt
  have : f' = g := funext fun x => (hf' x).unique (hfg x)
  rw [this]
  exact hg

/-- A real trigonometric polynomial is differentiable. -/
theorem IsTrigPolyLE.differentiable {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyLE N f) :
    Differentiable ℝ f := by
  obtain ⟨g, -, hfg⟩ := hf.exists_hasDerivAt
  exact fun x => (hfg x).differentiableAt

/-- A real trigonometric polynomial is continuous. -/
theorem IsTrigPolyLE.continuous {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyLE N f) : Continuous f :=
  hf.differentiable.continuous

/-- A real trigonometric polynomial has period `1`. -/
theorem IsTrigPolyLE.add_one {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyLE N f) (x : ℝ) :
    f (x + 1) = f x := by
  obtain ⟨c, hc⟩ := hf
  rw [hc, hc]
  push_cast
  rw [trigSum_add_one]

/-- Subtracting a constant from a real trigonometric polynomial. -/
theorem IsTrigPolyLE.sub_const {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyLE N f) (a : ℝ) :
    IsTrigPolyLE N (fun x => f x - a) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun k => c k - if k = 0 then (a : ℂ) else 0, fun x => ?_⟩
  show f x - a = _
  rw [trigSum_sub_const, Complex.sub_re, Complex.ofReal_re, hc]

/-! ### Zero counting -/

/-- `x ↦ e^{2πix}` is injective on `[a, a + 1)`. -/
theorem exp_two_pi_I_injOn (a : ℝ) :
    Set.InjOn (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) (Set.Ico a (a + 1)) := by
  intro x hx y hy hxy
  simp only at hxy
  rw [← circleExp_coe, ← circleExp_coe] at hxy
  have h1 : AddCircle.toCircle (x : UnitAddCircle) = AddCircle.toCircle (y : UnitAddCircle) :=
    Subtype.ext hxy
  have h2 := AddCircle.injective_toCircle one_ne_zero h1
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp h2

/-- The complex polynomial `∑_{|k| ≤ N} c_k X^{k + N}` attached to a trigonometric sum. -/
noncomputable def trigPolynomial (N : ℕ) (c : ℤ → ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, Polynomial.C (c k) * Polynomial.X ^ (k + N).toNat

/-- `trigPolynomial N c` has degree at most `2N`. -/
theorem natDegree_trigPolynomial_le (N : ℕ) (c : ℤ → ℂ) :
    (trigPolynomial N c).natDegree ≤ 2 * N := by
  unfold trigPolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [Finset.mem_Icc] at hk
  omega

/-- The coefficients of `trigPolynomial N c`. -/
theorem coeff_trigPolynomial (N : ℕ) (c : ℤ → ℂ) {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    (trigPolynomial N c).coeff (k + N).toNat = c k := by
  unfold trigPolynomial
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.mem_Icc] at hj hk
    have : (k + N).toNat ≠ (j + N).toNat := by omega
    simp [this]
  · intro h; exact absurd hk h

/-- `trigPolynomial N c` evaluated at `e^{2πix}` is `e^{2πiNx} · trigSum N c x`. -/
theorem eval_trigPolynomial (N : ℕ) (c : ℤ → ℂ) (x : ℂ) :
    (trigPolynomial N c).eval (Complex.exp (2 * Real.pi * Complex.I * x)) =
      Complex.exp (2 * Real.pi * Complex.I * N * x) * trigSum N c x := by
  unfold trigPolynomial trigSum
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Complex.exp_nat_mul]
  have hcast : (((k + N).toNat : ℕ) : ℂ) = (k : ℂ) + N := by
    have : (((k + N).toNat : ℕ) : ℤ) = k + N := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [hcast, show ((k : ℂ) + N) * (2 * Real.pi * Complex.I * x) =
    2 * Real.pi * Complex.I * N * x + 2 * Real.pi * Complex.I * k * x by ring, Complex.exp_add]
  ring

/-- **Zero counting for complex trigonometric sums**: if `trigSum N c` vanishes at more than
`2N` points of an interval `[a, a + 1)`, then all its coefficients `c_k`, `|k| ≤ N`, vanish. -/
theorem trigSum_coeff_eq_zero_of_card_lt {N : ℕ} {c : ℤ → ℂ} {a : ℝ} {Z : Finset ℝ}
    (hZ : ∀ z ∈ Z, z ∈ Set.Ico a (a + 1)) (h0 : ∀ z ∈ Z, trigSum N c z = 0)
    (hcard : 2 * N < Z.card) : ∀ k ∈ Finset.Icc (-(N : ℤ)) N, c k = 0 := by
  classical
  have hp : trigPolynomial N c = 0 := by
    by_contra hp
    set e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x) with he
    have hinj : Set.InjOn e Z := fun x hx y hy hxy =>
      exp_two_pi_I_injOn a (hZ x hx) (hZ y hy) hxy
    have hsub : (Z.image e).val ⊆ (trigPolynomial N c).roots := by
      intro w hw
      have hw' : w ∈ Z.image e := hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
      rw [Polynomial.mem_roots hp, Polynomial.IsRoot, he]
      simp only
      rw [eval_trigPolynomial, h0 z hz, mul_zero]
    have h1 := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injOn hinj] at h1
    have h2 := natDegree_trigPolynomial_le N c
    omega
  intro k hk
  rw [← coeff_trigPolynomial N c hk, hp, Polynomial.coeff_zero]

/-- **Zero counting** (step 2 of the proof outline in `Fourier/Vaaler.lean`): a real trigonometric polynomial of degree `≤ N`
with more than `2N` zeros in an interval `[a, a + 1)` vanishes identically. -/
theorem IsTrigPolyLE.eq_zero_of_card_lt {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyLE N f) {a : ℝ}
    {Z : Finset ℝ} (hZ : ∀ z ∈ Z, z ∈ Set.Ico a (a + 1)) (h0 : ∀ z ∈ Z, f z = 0)
    (hcard : 2 * N < Z.card) (x : ℝ) : f x = 0 := by
  obtain ⟨c, hc⟩ := hf
  have h0' : ∀ z ∈ Z, trigSum N (trigReCoeff c) z = 0 := by
    intro z hz
    rw [← ofReal_re_trigSum, ← hc, h0 z hz, Complex.ofReal_zero]
  have hcoeff := trigSum_coeff_eq_zero_of_card_lt hZ h0' hcard
  have : trigSum N (trigReCoeff c) x = 0 := by
    unfold trigSum
    exact Finset.sum_eq_zero fun k hk => by rw [hcoeff k hk, zero_mul]
  rw [hc]
  exact_mod_cast (ofReal_re_trigSum N c x).trans this

/-! ### Saturation -/

/-- **Saturation** (step 3 of the proof outline in `Fourier/Vaaler.lean`): if a real trigonometric polynomial `f` of degree
`≤ N`, not identically zero, has `2N` distinct zeros in an interval `[a, a + 1)`, then its
derivative does not vanish at any of them.  Proof: Rolle's theorem on the `2N` gaps between
cyclically consecutive zeros (the last gap runs to the first zero plus `1`) gives `2N` zeros
of `f'` different from the zeros of `f`; one more zero would make `f' ≡ 0` by zero
counting, so `f` would be constant, hence `≡ 0`. -/
theorem IsTrigPolyLE.hasDerivAt_ne_zero_of_card_eq {N : ℕ} {f f' : ℝ → ℝ}
    (hf : IsTrigPolyLE N f) (hf' : ∀ x, HasDerivAt f (f' x) x) (hne : ∃ x, f x ≠ 0) {a : ℝ}
    {Z : Finset ℝ} (hZ : ∀ z ∈ Z, z ∈ Set.Ico a (a + 1)) (h0 : ∀ z ∈ Z, f z = 0)
    (hcard : Z.card = 2 * N) {z₀ : ℝ} (hz₀ : z₀ ∈ Z) : f' z₀ ≠ 0 := by
  classical
  intro hd
  set n := Z.card with hn
  have hnpos : 0 < n := Finset.card_pos.mpr ⟨z₀, hz₀⟩
  set e := Z.orderEmbOfFin rfl with he_def
  have he_mem : ∀ i, e i ∈ Z := fun i => Z.orderEmbOfFin_mem rfl i
  have he0 : ∀ i, e ⟨0, hnpos⟩ ≤ e i := fun i =>
    e.monotone (show (⟨0, hnpos⟩ : Fin n) ≤ i from Nat.zero_le _)
  -- the cyclic successor of the `i`-th zero
  let nxt : Fin n → ℝ := fun i =>
    if h : i.val + 1 < n then e ⟨i.val + 1, h⟩ else e ⟨0, hnpos⟩ + 1
  have hlt : ∀ i, e i < nxt i := by
    intro i
    simp only [nxt]
    split_ifs with h
    · exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    · have h1 := (hZ _ (he_mem i)).2
      have h2 := (hZ _ (he_mem ⟨0, hnpos⟩)).1
      linarith
  have hnxt_zero : ∀ i, f (nxt i) = 0 := by
    intro i
    simp only [nxt]
    split_ifs with h
    · exact h0 _ (he_mem _)
    · rw [hf.add_one]; exact h0 _ (he_mem _)
  have hcont := hf.continuous
  have hw : ∀ i, ∃ w ∈ Set.Ioo (e i) (nxt i), f' w = 0 := fun i =>
    exists_hasDerivAt_eq_zero (hlt i) hcont.continuousOn
      ((h0 _ (he_mem i)).trans (hnxt_zero i).symm) fun x _ => hf' x
  choose w hwmem hwzero using hw
  -- `nxt i ≤ e j` for `i < j`
  have hnxt_le : ∀ i j : Fin n, i < j → nxt i ≤ e j := by
    intro i j hij
    have h : i.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
    simp only [nxt, h, ↓reduceDIte]
    exact e.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))
  have hw_mono : StrictMono w := by
    intro i j hij
    exact (hwmem i).2.trans_le (hnxt_le i j hij) |>.trans (hwmem j).1
  -- `z₀` is one of the `e k`
  obtain ⟨k, hk⟩ : ∃ k, e k = z₀ := by
    have : z₀ ∈ Set.range e := by
      rw [he_def, Finset.range_orderEmbOfFin]; exact hz₀
    exact this
  have hz₀_notin : z₀ ∉ Finset.univ.image w := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have h1 : e i < e k := by rw [hk, ← hi]; exact (hwmem i).1
    have hik : i < k := e.strictMono.lt_iff_lt.mp h1
    have h2 : e k < e k := by
      calc e k = w i := by rw [hk, hi]
        _ < nxt i := (hwmem i).2
        _ ≤ e k := hnxt_le i k hik
    exact lt_irrefl _ h2
  set W := insert z₀ (Finset.univ.image w) with hW
  have hWcard : W.card = n + 1 := by
    rw [hW, Finset.card_insert_of_notMem hz₀_notin, Finset.card_image_of_injective _ hw_mono.injective,
      Finset.card_univ, Fintype.card_fin]
  set b := e ⟨0, hnpos⟩ with hb
  have hb_a : a ≤ b := (hZ _ (he_mem _)).1
  have hWsub : ∀ x ∈ W, x ∈ Set.Ico b (b + 1) := by
    intro x hx
    rw [hW, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · rw [← hk]
      exact ⟨he0 k, by linarith [(hZ _ (he_mem k)).2]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨(he0 i).trans (hwmem i).1.le, ?_⟩
      refine (hwmem i).2.trans_le ?_
      simp only [nxt]
      split_ifs with h
      · linarith [(hZ _ (he_mem ⟨i.val + 1, h⟩)).2]
      · exact le_rfl
  have hWzero : ∀ x ∈ W, f' x = 0 := by
    intro x hx
    rw [hW, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hd
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hwzero i
  have hf'tp : IsTrigPolyLE N f' := hf.of_hasDerivAt hf'
  have hf'0 : ∀ x, f' x = 0 :=
    hf'tp.eq_zero_of_card_lt hWsub hWzero (by rw [hWcard]; omega)
  have hconst : ∀ x, f x = f z₀ := fun x =>
    is_const_of_deriv_eq_zero hf.differentiable (fun y => by rw [(hf' y).deriv, hf'0 y]) x z₀
  obtain ⟨x, hx⟩ := hne
  exact hx ((hconst x).trans (h0 z₀ hz₀))

open Real

/-! ### Real parts of trigonometric sums -/

/-- Splitting a sum over `-N ≤ k ≤ N` into the term `k = 0` and the pairs `±k`. -/
theorem sum_Icc_int_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k = f 0 + ∑ k ∈ Finset.Icc 1 N, (f k + f (-k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (((N + 1 : ℕ) : ℤ)) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or, not_and, not_le]
      push_cast
      omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc, not_and, not_le]
      push_cast
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    abel

/-- `Re (a e^{2πit}) = Re a cos(2πt) - Im a sin(2πt)`. -/
theorem re_mul_exp_two_pi_I (a : ℂ) (t : ℝ) :
    (a * Complex.exp (2 * π * Complex.I * t)).re =
      a.re * Real.cos (2 * π * t) - a.im * Real.sin (2 * π * t) := by
  rw [show (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The real part of `trigSum N c` on `ℝ` as a sum of cosines and sines. -/
theorem re_trigSum_eq (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    (trigSum N c x).re = (c 0).re + ∑ k ∈ Finset.Icc 1 N,
      (((c k).re + (c (-k)).re) * Real.cos (2 * π * k * x) +
        ((c (-k)).im - (c k).im) * Real.sin (2 * π * k * x)) := by
  unfold trigSum
  rw [sum_Icc_int_eq, Complex.add_re, Complex.re_sum]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.add_re]
  have e1 : (2 * π * Complex.I * (((k : ℕ) : ℤ) : ℂ) * (x : ℂ) : ℂ) =
      2 * π * Complex.I * (((k : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
  have e2 : (2 * π * Complex.I * ((-((k : ℕ) : ℤ) : ℤ) : ℂ) * (x : ℂ) : ℂ) =
      2 * π * Complex.I * ((-((k : ℝ) * x) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, re_mul_exp_two_pi_I, re_mul_exp_two_pi_I,
    show 2 * π * (-((k : ℝ) * x)) = -(2 * π * k * x) by ring,
    show 2 * π * ((k : ℝ) * x) = 2 * π * k * x by ring, Real.cos_neg, Real.sin_neg]
  ring

/-- `trigSum` is additive in the coefficients. -/
theorem trigSum_add (N : ℕ) (c d : ℤ → ℂ) (z : ℂ) :
    trigSum N (fun k => c k + d k) z = trigSum N c z + trigSum N d z := by
  unfold trigSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `trigSum` is homogeneous in the coefficients. -/
theorem trigSum_const_mul (N : ℕ) (a : ℂ) (c : ℤ → ℂ) (z : ℂ) :
    trigSum N (fun k => a * c k) z = a * trigSum N c z := by
  unfold trigSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `oneVarEval` at the image of a real number is `trigSum` there. -/
theorem oneVarEval_coe (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    oneVarEval N c (x : UnitAddCircle) = trigSum N c x := by
  unfold oneVarEval trigSum
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← AddCircle.coe_zsmul, circleExp_coe, zsmul_eq_mul]
  congr 1
  push_cast
  ring

end DembowskiOstrom
