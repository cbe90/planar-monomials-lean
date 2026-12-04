module

public import DembowskiOstrom.PrimeFactors.UniformComparison

@[expose] public section

/-!
# The largest digits of `Y` at a bounded number of places

Write-up: `primefactors.tex`, Section "Random elements with small Fourier coefficients",
`prop:digits`(b) and its proof, split into:

* the digits in terms of the coordinates of `x(y)` (`y_i ≥ p - 3` iff `x(y)_{-1-i} ∈ 𝒥_{3/p}`,
  from `lem:units`(c) and `lem:digits`(a));
* the elementary product inequality behind `eq:arcsandwich`;
* the coefficients of products `∏_t V_t^{(g_t)}` lie in `ℛ_n(j, r)`;
* the comparison `eq:uniformdigits` of `ℙ(Y_i ≥ p-3 for all i ∈ J)` with the proportion `ϱ`
  of such elements in `ℤ/Nℤ`;
* the count `ϱ = (3^j p^{n-j} - 1)/N`;
* `prop:digits`(b).
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- **The three largest digits and the arc `𝒥_{3/p}`** (write-up: proof of
`prop:digits`(b)).  By `lem:units`(c) and `lem:digits`(a),
`y_i = D_{-1-i}(x(y)) = ⌊p {x(y)_{-1-i}}⌋`; hence `y_i ≥ p - 3` iff
`{x(y)_{-1-i}} ≥ 1 - 3/p`. -/
theorem le_residueDigit_iff_le_frac (hp : 4 ≤ p) [NeZero n] (y : ZMod (p ^ n - 1))
    (i : ZMod n) :
    p - 3 ≤ residueDigit p n y i ↔ 1 - 3 / (p : ℝ) ≤ frac (toConfig p n y (-1 - i)) := by
  have h := digit_toConfig (by omega : 2 ≤ p) y (-1 - i)
  rw [show (-1 : ZMod n) - (-1 - i) = i by ring] at h
  unfold digit at h
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [← Nat.cast_le (α := ℤ), ← h, Int.le_floor]
  push_cast [Nat.cast_sub (show 3 ≤ p by omega)]
  rw [show (1 : ℝ) - 3 / p = ((p : ℝ) - 3) / p by field_simp, div_le_iff₀ hpR, mul_comm]

/-- **Difference of two products** (write-up: proof of `eq:arcsandwich`).  If
`0 ≤ a_t ≤ 1` and `a_t ≤ b_t ≤ M` for `t ∈ s`, and `M ≥ 1`, then
`0 ≤ ∏ b_t - ∏ a_t ≤ M^{|s|-1} ∑ (b_t - a_t)`. -/
theorem prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ 1) (hab : ∀ t ∈ s, a t ≤ b t ∧ b t ≤ M) :
    0 ≤ ∏ t ∈ s, b t - ∏ t ∈ s, a t ∧
      ∏ t ∈ s, b t - ∏ t ∈ s, a t ≤ M ^ (s.card - 1) * ∑ t ∈ s, (b t - a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    have ha' : ∀ u ∈ s, 0 ≤ a u ∧ a u ≤ 1 := fun u hu => ha u (Finset.mem_insert_of_mem hu)
    have hab' : ∀ u ∈ s, a u ≤ b u ∧ b u ≤ M := fun u hu => hab u (Finset.mem_insert_of_mem hu)
    obtain ⟨ih0, ih1⟩ := ih ha' hab'
    obtain ⟨hat0, hat1⟩ := ha t (Finset.mem_insert_self t s)
    obtain ⟨habt, hbM⟩ := hab t (Finset.mem_insert_self t s)
    have hA0 : 0 ≤ ∏ u ∈ s, a u := Finset.prod_nonneg fun u hu => (ha' u hu).1
    have hA1 : ∏ u ∈ s, a u ≤ 1 := Finset.prod_le_one₀ (fun u hu => (ha' u hu).1)
      (fun u hu => (ha' u hu).2)
    rw [Finset.prod_insert ht, Finset.prod_insert ht, Finset.sum_insert ht,
      Finset.card_insert_of_notMem ht, Nat.add_sub_cancel]
    set A := ∏ u ∈ s, a u
    set B := ∏ u ∈ s, b u
    have key : b t * B - a t * A = b t * (B - A) + (b t - a t) * A := by ring
    have hbt0 : 0 ≤ b t := le_trans hat0 habt
    refine ⟨by rw [key]; positivity, ?_⟩
    rw [key]
    have hMc : 1 ≤ M ^ s.card := one_le_pow₀ hM
    have hsum0 : 0 ≤ ∑ u ∈ s, (b u - a u) :=
      Finset.sum_nonneg fun u hu => by linarith [(hab' u hu).1]
    have h1 : b t * (B - A) ≤ M ^ s.card * ∑ u ∈ s, (b u - a u) := by
      rcases Nat.eq_zero_or_pos s.card with hc | hc
      · have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
        subst hs0
        simp [A, B]
      · calc b t * (B - A) ≤ M * (M ^ (s.card - 1) * ∑ u ∈ s, (b u - a u)) :=
              mul_le_mul hbM ih1 ih0 (by linarith)
          _ = M ^ s.card * ∑ u ∈ s, (b u - a u) := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hc]
    have h2 : (b t - a t) * A ≤ M ^ s.card * (b t - a t) := by
      have : (b t - a t) * A ≤ (b t - a t) * 1 :=
        mul_le_mul_of_nonneg_left hA1 (by linarith)
      nlinarith
    nlinarith

/-- Products of one-variable polynomials at the places of `G`: every term is supported on `G`
and has coefficients of absolute value at most `r`. -/
theorem supp_subset_and_abs_coeff_le_of_mem_support_prod [NeZero n] {r : ℕ}
    (G : Finset (ZMod n)) (V : ZMod n → ℤ → ℂ) {W : CyclicPoly n}
    (hW : W ∈ (∏ g ∈ G, TrigPoly.ofOneVar r (V g) g).coeff.support) :
    supp W ⊆ G ∧ ∀ a, |W.coeff a| ≤ r := by
  classical
  induction G using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hW
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
    refine ⟨fun a ha => ?_, fun a => by simp⟩
    simp [supp] at ha
  | insert g G hg ih =>
    rw [Finset.prod_insert hg] at hW
    obtain ⟨W₁, hW₁, W₂, hW₂, rfl⟩ := mem_support_mul hW
    obtain ⟨h, hh, rfl⟩ := mem_support_ofOneVar hW₁
    obtain ⟨hs, hc⟩ := ih hW₂
    rw [Finset.mem_Icc] at hh
    have hW2g : W₂.coeff g = 0 := by
      by_contra hne
      exact hg (hs (Finsupp.mem_support_iff.mpr hne))
    refine ⟨fun a ha => ?_, fun a => ?_⟩
    · rcases Finset.mem_union.mp (supp_add_subset (monomial g h) W₂ ha) with h1 | h1
      · have : a = g := by
          unfold supp monomial at h1
          rw [AddMonoidAlgebra.coeff_single] at h1
          exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        rw [this]; exact Finset.mem_insert_self g G
      · exact Finset.mem_insert_of_mem (hs h1)
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      unfold monomial
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hga
      · subst hga; rw [hW2g, add_zero, abs_le]; constructor <;> omega
      · rw [zero_add]; exact hc a

/-- **Coefficients of products of one-variable polynomials** (write-up: proof of
`prop:digits`(b), "The elements `W ∈ ℛ_n` at which the coefficient of `P⁺` or of `R` is
different from `0` have the form `∑_t l_t X^{g_t}` with `|l_t| ≤ r`").  For a finite set
`G` of places and one-variable polynomials `V_g`, every `W` in the support of
`∏_{g ∈ G} V_g^{(g)}` lies in `ℛ_n(|G|, r)`. -/
theorem mem_classR_of_mem_support_prod_ofOneVar [NeZero n] {r : ℕ} (G : Finset (ZMod n))
    (V : ZMod n → ℤ → ℂ) {W : CyclicPoly n}
    (hW : W ∈ (∏ g ∈ G, TrigPoly.ofOneVar r (V g) g).coeff.support) :
    W ∈ classR n G.card r := by
  obtain ⟨hs, hc⟩ := supp_subset_and_abs_coeff_le_of_mem_support_prod G V hW
  exact ⟨by rw [numTerms_eq_card_supp]; exact Finset.card_le_card hs, hc⟩

/-- The proportion `ϱ` of the elements `z ∈ ℤ/Nℤ` whose digits `z_i` are at least `p - 3`
for all `i ∈ J` (write-up: proof of `prop:digits`(b)). -/
noncomputable def topDigitDensity (p n : ℕ) [NeZero (p ^ n - 1)] (J : Finset (ZMod n)) : ℝ :=
  ((Finset.univ.filter fun z : ZMod (p ^ n - 1) => ∀ i ∈ J, p - 3 ≤ residueDigit p n z i).card :
    ℝ) / ((p ^ n - 1 : ℕ) : ℝ)

/-- Counting over `Fin m` by values: `#{x : Fin m | P x} = #{x < m | P x}`. -/
theorem card_filter_fin_eq_card_filter_range (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin m => P x.val).card = ((Finset.range m).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ h => Fin.ext h)
    (fun y hy => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, hx⟩
  · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    exact ⟨⟨y, Finset.mem_range.mp hy1⟩, by simp [hy2], rfl⟩

/-- `#{x < p^n : x_i ≥ p - 3 for all i ∈ J} = 3^{|J|} p^{n-|J|}`, where `x_i` is the base-`p`
digit of `x` at the place `i`. -/
theorem card_range_filter_top_digits (hp : 3 ≤ p) [NeZero n] (J : Finset (ZMod n)) :
    ((Finset.range (p ^ n)).filter fun x => ∀ i ∈ J, p - 3 ≤ x / p ^ i.val % p).card =
      3 ^ J.card * p ^ (n - J.card) := by
  classical
  let e : (Fin n → Fin p) ≃ Fin (p ^ n) := finFunctionFinEquiv
  let ι : ZMod n ↪ Fin n := ⟨fun i => ⟨i.val, ZMod.val_lt i⟩, fun a b h =>
    ZMod.val_injective n (Fin.mk.inj_iff.mp h)⟩
  set J' := J.map ι with hJ'
  let T : Fin n → Finset (Fin p) := fun k =>
    if k ∈ J' then Finset.univ.filter (fun d : Fin p => p - 3 ≤ d.val) else Finset.univ
  have h3 : (Finset.univ.filter fun d : Fin p => p - 3 ≤ d.val).card = 3 := by
    rw [card_filter_fin_eq_card_filter_range p (fun d => p - 3 ≤ d)]
    rw [show (Finset.range p).filter (fun d => p - 3 ≤ d) = Finset.Ico (p - 3) p by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    rw [Nat.card_Ico]; omega
  have hcount : (Fintype.piFinset T).card = 3 ^ J.card * p ^ (n - J.card) := by
    rw [Fintype.card_piFinset]
    simp only [T, apply_ite Finset.card, h3, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_univ_sdiff, Fintype.card_fin, hJ', Finset.card_map]
  rw [← hcount, ← card_filter_fin_eq_card_filter_range (p ^ n)
    (fun x => ∀ i ∈ J, p - 3 ≤ x / p ^ i.val % p)]
  have hdig : ∀ (f : Fin n → Fin p) (i : ZMod n),
      (e f : ℕ) / p ^ i.val % p = (f (ι i) : ℕ) := by
    intro f i
    have := finFunctionFinEquiv_symm_apply_val (m := p) (n := n) (e f) (ι i)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  refine Finset.card_bij' (fun x _ => e.symm x) (fun f _ => e f) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Fintype.mem_piFinset]
    intro k
    simp only [T]
    split_ifs with hk
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      have := hx i hi
      rw [← Equiv.apply_symm_apply e x, hdig] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
    · exact Finset.mem_univ _
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    rw [hdig]
    have := hf (ι i)
    have hmem : ι i ∈ J' := Finset.mem_map_of_mem ι hi
    simp only [T, hmem, ↓reduceIte] at this
    exact (Finset.mem_filter.mp this).2
  · intro x _; exact e.apply_symm_apply x
  · intro f _; exact e.symm_apply_apply f

/-- The digits of `N = p^n - 1` are all `p - 1`. -/
theorem pow_sub_one_div_pow_mod (hp : 2 ≤ p) [NeZero n] (i : ZMod n) :
    (p ^ n - 1) / p ^ i.val % p = p - 1 := by
  let e : (Fin n → Fin p) ≃ Fin (p ^ n) := finFunctionFinEquiv
  let f : Fin n → Fin p := fun _ => ⟨p - 1, by omega⟩
  have hef : (e f : ℕ) = p ^ n - 1 := by
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_eq_sum_range (fun k => (p - 1) * p ^ k),
      ← Finset.mul_sum, mul_comm, geom_sum_mul_sub_one (by omega)]
  have := finFunctionFinEquiv_symm_apply_val (m := p) (n := n) (e f) ⟨i.val, ZMod.val_lt i⟩
  rw [Equiv.symm_apply_apply, hef] at this
  exact this.symm

/-- **Counting the elements with large digits at `j` places** (write-up: proof of
`prop:digits`(b), "It remains to compute `ϱ`").  Exactly `3^j p^{n-j}` integers in
`[0, p^n - 1]` have digits `≥ p - 3` at the `j` places of `J`; one of them is `N`, the
others represent the elements of `ℤ/Nℤ` in question. -/
theorem card_filter_le_residueDigit (hp : 4 ≤ p) [NeZero n] [NeZero (p ^ n - 1)]
    (J : Finset (ZMod n)) :
    (Finset.univ.filter fun z : ZMod (p ^ n - 1) => ∀ i ∈ J, p - 3 ≤ residueDigit p n z i).card =
      3 ^ J.card * p ^ (n - J.card) - 1 := by
  have hpn : p ^ n = (p ^ n - 1) + 1 := by have := Nat.one_le_pow n p (by omega); omega
  have hC := card_range_filter_top_digits (by omega : 3 ≤ p) J
  -- from `ℤ/Nℤ` to `range N`
  have hA : (Finset.univ.filter fun z : ZMod (p ^ n - 1) =>
        ∀ i ∈ J, p - 3 ≤ residueDigit p n z i).card =
      ((Finset.range (p ^ n - 1)).filter fun x => ∀ i ∈ J, p - 3 ≤ x / p ^ i.val % p).card := by
    refine Finset.card_bij' (fun z _ => z.val) (fun x _ => (x : ZMod (p ^ n - 1))) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), hz⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold residueDigit
      rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hx1)]
      exact hx2
    · intro z _; exact ZMod.natCast_zmod_val z
    · intro x hx; exact ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
  -- `N` itself satisfies the condition
  have hcN : ∀ i ∈ J, p - 3 ≤ (p ^ n - 1) / p ^ i.val % p := fun i _ => by
    rw [pow_sub_one_div_pow_mod (by omega) i]; omega
  have hB : ((Finset.range (p ^ n)).filter fun x => ∀ i ∈ J, p - 3 ≤ x / p ^ i.val % p).card =
      ((Finset.range (p ^ n - 1)).filter fun x => ∀ i ∈ J, p - 3 ≤ x / p ^ i.val % p).card + 1 := by
    conv_lhs => rw [hpn, Finset.range_add_one, Finset.filter_insert]
    rw [ite_eq_left hcN, Finset.card_insert_of_notMem (by simp)]
  rw [hA]
  omega

/-- **`ϱ` is close to `(3/p)^j`** (write-up: proof of `prop:digits`(b)):
`0 ≤ (3/p)^j - ϱ ≤ 1/N`. -/
theorem topDigitDensity_bounds (hp : 4 ≤ p) [NeZero n] [NeZero (p ^ n - 1)]
    (J : Finset (ZMod n)) :
    0 ≤ (3 / (p : ℝ)) ^ J.card - topDigitDensity p n J ∧
      (3 / (p : ℝ)) ^ J.card - topDigitDensity p n J ≤ 1 / ((p ^ n - 1 : ℕ) : ℝ) := by
  have hJn : J.card ≤ n := by
    have := Finset.card_le_univ J; rwa [ZMod.card] at this
  have hc := card_filter_le_residueDigit hp J
  set j := J.card with hj
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hpn1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  have hA1 : 1 ≤ 3 ^ j * p ^ (n - j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hAP : 3 ^ j * p ^ (n - j) ≤ p ^ n := by
    calc 3 ^ j * p ^ (n - j) ≤ p ^ j * p ^ (n - j) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = p ^ n := by rw [← pow_add, Nat.add_sub_cancel' hJn]
  have hϱ : topDigitDensity p n J =
      ((3 ^ j * p ^ (n - j) - 1 : ℕ) : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) := by
    unfold topDigitDensity
    congr 2
    convert hc using 3
  rw [hϱ]
  set P : ℝ := (p : ℝ) ^ n with hP
  set A : ℝ := (3 : ℝ) ^ j * (p : ℝ) ^ (n - j) with hA
  have hNR : ((p ^ n - 1 : ℕ) : ℝ) = P - 1 := by rw [Nat.cast_sub hpn1]; push_cast; rfl
  have hcR : ((3 ^ j * p ^ (n - j) - 1 : ℕ) : ℝ) = A - 1 := by
    rw [Nat.cast_sub hA1]; push_cast; rfl
  have hAPR : A ≤ P := by rw [hA, hP]; exact_mod_cast hAP
  have hP1 : 1 < P := by
    rw [hP]
    have : (4 : ℝ) ≤ (p : ℝ) ^ n := le_trans hpR (le_self_pow₀ (by linarith) (NeZero.ne n))
    linarith
  have hA0 : 0 ≤ A := by positivity
  have h3p : (3 / (p : ℝ)) ^ j = A / P := by
    rw [hA, hP, div_pow, ← Nat.add_sub_cancel' hJn, pow_add, Nat.add_sub_cancel_left]
    field_simp
  rw [hNR, hcR, h3p]
  have key : A / P - (A - 1) / (P - 1) = (P - A) / (P * (P - 1)) := by
    field_simp
    ring
  rw [key]
  constructor
  · apply div_nonneg <;> nlinarith
  · rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith

/-- `(∏_i P_i)(u) = ∏_i P_i(u)`. -/
theorem TrigPoly.eval_finset_prod [NeZero n] {ι : Type*} (s : Finset ι) (P : ι → TrigPoly n)
    (u : Torus n) : (∏ i ∈ s, P i).eval u = ∏ i ∈ s, (P i).eval u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eval_mul, ih]

/-- `‖∏_i P_i‖₁ ≤ ∏_i ‖P_i‖₁`. -/
theorem TrigPoly.norm1_finset_prod_le {ι : Type*} (s : Finset ι) (P : ι → TrigPoly n) :
    (∏ i ∈ s, P i).norm1 ≤ ∏ i ∈ s, (P i).norm1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, AddMonoidAlgebra.one_def, norm1_single]; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm1_nonneg _))

/-- `V ↦ V(ξ)` is linear: `(c (V - V'))(ξ) = c (V(ξ) - V'(ξ))`. -/
theorem oneVarEval_const_mul_sub (r : ℕ) (c : ℂ) (V V' : ℤ → ℂ) (ξ : UnitAddCircle) :
    oneVarEval r (fun l => c * (V l - V' l)) ξ = c * (oneVarEval r V ξ - oneVarEval r V' ξ) := by
  unfold oneVarEval
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `‖c (V - V')‖₁ ≤ |c| (‖V‖₁ + ‖V'‖₁)`. -/
theorem oneVarNorm_const_mul_sub_le (r : ℕ) (c : ℂ) (V V' : ℤ → ℂ) :
    oneVarNorm r (fun l => c * (V l - V' l)) ≤ ‖c‖ * (oneVarNorm r V + oneVarNorm r V') := by
  unfold oneVarNorm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

/-- The terms of `∑_{g ∈ G} V_g^{(g)}` are monomials `h X^g` with `|h| ≤ r`; they lie in
`ℛ_n(k, r)` for `k ≥ 1`. -/
theorem mem_classR_of_mem_support_sum_ofOneVar {r k : ℕ} (hk : 1 ≤ k) (G : Finset (ZMod n))
    (V : ZMod n → ℤ → ℂ) {W : CyclicPoly n}
    (hW : W ∈ (∑ g ∈ G, TrigPoly.ofOneVar r (V g) g).coeff.support) : W ∈ classR n k r := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at hW
  obtain ⟨g, -, hW'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hW)
  obtain ⟨h, hh, rfl⟩ := mem_support_ofOneVar hW'
  refine ⟨(numTerms_monomial_le g h).trans hk, fun a => ?_⟩
  unfold monomial
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.mem_Icc] at hh
  split_ifs
  · rw [abs_le]; constructor <;> omega
  · simp

namespace DigitsSetup

variable {α : Type*} (S : DigitsSetup p n α)

/-- **Comparison with the uniform distribution for the largest digits** (write-up:
`eq:uniformdigits` in proof of `prop:digits`(b)).  For `J ⊆ ℤ/nℤ` with `j` elements,
`1 ≤ j ≤ k`:
`|ℙ(Y_i ≥ p-3 for all i ∈ J) - ϱ| ≤ 4j M^{j-1}/(r+1) + (2j+1) M^j κ`.
(Proof: the trigonometric polynomials `P⁺ = ∏_t (V⁺)^{(g_t)}` and
`R = M^{j-1} ∑_t (V⁺ - V⁻)^{(g_t)}`, `g_t = -1 - i_t`, satisfy `eq:arcsandwich`; apply
`lem:uniformcomparison`, `eq:gridmean` and `lem:arc`.) -/
theorem abs_prob_sub_topDigitDensity_le [NeZero n] [NeZero (p ^ n - 1)]
    (J : Finset (ZMod n)) (hJ1 : 1 ≤ J.card) (hJk : J.card ≤ S.k) :
    |S.Xi.prob (fun X => ∀ i ∈ J, p - 3 ≤ residueDigit p n (S.Y X) i) -
        topDigitDensity p n J| ≤
      4 * J.card * S.M ^ (J.card - 1) / ((S.r : ℝ) + 1) +
        (2 * J.card + 1) * S.M ^ J.card * S.κ := by
  have hp : 4 ≤ p := by have := S.eleven_le; omega
  have hp2 : 2 ≤ p := by omega
  have hr1 := S.one_le_r
  have hM1 : (1 : ℝ) ≤ S.M := le_trans (by norm_num) S.nine_le_M
  have hκ := S.κ_nonneg
  have hN0 : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hlam0 : (0 : ℝ) < 3 / p := by positivity
  have hlam1 : (3 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨U, hU⟩ := exists_isFracMajorant S.r hr1
  set lam : ℝ := 3 / p with hlam
  set j := J.card with hj
  set M := S.M with hMdef
  have hM0 : (0 : ℝ) ≤ M := by linarith
  set Vp := arcUpper U lam with hVp
  set Vm := arcLower U lam with hVm
  have hVpR := isRealOneVarPoly_arcUpper hU lam
  have hVmR := isRealOneVarPoly_arcLower hU lam
  have hVpN : oneVarNorm S.r Vp ≤ M := oneVarNorm_arcUpper_le hr1 hU hlam0 hlam1
  have hVmN : oneVarNorm S.r Vm ≤ M := oneVarNorm_arcLower_le hr1 hU hlam0 hlam1
  have hreal : ∀ V, IsRealOneVarPoly S.r V → ∀ x,
      oneVarEval S.r V x = ((oneVarEval S.r V x).re : ℂ) :=
    fun V hV x => Complex.ext (by simp) (by simp [hV.im_eval x])
  -- the places `g = -1 - i`
  set G := J.image (fun i : ZMod n => -1 - i) with hG
  have hinj : Set.InjOn (fun i : ZMod n => -1 - i) J := fun a _ b _ h => by simpa using h
  have hGcard : G.card = j := Finset.card_image_of_injOn hinj
  -- the polynomials `P⁺` and `R`
  set c : ℂ := ((M ^ (j - 1) : ℝ) : ℂ) with hc
  set Pp : TrigPoly n := ∏ g ∈ G, ofOneVar S.r Vp g with hPp
  set R : TrigPoly n := ∑ g ∈ G, ofOneVar S.r (fun l => c * (Vp l - Vm l)) g with hR
  set BP : Torus n → ℝ := fun u => ∏ g ∈ G, (oneVarEval S.r Vp (u g)).re with hBP
  set BR : Torus n → ℝ := fun u => M ^ (j - 1) *
    ∑ g ∈ G, ((oneVarEval S.r Vp (u g)).re - (oneVarEval S.r Vm (u g)).re) with hBR
  set F : Torus n → ℝ := fun u => ∏ g ∈ G, arcIndicator lam (u g) with hF
  have hvalP : ∀ u, Pp.eval u = ((BP u : ℝ) : ℂ) := by
    intro u
    rw [hPp, TrigPoly.eval_finset_prod, hBP, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun g _ => by rw [(ofOneVar_spec _ _ _).1, ← hreal Vp hVpR]
  have hvalR : ∀ u, R.eval u = ((BR u : ℝ) : ℂ) := by
    intro u
    rw [hR, eval_finset_sum, hBR]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [(ofOneVar_spec _ _ _).1, oneVarEval_const_mul_sub, ← hreal Vp hVpR, ← hreal Vm hVmR, hc]
    push_cast
    ring
  -- the sandwich `eq:arcsandwich`
  have hsand : ∀ u, BP u - BR u ≤ F u ∧ F u ≤ BP u := by
    intro u
    have hb : ∀ g ∈ G, arcIndicator lam (u g) ≤ (oneVarEval S.r Vp (u g)).re ∧
        (oneVarEval S.r Vp (u g)).re ≤ M := fun g _ =>
      ⟨arcIndicator_le_arcUpper hU hlam0 hlam1 _,
        ((Complex.re_le_norm _).trans (norm_oneVarEval_le_oneVarNorm _ _)).trans hVpN⟩
    have ha : ∀ g ∈ G, 0 ≤ arcIndicator lam (u g) ∧ arcIndicator lam (u g) ≤ 1 := fun g _ => by
      unfold arcIndicator; split_ifs <;> norm_num
    obtain ⟨h0, h1⟩ := prod_sub_prod_le G hM1 ha hb
    rw [hGcard] at h1
    refine ⟨?_, by simp only [hBP, hF]; linarith⟩
    have h2 : ∑ g ∈ G, ((oneVarEval S.r Vp (u g)).re - arcIndicator lam (u g)) ≤
        ∑ g ∈ G, ((oneVarEval S.r Vp (u g)).re - (oneVarEval S.r Vm (u g)).re) :=
      Finset.sum_le_sum fun g _ => by
        have := arcLower_le_arcIndicator hU hlam0 hlam1 (u g); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hM0 (j - 1))
    simp only [hBP, hBR, hF]
    linarith
  -- `F(x(y))` is the indicator of the event
  have hFind : ∀ y : ZMod (p ^ n - 1), (∀ i ∈ J, p - 3 ≤ residueDigit p n y i) →
      F (toConfig p n y) = 1 := by
    intro y hall
    simp only [hF, hG]
    rw [Finset.prod_image hinj]
    refine Finset.prod_eq_one fun i hi => ?_
    unfold arcIndicator
    rw [ite_eq_left ((le_residueDigit_iff_le_frac hp y i).mp (hall i hi))]
  have hFind0 : ∀ y : ZMod (p ^ n - 1), ¬ (∀ i ∈ J, p - 3 ≤ residueDigit p n y i) →
      F (toConfig p n y) = 0 := by
    intro y hall
    simp only [not_forall] at hall
    obtain ⟨i, hi, hlt⟩ := hall
    simp only [hF, hG]
    rw [Finset.prod_image hinj]
    refine Finset.prod_eq_zero hi ?_
    unfold arcIndicator
    rw [ite_eq_right (fun h => hlt ((le_residueDigit_iff_le_frac hp y i).mpr h))]
  have hprob : S.Xi.prob (fun X => ∀ i ∈ J, p - 3 ≤ residueDigit p n (S.Y X) i) =
      S.Xi.expect (fun X => F (toConfig p n (S.Y X))) := by
    unfold FinDist.prob
    congr 1
    funext X
    by_cases h : ∀ i ∈ J, p - 3 ≤ residueDigit p n (S.Y X) i
    · rw [hFind _ h]; exact ite_eq_left h
    · rw [hFind0 _ h]; exact ite_eq_right h
  have hρ : topDigitDensity p n J =
      ((p ^ n - 1 : ℕ) : ℝ)⁻¹ * ∑ z : ZMod (p ^ n - 1), F (toConfig p n z) := by
    unfold topDigitDensity
    rw [Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : ∀ i ∈ J, p - 3 ≤ residueDigit p n z i
    · rw [hFind _ h, ite_eq_left h, Nat.cast_one]
    · rw [hFind0 _ h, ite_eq_right h, Nat.cast_zero]
  -- the supports
  have hPsupp : ∀ W ∈ Pp.coeff.support, W ∈ classR n S.k S.r := fun W hW =>
    classR_mono (by rw [hGcard]; exact hJk) le_rfl
      (mem_classR_of_mem_support_prod_ofOneVar G (fun _ => Vp) hW)
  have hRsupp : ∀ W ∈ R.coeff.support, W ∈ classR n S.k S.r := fun W hW =>
    mem_classR_of_mem_support_sum_ofOneVar S.one_le_k G _ hW
  -- the norms
  have hnP : Pp.norm1 ≤ M ^ j := by
    refine (TrigPoly.norm1_finset_prod_le G _).trans ?_
    rw [← hGcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun g _ => norm1_nonneg _)
      fun g _ => ((ofOneVar_spec _ _ _).2.2).trans hVpN
  have hnR : R.norm1 ≤ 2 * j * M ^ j := by
    refine (norm1_sum_le G _).trans ?_
    have hterm : ∀ g ∈ G, (ofOneVar S.r (fun l => c * (Vp l - Vm l)) g).norm1 ≤
        M ^ (j - 1) * (2 * M) := fun g _ => by
      refine ((ofOneVar_spec _ _ _).2.2).trans ?_
      refine (oneVarNorm_const_mul_sub_le S.r c Vp Vm).trans ?_
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM0 _)]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hM0 _)
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, hGcard, nsmul_eq_mul]
    have : M ^ (j - 1) * M = M ^ j := by rw [← pow_succ, Nat.sub_add_cancel hJ1]
    calc (j : ℝ) * (M ^ (j - 1) * (2 * M)) = 2 * j * (M ^ (j - 1) * M) := by ring
      _ = 2 * j * M ^ j := by rw [this]
  -- comparison with the uniform distribution, real parts
  set N := ((p ^ n - 1 : ℕ) : ℝ) with hN
  set EP := S.Xi.expect (fun X => BP (toConfig p n (S.Y X))) with hEP
  set ER := S.Xi.expect (fun X => BR (toConfig p n (S.Y X))) with hER
  set Pbar := N⁻¹ * ∑ z : ZMod (p ^ n - 1), BP (toConfig p n z) with hPbar
  set Rbar := N⁻¹ * ∑ z : ZMod (p ^ n - 1), BR (toConfig p n z) with hRbar
  have hcmp : ∀ (P : TrigPoly n) (B : Torus n → ℝ), (∀ u, P.eval u = ((B u : ℝ) : ℂ)) →
      (∀ W ∈ P.coeff.support, W ∈ classR n S.k S.r) →
      |S.Xi.expect (fun X => B (toConfig p n (S.Y X))) -
        N⁻¹ * ∑ z : ZMod (p ^ n - 1), B (toConfig p n z)| ≤ S.κ * P.norm1 := by
    intro P B hPB hsupp
    have h := S.norm_expect_eval_sub_mean_le P hsupp
    simp only [hPB, FinDist.expect_ofReal] at h
    rw [show ((p ^ n - 1 : ℕ) : ℂ) = ((N : ℝ) : ℂ) by rw [hN]; push_cast; rfl] at h
    rw [show ((N : ℂ))⁻¹ * ∑ z : ZMod (p ^ n - 1), ((B (toConfig p n z) : ℝ) : ℂ) =
      ((N⁻¹ * ∑ z : ZMod (p ^ n - 1), B (toConfig p n z) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have h1 : |EP - Pbar| ≤ S.κ * M ^ j :=
    (hcmp Pp BP hvalP hPsupp).trans (mul_le_mul_of_nonneg_left hnP hκ)
  have h2 : |ER - Rbar| ≤ S.κ * (2 * j * M ^ j) :=
    (hcmp R BR hvalR hRsupp).trans (mul_le_mul_of_nonneg_left hnR hκ)
  -- the mean of `R`
  have h3 : Rbar ≤ 4 * j * M ^ (j - 1) / ((S.r : ℝ) + 1) := by
    have hmean : ((Rbar : ℝ) : ℂ) = ∑ g ∈ G, c * (Vp 0 - Vm 0) := by
      have e1 : ((Rbar : ℝ) : ℂ) =
          ((N : ℝ) : ℂ)⁻¹ * ∑ z : ZMod (p ^ n - 1), R.eval (toConfig p n z) := by
        simp only [hvalR, hRbar]; push_cast; rfl
      rw [e1, hR]
      simp only [eval_finset_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [(ofOneVar_spec _ _ _).1]
      have := mean_oneVarEval_toConfig hp2 S.r_lt (fun l => c * (Vp l - Vm l)) g
      rw [show ((p ^ n - 1 : ℕ) : ℂ) = ((N : ℝ) : ℂ) by rw [hN]; push_cast; rfl] at this
      exact this
    have hre := congrArg Complex.re hmean
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    have hterm : ∀ g ∈ G, (c * (Vp 0 - Vm 0)).re = M ^ (j - 1) * ((Vp 0).re - (Vm 0).re) :=
      fun g _ => by rw [hc, Complex.re_ofReal_mul, Complex.sub_re]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hGcard, nsmul_eq_mul] at hre
    have hb := arcUpper_zero_sub_arcLower_zero_le hU lam
    rw [hre]
    have : (j : ℝ) * (M ^ (j - 1) * ((Vp 0).re - (Vm 0).re)) ≤
        (j : ℝ) * (M ^ (j - 1) * (4 / ((S.r : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (pow_nonneg hM0 _))
        (Nat.cast_nonneg _)
    calc (j : ℝ) * (M ^ (j - 1) * ((Vp 0).re - (Vm 0).re))
        ≤ (j : ℝ) * (M ^ (j - 1) * (4 / ((S.r : ℝ) + 1))) := this
      _ = 4 * j * M ^ (j - 1) / ((S.r : ℝ) + 1) := by ring
  -- the sandwich in expectation and on average
  have h4 : EP - ER ≤ S.Xi.expect (fun X => F (toConfig p n (S.Y X))) ∧
      S.Xi.expect (fun X => F (toConfig p n (S.Y X))) ≤ EP := by
    constructor
    · have := FinDist.expect_mono S.Xi (f := fun X => BP (toConfig p n (S.Y X)) +
          (-1) * BR (toConfig p n (S.Y X))) (g := fun X => F (toConfig p n (S.Y X)))
        (fun X _ => by have := (hsand (toConfig p n (S.Y X))).1; linarith)
      rw [FinDist.expect_add, FinDist.expect_const_mul] at this
      linarith
    · exact FinDist.expect_mono S.Xi fun X _ => (hsand _).2
  have h5 : Pbar - Rbar ≤ topDigitDensity p n J ∧ topDigitDensity p n J ≤ Pbar := by
    rw [hρ]
    have hNi : 0 ≤ N⁻¹ := inv_nonneg.mpr hN0.le
    constructor
    · have := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset (ZMod (p ^ n - 1)))) =>
        (hsand (toConfig p n z)).1
      rw [Finset.sum_sub_distrib] at this
      have := mul_le_mul_of_nonneg_left this hNi
      rw [mul_sub] at this
      exact this
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => (hsand _).2) hNi
  rw [hprob, abs_le]
  rw [abs_le] at h1 h2
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3, h4.1, h4.2, h5.1, h5.2]

/-- **The largest digits at `j` places** (write-up: `prop:digits`(b)).  For
`J ⊆ ℤ/nℤ` with `j` elements, `1 ≤ j ≤ k`:
`|ℙ(Y_i ≥ p - 3 for all i ∈ J) - (3/p)^j| ≤ δ_j`. -/
theorem abs_prob_top_digits_sub_le [NeZero n] [NeZero (p ^ n - 1)] (J : Finset (ZMod n))
    (hJ1 : 1 ≤ J.card) (hJk : J.card ≤ S.k) :
    |S.Xi.prob (fun X => ∀ i ∈ J, p - 3 ≤ residueDigit p n (S.Y X) i) -
        (3 / (p : ℝ)) ^ J.card| ≤ S.δ J.card := by
  have hp : 4 ≤ p := by have := S.eleven_le; omega
  have h1 := S.abs_prob_sub_topDigitDensity_le J hJ1 hJk
  have h2 := topDigitDensity_bounds hp J
  unfold δ
  have : |(3 / (p : ℝ)) ^ J.card - topDigitDensity p n J| ≤ 1 / ((p ^ n - 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  calc |S.Xi.prob (fun X => ∀ i ∈ J, p - 3 ≤ residueDigit p n (S.Y X) i) -
        (3 / (p : ℝ)) ^ J.card|
      ≤ |S.Xi.prob (fun X => ∀ i ∈ J, p - 3 ≤ residueDigit p n (S.Y X) i) -
          topDigitDensity p n J| + |topDigitDensity p n J - (3 / (p : ℝ)) ^ J.card| :=
        abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (topDigitDensity p n J)]; linarith

end DigitsSetup

end DembowskiOstrom
