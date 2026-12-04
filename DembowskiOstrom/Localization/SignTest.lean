module

public import DembowskiOstrom.Localization.PiElement
public import DembowskiOstrom.Localization.Cosine

@[expose] public section

/-!
# The sign test

Write-up: `localization.tex`, Section "A sign test" (`sec:signtest`), `lem:signtest`
(with `eq:inversion` and `eq:roundedcos`).

The proof is split into three steps:
* Step A (`sum_evalC_mul_pow_eq` = `eq:inversion`, `exists_max_evalC`,
  `isUnit_of_evalC_piElem_mul_ne_zero`): the point `ζ₀^{-u}` where `|W|` is maximal;
  it is a primitive root, so `u` is a unit of `ℤ/Rℤ`.
* Step B (`exists_roundedCosineMultiplier` = `eq:roundedcos`): the multiplier `Q` with
  rounded cosine coefficients.
* Step C (`negCount_gammaSum_ge`): counting negative coefficients with `lem:cosine`(b).

`ζ₀ = exp(2πi/R)` is `rootR R` (Mathlib: `Complex.isPrimitiveRoot_exp`).
-/

namespace DembowskiOstrom.Localization

open CyclicPoly Real

variable {R : ℕ}

/-- `ζ₀ = exp(2πi/R)`, a primitive `R`-th root of unity (write-up: proof of
`lem:signtest`). -/
noncomputable def rootR (R : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / R)

/-- `ζ₀` is a primitive `R`-th root of unity. -/
theorem rootR_isPrimitiveRoot [NeZero R] : IsPrimitiveRoot (rootR R) R :=
  Complex.isPrimitiveRoot_exp R (NeZero.ne R)

/-- `ζ₀^R = 1`. -/
theorem rootR_pow_self [NeZero R] : rootR R ^ R = 1 :=
  rootR_isPrimitiveRoot.pow_eq_one

/-- `|ζ₀^k| = 1`. -/
theorem norm_rootR_pow [NeZero R] (k : ℕ) : ‖rootR R ^ k‖ = 1 := by
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one rootR_pow_self (NeZero.ne R), one_pow]

/-- `Re ζ₀^m = cos(2πm/R)`. -/
theorem re_rootR_pow (m : ℕ) : (rootR R ^ m).re = cos (2 * π * m / R) := by
  rw [rootR, ← Complex.exp_nat_mul,
    show (m : ℂ) * (2 * π * Complex.I / R) = ((2 * π * m / R : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `G(x) = ∑_{q ∈ ℤ/Rℤ} G_q x^{⟨q⟩}`. -/
theorem evalC_eq_sum [NeZero R] (W : CyclicPoly R) (x : ℂ) :
    evalC W x = ∑ q : ZMod R, (W.coeff q : ℂ) * x ^ q.val := by
  rw [evalC, Finsupp.sum_fintype _ _ (by simp)]

/-- Sums over `ℤ/Rℤ` of functions of `⟨u⟩` as sums over `0 ≤ k < R`. -/
theorem sum_zmod_val [NeZero R] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ u : ZMod R, f u.val = ∑ k ∈ Finset.range R, f k := by
  refine Finset.sum_nbij' (fun u ↦ u.val) (fun k ↦ (k : ZMod R)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    simpa using ZMod.val_lt a
  · intro j _
    simp
  · intro a _
    simp
  · intro j hj
    rw [Finset.mem_range] at hj
    simp [ZMod.val_cast_of_lt hj]
  · intro a _
    rfl

/-- Orthogonality: `∑_u ζ₀^{⟨u d⟩} = R` if `d = 0` and `0` otherwise. -/
theorem sum_rootR_pow_val_mul [NeZero R] (d : ZMod R) :
    ∑ u : ZMod R, rootR R ^ (u * d).val = if d = 0 then (R : ℂ) else 0 := by
  have hR : 0 < R := NeZero.pos R
  split_ifs with hd
  · subst hd
    simp [ZMod.card]
  · have hω : ∀ u : ZMod R, rootR R ^ (u * d).val = (rootR R ^ d.val) ^ u.val := fun u ↦ by
      rw [mul_comm, pow_val_mul hR rootR_pow_self]
    simp_rw [hω]
    rw [sum_zmod_val (fun k ↦ (rootR R ^ d.val) ^ k)]
    have hne : rootR R ^ d.val ≠ 1 :=
      rootR_isPrimitiveRoot.pow_ne_one_of_pos_of_lt (by rwa [Ne, ZMod.val_eq_zero])
        (ZMod.val_lt d)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm d.val R, pow_mul, rootR_pow_self, one_pow,
      sub_self, zero_div]

/-- **Fourier inversion on `ℤ/Rℤ`** (write-up: `eq:inversion`):
`∑_u W(ζ₀^{-u}) ζ₀^{uq} = R W_q`. -/
theorem sum_evalC_mul_pow_eq [NeZero R] (W : CyclicPoly R) (q : ZMod R) :
    ∑ u : ZMod R, evalC W (rootR R ^ (-u).val) * rootR R ^ (u * q).val =
      (R : ℂ) * (W.coeff q : ℂ) := by
  have hR : 0 < R := NeZero.pos R
  have hζ : rootR R ^ R = 1 := rootR_pow_self
  calc ∑ u : ZMod R, evalC W (rootR R ^ (-u).val) * rootR R ^ (u * q).val
      = ∑ u : ZMod R, ∑ q' : ZMod R, (W.coeff q' : ℂ) * rootR R ^ (u * (q - q')).val := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [evalC_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [← pow_val_mul hR hζ, mul_assoc, ← pow_val_add hR hζ,
          show -u * q' + u * q = u * (q - q') by ring]
    _ = ∑ q' : ZMod R, (W.coeff q' : ℂ) * ∑ u : ZMod R, rootR R ^ (u * (q - q')).val := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ q' : ZMod R, if q = q' then (R : ℂ) * (W.coeff q' : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [sum_rootR_pow_val_mul]
        by_cases h : q = q'
        · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h]
          ring
        · rw [ite_eq_right (fun h' ↦ h (sub_eq_zero.mp h')), ite_eq_right h, mul_zero]
    _ = (R : ℂ) * (W.coeff q : ℂ) := by
        rw [Finset.sum_ite_eq]
        simp

/-- **Step A of the proof of `lem:signtest`** (write-up: step in proof of
`lem:signtest`): for `W ≠ 0` there is `u` such that `D = |W(ζ₀^{-u})|` is the largest of
the numbers `|W(ζ₀^{-u'})|`; then `D > 0` and `‖W‖₁ ≤ R D`. -/
theorem exists_max_evalC [NeZero R] {W : CyclicPoly R} (hW : W ≠ 0) :
    ∃ u : ZMod R,
      (∀ u' : ZMod R, ‖evalC W (rootR R ^ (-u').val)‖ ≤ ‖evalC W (rootR R ^ (-u).val)‖) ∧
      0 < ‖evalC W (rootR R ^ (-u).val)‖ ∧
      (l1Norm W : ℝ) ≤ R * ‖evalC W (rootR R ^ (-u).val)‖ := by
  have hR : 0 < R := NeZero.pos R
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ
    (fun u : ZMod R ↦ ‖evalC W (rootR R ^ (-u).val)‖) Finset.univ_nonempty
  have hmax : ∀ u' : ZMod R, ‖evalC W (rootR R ^ (-u').val)‖ ≤
      ‖evalC W (rootR R ^ (-u).val)‖ := fun u' ↦ hu u' (Finset.mem_univ _)
  have hcoef : ∀ q : ZMod R, |(W.coeff q : ℝ)| ≤ ‖evalC W (rootR R ^ (-u).val)‖ := by
    intro q
    have h := congrArg (fun z : ℂ ↦ ‖z‖) (sum_evalC_mul_pow_eq W q)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at h
    have hle : ‖∑ u' : ZMod R, evalC W (rootR R ^ (-u').val) * rootR R ^ (u' * q).val‖ ≤
        R * ‖evalC W (rootR R ^ (-u).val)‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ u' : ZMod R, ‖evalC W (rootR R ^ (-u').val) * rootR R ^ (u' * q).val‖
          ≤ ∑ _u' : ZMod R, ‖evalC W (rootR R ^ (-u).val)‖ :=
            Finset.sum_le_sum fun u' _ ↦ by rw [norm_mul, norm_rootR_pow, mul_one]; exact hmax u'
        _ = R * ‖evalC W (rootR R ^ (-u).val)‖ := by simp [ZMod.card]
    rw [h] at hle
    exact le_of_mul_le_mul_left hle hRpos
  have hl1 : (l1Norm W : ℝ) ≤ R * ‖evalC W (rootR R ^ (-u).val)‖ := by
    rw [l1Norm_eq_sum_of_subset W (Finset.subset_univ _), Nat.cast_sum]
    calc ∑ q : ZMod R, ((W.coeff q).natAbs : ℝ)
        = ∑ q : ZMod R, |(W.coeff q : ℝ)| :=
          Finset.sum_congr rfl fun q _ ↦ by rw [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ ∑ _q : ZMod R, ‖evalC W (rootR R ^ (-u).val)‖ :=
          Finset.sum_le_sum fun q _ ↦ hcoef q
      _ = R * ‖evalC W (rootR R ^ (-u).val)‖ := by simp [ZMod.card]
  refine ⟨u, hmax, ?_, hl1⟩
  rcases (norm_nonneg (evalC W (rootR R ^ (-u).val))).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hW
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)
    have h1 := hcoef q
    rw [← h] at h1
    have h2 : (W.coeff q : ℝ) = 0 := abs_nonpos_iff.mp h1
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact_mod_cast h2

/-- **Step A, the maximizing point is primitive** (write-up: step in proof of
`lem:signtest`): if `(Π P)(ζ₀^{-u}) ≠ 0`, then `ζ₀^{-u}` is primitive by `eq:Pivalues`,
so `u` is a unit of `ℤ/Rℤ`. -/
theorem isUnit_of_evalC_piElem_mul_ne_zero [NeZero R] {P : CyclicPoly R} {u : ZMod R}
    (h : evalC (piElem R * P) (rootR R ^ (-u).val) ≠ 0) : IsUnit u := by
  have hR : 0 < R := NeZero.pos R
  have hx : (rootR R ^ (-u).val) ^ R = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, rootR_pow_self, one_pow]
  rw [evalC_mul hR hx] at h
  have hprim := (evalC_piElem_ne_zero_iff hR hx).mp (left_ne_zero_of_mul h)
  have hcop : Nat.Coprime (-u).val R := (rootR_isPrimitiveRoot.pow_iff_coprime hR _).mp hprim
  have hneg : IsUnit (-u) := by
    rw [← ZMod.natCast_zmod_val (-u)]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
  simpa using hneg.neg

/-- **Step B of the proof of `lem:signtest`: rounded cosines** (write-up:
`eq:roundedcos`).  Let `D = |W(ζ₀^{-u})|` with `‖W‖₁ ≤ R D`.  There is `Q ∈ ℛ'` with
`‖Q‖₁ ≤ R³` (its coefficients are the integers nearest to
`R² Re(e^{iϑ₀} ζ₀^{uq})`) such that `|(QW)_q - R² D cos(2πuq/R)| ≤ R D / 2` for all `q`. -/
theorem exists_roundedCosineMultiplier [NeZero R] (W : CyclicPoly R) (u : ZMod R)
    (hD : (l1Norm W : ℝ) ≤ R * ‖evalC W (rootR R ^ (-u).val)‖) :
    ∃ Q : CyclicPoly R, l1Norm Q ≤ R ^ 3 ∧ ∀ q : ZMod R,
      |((Q * W).coeff q : ℝ) -
          (R : ℝ) ^ 2 * ‖evalC W (rootR R ^ (-u).val)‖ * cos (2 * π * (u * q).val / R)| ≤
        R * ‖evalC W (rootR R ^ (-u).val)‖ / 2 := by
  have hR : 0 < R := NeZero.pos R
  have hζ : rootR R ^ R = 1 := rootR_pow_self
  set w := evalC W (rootR R ^ (-u).val) with hw
  set D := ‖w‖ with hDdef
  set e : ℂ := (starRingEnd ℂ) w / (D : ℂ) with he
  have hew : e * w = (D : ℂ) := by
    rcases eq_or_ne D 0 with h0 | h0
    · rw [he, h0]
      simp
    · have h0' : (D : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [he, div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) w), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_iff h0']
      push_cast
      ring
  have hen : ‖e‖ ≤ 1 := by
    rcases eq_or_ne D 0 with h0 | h0
    · rw [he, h0]
      simp
    · rw [he, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self h0]
  set c : ZMod R → ℝ := fun m ↦ (R : ℝ) ^ 2 * (e * rootR R ^ (u * m).val).re with hc
  set Qc : ZMod R → ℤ := fun m ↦ round (c m) with hQc
  have hcle : ∀ m, |c m| ≤ (R : ℝ) ^ 2 := fun m ↦ by
    simp only [hc]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_rootR_pow, mul_one]
    exact hen
  have hQround : ∀ m, |((Qc m : ℤ) : ℝ) - c m| ≤ 1 / 2 := fun m ↦ by
    rw [abs_sub_comm]
    exact abs_sub_round (c m)
  have hQle : ∀ m, |Qc m| ≤ (R : ℤ) ^ 2 := fun m ↦ by
    have h1 := abs_le.mp (hQround m)
    have h2 := abs_le.mp (hcle m)
    have a1 : ((Qc m : ℤ) : ℝ) < ((R ^ 2 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have a2 : ((-(R : ℤ) ^ 2 - 1 : ℤ) : ℝ) < ((Qc m : ℤ) : ℝ) := by push_cast; linarith
    have b1 : Qc m < (R : ℤ) ^ 2 + 1 := by exact_mod_cast a1
    have b2 : -(R : ℤ) ^ 2 - 1 < Qc m := by exact_mod_cast a2
    exact abs_le.mpr ⟨by linarith [Int.sub_one_lt_iff.mp b2], Int.lt_add_one_iff.mp b1⟩
  let Q : CyclicPoly R := AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm Qc)
  have hQcoeff : ∀ m, Q.coeff m = Qc m := fun m ↦ by simp [Q]
  have hQl1 : l1Norm Q ≤ R ^ 3 := by
    rw [l1Norm_eq_sum_of_subset Q (Finset.subset_univ _)]
    calc ∑ m : ZMod R, (Q.coeff m).natAbs ≤ ∑ _m : ZMod R, R ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [hQcoeff]
            have h1 : ((Qc m).natAbs : ℤ) ≤ (R : ℤ) ^ 2 := by
              rw [Int.natCast_natAbs]
              exact hQle m
            exact_mod_cast h1
      _ = R ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
          ring
  have hQW : ∀ q, ((Q * W).coeff q : ℝ) = ∑ q' : ZMod R, (Qc (q - q') : ℝ) * (W.coeff q' : ℝ) :=
    fun q ↦ by
      rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
      push_cast
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [hQcoeff, sub_eq_add_neg]
  have hkey : ∀ q, ∑ q' : ZMod R, c (q - q') * (W.coeff q' : ℝ) =
      (R : ℝ) ^ 2 * D * cos (2 * π * (u * q).val / R) := fun q ↦ by
    have hsum : ∑ q' : ZMod R, ((W.coeff q' : ℝ) : ℂ) * (e * rootR R ^ (u * (q - q')).val) =
        (D : ℂ) * rootR R ^ (u * q).val := by
      have hterm : ∀ q' : ZMod R, ((W.coeff q' : ℝ) : ℂ) * (e * rootR R ^ (u * (q - q')).val) =
          e * rootR R ^ (u * q).val * ((W.coeff q' : ℂ) * (rootR R ^ (-u).val) ^ q'.val) :=
        fun q' ↦ by
          rw [← pow_val_mul hR hζ, show u * (q - q') = u * q + -u * q' by ring,
            pow_val_add hR hζ]
          push_cast
          ring
      rw [Finset.sum_congr rfl fun q' _ ↦ hterm q', ← Finset.mul_sum, ← evalC_eq_sum, ← hw,
        mul_comm e, mul_assoc, hew]
      ring
    have hre := congrArg Complex.re hsum
    rw [Complex.re_sum] at hre
    simp only [Complex.re_ofReal_mul] at hre
    rw [re_rootR_pow] at hre
    calc ∑ q' : ZMod R, c (q - q') * (W.coeff q' : ℝ)
        = (R : ℝ) ^ 2 * ∑ q' : ZMod R, (W.coeff q' : ℝ) *
            (e * rootR R ^ (u * (q - q')).val).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          simp only [hc]
          ring
      _ = (R : ℝ) ^ 2 * D * cos (2 * π * (u * q).val / R) := by
          rw [hre]
          ring
  refine ⟨Q, hQl1, fun q ↦ ?_⟩
  rw [hQW, ← hkey q, ← Finset.sum_sub_distrib]
  calc |∑ q' : ZMod R, ((Qc (q - q') : ℝ) * (W.coeff q' : ℝ) - c (q - q') * (W.coeff q' : ℝ))|
      ≤ ∑ q' : ZMod R, |(W.coeff q' : ℝ)| / 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q' _ ↦ ?_)
        rw [← sub_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hQround _) (abs_nonneg _)).trans_eq (by ring)
    _ = (l1Norm W : ℝ) / 2 := by
        rw [l1Norm_eq_sum_of_subset W (Finset.subset_univ _), Nat.cast_sum]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ R * D / 2 := by linarith

/-- `∑_{1 ≤ j ≤ 4} f(j) = f(1) + f(2) + f(3) + f(4)`. -/
theorem sum_Icc_one_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]

/-- The coefficient of `T_j^{-1} H` at `Y^q` is `H_{jq}` for a unit `j`. -/
theorem coeff_conjR_inv {j : ZMod R} (hj : IsUnit j) (H : CyclicPoly R) (q : ZMod R) :
    (conjR j⁻¹ H).coeff q = H.coeff (j * q) := by
  have hinv : j⁻¹ * j = 1 := ZMod.inv_mul_of_unit j hj
  have hu' : IsUnit j⁻¹ := IsUnit.of_mul_eq_one _ hinv
  have := coeff_conjR_mul hu' H (j * q)
  rwa [← mul_assoc, hinv, one_mul] at this

/-- `cos(2π⟨j x⟩/R) = cos(j · 2π⟨x⟩/R)`. -/
theorem cos_val_natCast_mul [NeZero R] (j : ℕ) (x : ZMod R) :
    cos (2 * π * (((j : ZMod R) * x).val : ℝ) / R) = cos (j * (2 * π * (x.val : ℝ) / R)) := by
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  set a := j * x.val with ha
  have h1 : (j : ℝ) * (2 * π * (x.val : ℝ) / R) = 2 * π * (a : ℝ) / R := by
    rw [ha]
    push_cast
    ring
  have h2 : 2 * π * (a : ℝ) / R = 2 * π * ((a % R : ℕ) : ℝ) / R + ((a / R : ℕ) : ℝ) * (2 * π) := by
    conv_lhs => rw [← Nat.mod_add_div a R]
    push_cast
    field_simp
  rw [h1, h2, Real.cos_add_nat_mul_two_pi]

/-- **Step C of the proof of `lem:signtest`: counting signs** (write-up: step in proof of
`lem:signtest`).  If `R ≥ 2^50` is prime to `6`, `u` is a unit, `D > 0`, and
`|H_q - R² D cos(2πuq/R)| ≤ R D / 2` for all `q`, then at least `19R/25` coefficients of
`∑_j γ_j T_j^{-1} H` are negative (by `lem:cosine`(b)). -/
theorem negCount_gammaSum_ge (hR : 2 ^ 50 ≤ R) (hR6 : Nat.Coprime R 6) {u : ZMod R}
    (hu : IsUnit u) {D : ℝ} (hD : 0 < D) {H : CyclicPoly R}
    (hH : ∀ q : ZMod R,
      |(H.coeff q : ℝ) - (R : ℝ) ^ 2 * D * cos (2 * π * (u * q).val / R)| ≤ R * D / 2) :
    19 * R ≤ 25 * negCount (gammaSum H) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have : NeZero R := ⟨hR0.ne'⟩
  have h2 : Nat.Coprime 2 R := (Nat.Coprime.coprime_dvd_right (by norm_num) hR6).symm
  have h3 : Nat.Coprime 3 R := (Nat.Coprime.coprime_dvd_right (by norm_num) hR6).symm
  have hunit : ∀ j : ℕ, Nat.Coprime j R → IsUnit (j : ZMod R) := fun j hj ↦
    (ZMod.isUnit_iff_coprime j R).mpr hj
  have hu1 := hunit 1 (Nat.coprime_one_left R)
  have hu2 := hunit 2 h2
  have hu3 := hunit 3 h3
  have hu4 := hunit 4 (by simpa using Nat.Coprime.pow_left 2 h2)
  have hcoeff : ∀ q : ZMod R, ((gammaSum H).coeff q : ℝ) =
      3 * (H.coeff (((1 : ℕ) : ZMod R) * q) : ℝ) + 2 * (H.coeff (((2 : ℕ) : ZMod R) * q) : ℝ) +
        (H.coeff (((3 : ℕ) : ZMod R) * q) : ℝ) + 2 * (H.coeff (((4 : ℕ) : ZMod R) * q) : ℝ) := by
    intro q
    rw [gammaSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_Icc_one_four]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [coeff_conjR_inv hu1, coeff_conjR_inv hu2, coeff_conjR_inv hu3, coeff_conjR_inv hu4]
    simp only [gammaCoeff]
    push_cast
    ring
  set ϑ : ZMod R → ℝ := fun q ↦ 2 * π * ((u * q).val : ℝ) / R with hϑ
  have hj : ∀ (j : ℕ) (q : ZMod R),
      |(H.coeff ((j : ZMod R) * q) : ℝ) - (R : ℝ) ^ 2 * D * cos (j * ϑ q)| ≤ R * D / 2 :=
    fun j q ↦ by
      have := hH ((j : ZMod R) * q)
      rwa [show u * ((j : ZMod R) * q) = (j : ZMod R) * (u * q) by ring,
        cos_val_natCast_mul] at this
  have hneg : ∀ q : ZMod R, cosineTest (ϑ q) ≤ -(1 / 2 ^ 47) → (gammaSum H).coeff q < 0 := by
    intro q hf
    have h1 := abs_le.mp (hj 1 q)
    have h2 := abs_le.mp (hj 2 q)
    have h3 := abs_le.mp (hj 3 q)
    have h4 := abs_le.mp (hj 4 q)
    have hc := hcoeff q
    push_cast at h1 h2 h3 h4 hc
    simp only [one_mul] at h1 hc
    rw [cosineTest] at hf
    have hRD : 0 ≤ (R : ℝ) ^ 2 * D := by positivity
    have hf' := mul_le_mul_of_nonneg_left hf hRD
    have hbig : 4 * (R : ℝ) * D < (R : ℝ) ^ 2 * D * (1 / 2 ^ 47) := by
      have hR' : (2 : ℝ) ^ 50 ≤ R := by exact_mod_cast hR
      have hRD' : (0 : ℝ) < R * D := by positivity
      have : (8 : ℝ) ≤ R * (1 / 2 ^ 47) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      nlinarith
    have : ((gammaSum H).coeff q : ℝ) < 0 := by
      rw [hc]
      linarith
    exact_mod_cast this
  have hcard : ((Finset.range R).filter fun k : ℕ ↦ cosineTest (2 * π * k / R) ≤ -(1 / 2 ^ 47)).card
      ≤ negCount (gammaSum H) := by
    unfold negCount
    have huinv : u * u⁻¹ = 1 := ZMod.mul_inv_of_unit u hu
    refine Finset.card_le_card_of_injOn (fun k : ℕ ↦ u⁻¹ * (k : ZMod R)) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      have hval : (u * (u⁻¹ * (k : ZMod R))).val = k := by
        rw [← mul_assoc, huinv, one_mul, ZMod.val_cast_of_lt hk.1]
      have hlt := hneg (u⁻¹ * (k : ZMod R)) (by simp only [hϑ, hval]; exact hk.2)
      rw [Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff]
      exact ⟨hlt.ne, hlt⟩
    · intro k hk k' hk' h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
      have h' : (k : ZMod R) = (k' : ZMod R) := by
        have := congrArg (u * ·) h
        simpa [← mul_assoc, huinv] using this
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt hk.1, ZMod.val_cast_of_lt hk'.1] at this
  exact (card_cosineTest_le_ge (le_trans (by norm_num) hR)).trans
    (Nat.mul_le_mul_left 25 hcard)

/-- **Sign test** (write-up: `lem:signtest`).  Let `R ≥ 2^50` be prime to `6` and let
`P ∈ ℛ'` with `Π P ≠ 0`.  There is `Q ∈ ℛ'` with `‖Q‖₁ ≤ R³` such that at least `19R/25`
of the `R` coefficients of `∑_{j=1}^4 γ_j T_j^{-1}(Π Q P)` are negative.  (The write-up
assumes `R` prime to `6` throughout the section; it is needed for `T_2, T_3, T_4` to be
invertible.) -/
theorem exists_signTest (hR : 2 ^ 50 ≤ R) (hR6 : Nat.Coprime R 6) {P : CyclicPoly R}
    (hP : piElem R * P ≠ 0) :
    ∃ Q : CyclicPoly R, l1Norm Q ≤ R ^ 3 ∧ 19 * R ≤ 25 * negCount (gammaSum (piElem R * Q * P)) := by
  have : NeZero R := ⟨(lt_of_lt_of_le (by positivity) hR).ne'⟩
  obtain ⟨u, -, hDpos, hD⟩ := exists_max_evalC hP
  have hu : IsUnit u := isUnit_of_evalC_piElem_mul_ne_zero (norm_pos_iff.mp hDpos)
  obtain ⟨Q, hQ, hQW⟩ := exists_roundedCosineMultiplier (piElem R * P) u hD
  refine ⟨Q, hQ, ?_⟩
  rw [show piElem R * Q * P = Q * (piElem R * P) by ring]
  exact negCount_gammaSum_ge hR hR6 hu hDpos hQW

end DembowskiOstrom.Localization
