module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import DembowskiOstrom.Basic.Configurations

@[expose] public section

/-!
# Invertibility of the circulant of an admissible exponent

Write-up: `lifting.tex`, Section "Proof of the lifting theorem", proof of `thm:lifting`,
step "The circulant is invertible".

Let `C(X) = ∑_{a=0}^{n-1} c_a X^a`.  If `Γ = ∑ c_a S^a` is not invertible on `ℝ^{ℤ/nℤ}`, then
`C(ξ) = 0` for an `n`-th root of unity `ξ` (eigenvectors `(ξ^g)_g`); if `ξ` has order `k`,
then `Φ_k ∣ C` in `ℤ[X]`, so `Φ_k(p) ∣ C(p)`, and `Φ_k(p) ∣ p^n - 1`.  With
`d = C(p)` in `ℤ/N_nℤ` and (A2) `gcd(d, N_n) = 2` this contradicts `Φ_k(p) ≥ p - 1 ≥ 4`.
-/

namespace DembowskiOstrom

open Polynomial

/-- **The discrete Fourier transform diagonalises a circulant** (write-up: proof of
`thm:lifting`, step "The circulant is invertible": the vectors `(ξ^g)_g` are eigenvectors).
For `X : ℤ/nℤ → ℂ`, the Fourier coefficient at `k` of `ΓX` is `C(ψ(k)) X̂(k)`, written here
as `∑_j ψ(-jk) (ΓX)_j = (∑_a c_a ψ(ak)) X̂(k)` with `ψ = ZMod.stdAddChar`. -/
theorem sum_stdAddChar_mul_circulant {n : ℕ} [NeZero n] (c : ZMod n → ℤ) (X : ZMod n → ℂ)
    (k : ZMod n) :
    ∑ j, ZMod.stdAddChar (-(j * k)) * ∑ a, (c a : ℂ) * X (j + a) =
      (∑ a, (c a : ℂ) * ZMod.stdAddChar (a * k)) * ZMod.dft X k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ZMod.dft_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun j => ?_
  simp only [Equiv.coe_addRight, smul_eq_mul]
  have h : ZMod.stdAddChar (a * k) * ZMod.stdAddChar (-((j + a) * k)) =
      (ZMod.stdAddChar (-(j * k)) : ℂ) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  linear_combination (-(c a : ℂ) * X (j + a)) * h

/-- **Eigenvalues of a circulant** (write-up: proof of `thm:lifting`, step "The circulant
is invertible").  If `Γ = ∑_a c_a S^a` is not injective on `ℝ^{ℤ/nℤ}`, then
`C(ξ) = ∑_a c_a ξ^{⟨a⟩} = 0` for some `ξ ∈ ℂ` with `ξ^n = 1`. -/
theorem exists_root_of_unity_of_not_injective_circulant {n : ℕ} [NeZero n] (c : ZMod n → ℤ)
    (h : ¬ Function.Injective (circulant c : (ZMod n → ℝ) → (ZMod n → ℝ))) :
    ∃ ξ : ℂ, ξ ^ n = 1 ∧ ∑ a, (c a : ℂ) * ξ ^ a.val = 0 := by
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : ZMod n → ℝ, circulant c x = circulant c y ∧ x ≠ y := by
    simp only [Function.Injective, not_forall] at h
    obtain ⟨x, y, hxy, hne⟩ := h
    exact ⟨x, y, hxy, hne⟩
  set X : ZMod n → ℂ := fun g => ((x g - y g : ℝ) : ℂ) with hXdef
  have hX : X ≠ 0 := by
    intro h0
    apply hne
    funext g
    have := congrFun h0 g
    simp only [hXdef, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    linarith
  have hΓ : ∀ g, ∑ a, (c a : ℂ) * X (g + a) = 0 := by
    intro g
    have h1 := congrFun hxy g
    simp only [circulant, zsmul_eq_mul] at h1
    have h2 : ∑ a, (c a : ℝ) * (x (g + a) - y (g + a)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h1, sub_self]
    have h3 : ((∑ a, (c a : ℝ) * (x (g + a) - y (g + a)) : ℝ) : ℂ) = 0 := by
      rw [h2, Complex.ofReal_zero]
    simpa [hXdef] using h3
  obtain ⟨k, hk⟩ : ∃ k, ZMod.dft X k ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hX
    have : ZMod.dft X = 0 := funext hall
    exact (LinearEquiv.map_eq_zero_iff _).1 this
  refine ⟨ZMod.stdAddChar k, ?_, ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  · have key := sum_stdAddChar_mul_circulant c X k
    simp only [hΓ, mul_zero, Finset.sum_const_zero] at key
    have hC : ∑ a, (c a : ℂ) * ZMod.stdAddChar (a * k) = 0 :=
      (mul_eq_zero.1 key.symm).resolve_right hk
    rw [← hC]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- **The `k`-th cyclotomic polynomial divides every integer polynomial vanishing at a
primitive `k`-th root of unity** (write-up: proof of `thm:lifting`: `Φ_k` is monic and the
minimal polynomial of `ξ`). -/
theorem cyclotomic_dvd_of_aeval_eq_zero {k : ℕ} (hk : 0 < k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {P : ℤ[X]} (hP : aeval ξ P = 0) : cyclotomic k ℤ ∣ P := by
  rw [cyclotomic_eq_minpoly hξ hk]
  exact minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hk) hP

/-- **A cyclotomic factor** (write-up: proof of `thm:lifting`, step "The circulant is
invertible").  If `C(ξ) = 0` for an `n`-th root of unity `ξ` of order `k`, then `Φ_k(p)`
divides both `C(p) = ∑_a c_a p^{⟨a⟩}` and `p^n - 1`. -/
theorem exists_cyclotomic_eval_dvd {n : ℕ} [NeZero n] (c : ZMod n → ℤ) {ξ : ℂ}
    (hξ : ξ ^ n = 1) (hC : ∑ a, (c a : ℂ) * ξ ^ a.val = 0) (p : ℤ) :
    ∃ k : ℕ, 0 < k ∧ k ∣ n ∧ (cyclotomic k ℤ).eval p ∣ ∑ a, c a * p ^ a.val ∧
      (cyclotomic k ℤ).eval p ∣ p ^ n - 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hfin : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hξ⟩
  refine ⟨orderOf ξ, hfin.orderOf_pos, orderOf_dvd_of_pow_eq_one hξ, ?_, ?_⟩
  · set P : ℤ[X] := ∑ a : ZMod n, C (c a) * X ^ a.val with hPdef
    have hP : aeval ξ P = 0 := by
      rw [← hC, hPdef, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    have := eval_dvd (x := p) (cyclotomic_dvd_of_aeval_eq_zero hfin.orderOf_pos
      (IsPrimitiveRoot.orderOf ξ) hP)
    simpa [hPdef, eval_finsetSum] using this
  · have hP : aeval ξ ((X : ℤ[X]) ^ n - 1) = 0 := by simp [hξ]
    have := eval_dvd (x := p) (cyclotomic_dvd_of_aeval_eq_zero hfin.orderOf_pos
      (IsPrimitiveRoot.orderOf ξ) hP)
    simpa using this

/-- **Size of `Φ_k(p)`** (write-up: proof of `thm:lifting`: `Φ_k(p) = ∏ (p - ξ')` with
`|p - ξ'| ≥ p - 1`).  For `k ≥ 1` and `p ≥ 2`, `Φ_k(p) ≥ p - 1`. -/
theorem sub_one_le_cyclotomic_eval {k : ℕ} (hk : 0 < k) {p : ℤ} (hp : 2 ≤ p) :
    p - 1 ≤ (cyclotomic k ℤ).eval p := by
  have hq : (1 : ℝ) < p := by exact_mod_cast (by omega : (1 : ℤ) < p)
  have hq2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 := sub_one_pow_totient_le_cyclotomic_eval hq k
  have h2 : ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) ^ Nat.totient k :=
    le_self_pow₀ (by linarith) (Nat.totient_pos.2 hk).ne'
  have h3 : eval (p : ℝ) (cyclotomic k ℝ) = ((eval p (cyclotomic k ℤ) : ℤ) : ℝ) :=
    cyclotomic.eval_apply p k (Int.castRingHom ℝ)
  have : ((p - 1 : ℤ) : ℝ) ≤ ((eval p (cyclotomic k ℤ) : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- **The circulant of an admissible exponent is invertible** (write-up: proof of
`thm:lifting`, step "The circulant is invertible").  Let `p ≥ 5` be prime, `n ≥ 1`, and
`d ∈ ℤ/N_nℤ` with `gcd(⟨d⟩, N_n) = 2` (A2).  If `d = ∑_a c_a p^a` in `ℤ/N_nℤ`
(`eq:drep`), then `Γ = ∑_a c_a S^a` is invertible on `ℝ^{ℤ/nℤ}`. -/
theorem injective_circulant_of_satisfiesA2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℕ}
    [NeZero n] {d : ZMod (p ^ n - 1)} (hA2 : SatisfiesA2 p n d) (c : ZMod n → ℤ)
    (hd : d = ∑ a, (c a : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ a.val) :
    Function.Injective (circulant c : (ZMod n → ℝ) → (ZMod n → ℝ)) := by
  by_contra hinj
  obtain ⟨ξ, hξ, hC⟩ := exists_root_of_unity_of_not_injective_circulant c hinj
  obtain ⟨k, hk, -, hdvd1, hdvd2⟩ := exists_cyclotomic_eval_dvd c hξ hC (p : ℤ)
  set Φ := (cyclotomic k ℤ).eval (p : ℤ) with hΦ
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have hpn2 : p ≤ p ^ n := Nat.le_self_pow hn.ne' p
  have : NeZero (p ^ n - 1) := ⟨by omega⟩
  -- `Φ ∣ N`
  have hN : (((p ^ n - 1 : ℕ) : ℤ)) = (p : ℤ) ^ n - 1 := by push_cast [Nat.cast_sub hpn]; ring
  have hΦN : Φ ∣ ((p ^ n - 1 : ℕ) : ℤ) := hN ▸ hdvd2
  -- `Φ ∣ ⟨d⟩`
  have hdC : ((d.val : ℤ) : ZMod (p ^ n - 1)) = ((∑ a, c a * (p : ℤ) ^ a.val : ℤ) : ZMod (p ^ n - 1)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hd]
    push_cast
    rfl
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hdC
  have hΦd : Φ ∣ (d.val : ℤ) := by
    have h1 : Φ ∣ (∑ a, c a * (p : ℤ) ^ a.val) - (d.val : ℤ) := dvd_trans hΦN hdC
    have := dvd_sub hdvd1 h1
    simpa using this
  have hΦ2 : Φ ∣ 2 := by
    have := Int.dvd_coe_gcd hΦd hΦN
    rwa [Int.gcd_natCast_natCast, hA2] at this
  have hlow := sub_one_le_cyclotomic_eval hk (p := (p : ℤ)) (by exact_mod_cast hp.two_le)
  have := Int.le_of_dvd (by norm_num) hΦ2
  have : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  omega

end DembowskiOstrom
