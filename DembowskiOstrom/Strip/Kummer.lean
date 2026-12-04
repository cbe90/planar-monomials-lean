module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

@[expose] public section

/-!
# A Kummer-type independence

Write-up: `strip.tex`, Section "Counting" (`sec:counting`): `lem:kummer`
(number-theoretic background, independent of the strip).

The proof follows the write-up's valuation argument, arranged as follows.  Let
`L = ℚ(ζ) ⊆ ℂ` and let `v` be the adic valuation of `L` at a prime `𝔓` of `𝓞 L` above `p`.
Since `p ∤ m`, `p` is unramified in `L` (Mathlib:
`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd`), so `v(p) = exp(-1)`
(`exists_valuation_adjoin_eq_exp_neg_one`, via
`IsDedekindDomain.HeightOneSpectrum.valuation_liesOver`); moreover `v(ζ) = 1`.  Let `d` be the
degree of the minimal polynomial of `ϑ` over `L`.  Its roots `r` satisfy `r^e = a = p ζ^{-γ}`,
so its constant coefficient `c₀ ∈ L` satisfies `c₀^e = ((-1)^e a)^d`.  Comparing valuations,
`e · log v(c₀) = -d`, so `e ∣ d ≤ e` and `d = e`.  Hence a nonzero polynomial of degree `< e`
over `L` does not vanish at `ϑ`.
-/

namespace DembowskiOstrom

open NumberField

/-- **An adic valuation of `ℚ(ζ)` above an unramified prime** (write-up: proof of
`lem:kummer`, "`v_0(p) = 1`").  If `p ∤ m` and `ζ` is a primitive `m`-th root of unity, there is
a valuation `v` of `L = ℚ(ζ) ⊆ ℂ` with values in `ℤₘ₀` such that `v(p) = exp(-1)`.  It is the
adic valuation at a prime of `𝓞 L` above `p`; `p` is unramified in `L`
(`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd`). -/
theorem exists_valuation_adjoin_eq_exp_neg_one {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : ¬ p ∣ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ v : Valuation (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) (WithZero (Multiplicative ℤ)),
      v (p : IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = WithZero.exp (-1 : ℤ) := by
  classical
  set L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have : NeZero m := ⟨hm.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hm).tower_top
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField L := ⟨⟩
  have : IsCyclotomicExtension {m} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  set pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpI : pI.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨P, hP1, hP2⟩⟩ := pI.nonempty_primesOver (S := 𝓞 L)
  have hram := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (p := p) (K := L) (P := P)
    (m := m) hpm
  have hpI0 : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpI0 P
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, hP1, hPne⟩
  let v : IsDedekindDomain.HeightOneSpectrum ℤ := ⟨pI, hpI, hpI0⟩
  have : w.asIdeal.LiesOver v.asIdeal := hP2
  have hlies := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver (K := ℚ) L v w (p : ℚ)
  have hram' : w.asIdeal.ramificationIdx ℤ = 1 := hram
  rw [hram', pow_one] at hlies
  refine ⟨w.valuation L, ?_⟩
  rw [← map_natCast (algebraMap ℚ L), ← hlies,
    show ((p : ℚ)) = algebraMap ℤ ℚ (p : ℤ) by simp,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_singleton (by exact_mod_cast hp.ne_zero) rfl]

/-- **Kummer independence** (write-up: `lem:kummer`).  Let `p` be a prime not
dividing `m ≥ 1`, `ζ` a primitive `m`-th root of unity and `ϑ` a complex number with
`ϑ^e ζ^γ = p` (i.e. `(ϑ, ζ)` is a primitive pair).  Then `1, ϑ, …, ϑ^{e-1}` are linearly
independent over `ℚ(ζ)`: if `c_i ∈ ℚ(ζ)` and `∑_{i<e} c_i ϑ^i = 0` then all `c_i = 0`.
(Used in smallradical.tex, `lem:conjugate`.) -/
theorem eq_zero_of_sum_mul_pow_eq_zero {p m e : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    {γ : ℤ} {ϑ ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hϑ : ϑ ^ e * ζ ^ γ = p) (c : Fin e → ℂ)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ))
    (hsum : ∑ i, c i * ϑ ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  classical
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    intro i
    exact i.elim0
  set L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ) with hLdef
  obtain ⟨v, hv⟩ := exists_valuation_adjoin_eq_exp_neg_one hp hm hpm hζ
  have hζL : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
  set ζL : L := ⟨ζ, hζL⟩ with hζLdef
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hζL0 : ζL ≠ 0 := fun h => hζ0 (congrArg Subtype.val h)
  set aL : L := (p : L) * ζL ^ (-γ) with haL
  have hcoe : ∀ x : L, algebraMap L ℂ x = (x : ℂ) := fun _ => rfl
  have haL_coe : algebraMap L ℂ aL = (p : ℂ) * ζ ^ (-γ) := by
    rw [haL, map_mul, map_natCast, map_zpow₀]
    rfl
  have hϑe : ϑ ^ e = algebraMap L ℂ aL := by
    rw [haL_coe, ← hϑ, mul_assoc, ← zpow_add₀ hζ0, add_neg_cancel, zpow_zero, mul_one]
  -- logarithms of valuations
  have hvne : ∀ x : L, x ≠ 0 → v x ≠ 0 := fun x hx => (Valuation.ne_zero_iff v).2 hx
  have hvlog : ∀ x : L, x ≠ 0 → v x = WithZero.exp (WithZero.log (v x)) := fun x hx =>
    (WithZero.exp_log (hvne x hx)).symm
  have hvζ : v ζL = 1 := by
    have h1 : ζL ^ m = 1 := Subtype.ext (by simp [ζL, hζ.pow_eq_one])
    have h2 : v ζL ^ m = 1 := by rw [← map_pow, h1, map_one]
    rw [hvlog ζL hζL0, ← WithZero.exp_nsmul] at h2
    rw [hvlog ζL hζL0]
    have h3 : m • WithZero.log (v ζL) = 0 := WithZero.exp_injective (h2.trans WithZero.exp_zero.symm)
    have h4 : WithZero.log (v ζL) = 0 := by
      rw [nsmul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hm.ne')
    rw [h4, WithZero.exp_zero]
  have hvneg : v (-1 : L) = 1 := by
    have h1 : v (-1 : L) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    have hm1 : (-1 : L) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [hvlog _ hm1, ← WithZero.exp_nsmul] at h1
    rw [hvlog _ hm1]
    have h3 : 2 • WithZero.log (v (-1 : L)) = 0 :=
      WithZero.exp_injective (h1.trans WithZero.exp_zero.symm)
    have h4 : WithZero.log (v (-1 : L)) = 0 := by
      rw [two_nsmul] at h3
      omega
    rw [h4, WithZero.exp_zero]
  have hva : v ((-1) ^ e * aL) = WithZero.exp (-1 : ℤ) := by
    rw [map_mul, map_pow, hvneg, one_pow, one_mul, haL, map_mul, hv, map_zpow₀, hvζ, one_zpow,
      mul_one]
  -- the minimal polynomial of `ϑ` over `L`
  have hint : IsIntegral L ϑ := by
    refine ⟨Polynomial.X ^ e - Polynomial.C aL, Polynomial.monic_X_pow_sub_C _ he.ne', ?_⟩
    simp [Polynomial.eval₂_sub, hϑe]
  set q := minpoly L ϑ with hqdef
  have hqmonic : q.Monic := minpoly.monic hint
  have hdvd : q ∣ Polynomial.X ^ e - Polynomial.C aL :=
    minpoly.dvd L ϑ (by simp [hϑe])
  set d := q.natDegree with hddef
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  have hde : d ≤ e := by
    have := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero he aL)
    rwa [Polynomial.natDegree_X_pow_sub_C] at this
  -- the constant coefficient `c₀` satisfies `c₀^e = ((-1)^e a)^d`
  set qC := q.map (algebraMap L ℂ) with hqC
  have hsplit : qC.Splits := IsAlgClosed.splits qC
  have hqCmonic : qC.Monic := hqmonic.map _
  have hqCdeg : qC.natDegree = d := hqmonic.natDegree_map _
  have hroots : ∀ r ∈ qC.roots, r ^ e = algebraMap L ℂ aL := by
    intro r hr
    have hr' : qC.IsRoot r := (Polynomial.mem_roots hqCmonic.ne_zero).1 hr
    obtain ⟨g, hg⟩ := Polynomial.map_dvd (algebraMap L ℂ) hdvd
    have := congrArg (Polynomial.eval r) hg
    rw [Polynomial.eval_mul, hr'.eq_zero, zero_mul] at this
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  have hcoeff0 : algebraMap L ℂ (q.coeff 0) = (qC.roots.map fun r => (0 - r)).prod := by
    rw [← Polynomial.coeff_map, ← hqC, Polynomial.coeff_zero_eq_eval_zero,
      hsplit.eval_eq_prod_roots_of_monic hqCmonic]
  have hc0e : (q.coeff 0) ^ e = ((-1) ^ e * aL) ^ d := by
    apply (algebraMap L ℂ).injective
    rw [map_pow, hcoeff0, ← Multiset.prod_map_pow, map_pow, map_mul, map_pow, map_neg, map_one]
    rw [Multiset.map_congr rfl (fun r hr => by
      rw [zero_sub, neg_pow, hroots r hr] : ∀ r ∈ qC.roots, (0 - r) ^ e =
        (-1) ^ e * algebraMap L ℂ aL)]
    rw [Multiset.map_const', Multiset.prod_replicate, hsplit.natDegree_eq_card_roots.symm, hqCdeg]
  have haL0 : aL ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne_zero) (zpow_ne_zero _ hζL0)
  have hc00 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow he.ne'] at hc0e
    exact pow_ne_zero d (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) haL0) hc0e.symm
  -- comparing valuations: `e ∣ d`
  have hval := congrArg v hc0e
  rw [map_pow, map_pow, hva, hvlog _ hc00, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at hval
  have hval' := WithZero.exp_injective hval
  simp only [nsmul_eq_mul] at hval'
  have hed : (e : ℤ) ∣ d := ⟨-WithZero.log (v (q.coeff 0)), by linarith⟩
  have hed' : e ∣ d := Int.natCast_dvd_natCast.1 hed
  have hdeq : d = e := le_antisymm hde (Nat.le_of_dvd hd0 hed')
  -- a polynomial of degree `< e` over `L` vanishing at `ϑ` is zero
  set P : Polynomial L := ∑ i : Fin e, Polynomial.C (⟨c i, hc i⟩ : L) * Polynomial.X ^ (i : ℕ)
    with hPdef
  have haeval : Polynomial.aeval ϑ P = 0 := by
    rw [hPdef, map_sum]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    exact hsum
  have hP0 : P = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero L ϑ hne haeval
    have h2 : P.natDegree ≤ e - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)
    have h3 : (minpoly L ϑ).degree = e := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), ← hqdef, ← hddef, hdeq]
    rw [h3] at h1
    have h4 := (h1.trans (Polynomial.degree_le_natDegree)).trans
      (by exact_mod_cast h2 : (P.natDegree : WithBot ℕ) ≤ ((e - 1 : ℕ) : WithBot ℕ))
    have h5 : e ≤ e - 1 := by exact_mod_cast h4
    omega
  intro i
  have hcoeff : P.coeff (i : ℕ) = ⟨c i, hc i⟩ := by
    rw [hPdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  rw [hP0, Polynomial.coeff_zero] at hcoeff
  exact (congrArg Subtype.val hcoeff).symm

end DembowskiOstrom
