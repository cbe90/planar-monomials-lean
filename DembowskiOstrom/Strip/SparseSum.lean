module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Sums of few roots of unity

Write-up: `strip.tex`, Section "Counting" (`sec:counting`): `lem:sparsesum`
(number-theoretic background, independent of the strip).

The proof follows the write-up.  With `f = ∑ f_s Y^{⟨s⟩}` and `s₀` in the support `𝔰` of `f`,
choose for every prime `ℓ ∣ m` an element `b_ℓ = j_ℓ (m/ℓ)` of the subgroup of order `ℓ` such
that `s₀ - b_ℓ` is not congruent modulo `ℓ^{v_ℓ(m)}` to any element of `𝔰` (pigeonhole,
`exists_lt_forall_ordCompl_mul_ne`).  Here "congruent modulo `ℓ^{v_ℓ(m)}`" is expressed as
equality after multiplication by `c_ℓ = m / ℓ^{v_ℓ(m)}` in `ℤ/mℤ`.  Instead of the polynomial
`f ∏_ℓ (1 - Y^{b_ℓ})` reduced modulo `Y^m - 1` the proof iterates the difference operator
`F ↦ (F_t - F_{t - b_ℓ})_t` on functions `ℤ/mℤ → ℚ` (`sum_sub_shift_mul_pow`); the result
keeps the coefficient `f_{s₀}` and vanishes at all `m`-th roots of unity, which is impossible
for a nonzero polynomial of degree `< m`.
-/

namespace DembowskiOstrom

/-- **The difference operator and evaluation at roots of unity** (write-up: proof of
`lem:sparsesum`, the factor `1 - Y^{b}`): if `ξ^m = 1`, then
`∑_t (F_t - F_{t-b}) ξ^{⟨t⟩} = (∑_t F_t ξ^{⟨t⟩}) (1 - ξ^{⟨b⟩})`. -/
theorem sum_sub_shift_mul_pow {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m] {ξ : K}
    (hξ : ξ ^ m = 1) (F : ZMod m → ℚ) (b : ZMod m) :
    ∑ t : ZMod m, ((F t - F (t - b) : ℚ) : K) * ξ ^ t.val =
      (∑ t : ZMod m, (F t : K) * ξ ^ t.val) * (1 - ξ ^ b.val) := by
  have hshift : ∑ t : ZMod m, (F (t - b) : K) * ξ ^ t.val =
      (∑ t : ZMod m, (F t : K) * ξ ^ t.val) * ξ ^ b.val := by
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun t => (F (t - b) : K) * ξ ^ t.val),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    show (F (u + b - b) : K) * ξ ^ (u + b).val = _
    rw [add_sub_cancel_right, ZMod.val_add, ← pow_eq_pow_mod _ hξ, pow_add, mul_assoc]
  simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hshift]
  ring

/-- **The subgroups of order `ℓ'` vanish modulo `ℓ^{v_ℓ(m)}`** (write-up: proof of
`lem:sparsesum`, "`pr_ℓ(P_{ℓ'}) = 0` for `ℓ' ≠ ℓ`"): for primes `ℓ ≠ ℓ'` dividing `m`,
`c_ℓ · j (m/ℓ') = 0` in `ℤ/mℤ`, where `c_ℓ = m / ℓ^{v_ℓ(m)}`. -/
theorem ordCompl_mul_natCast_mul_div_eq_zero {m ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime)
    (hℓ'm : ℓ' ∣ m) (hne : ℓ' ≠ ℓ) (j : ℕ) :
    ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * ((j * (m / ℓ') : ℕ) : ZMod m) = 0 := by
  have hm := Nat.ordProj_mul_ordCompl_eq_self m ℓ
  have hdvd : ℓ' ∣ m / ℓ ^ m.factorization ℓ := by
    have h1 : ℓ' ∣ ℓ ^ m.factorization ℓ * (m / ℓ ^ m.factorization ℓ) := by rw [hm]; exact hℓ'm
    rcases (Nat.Prime.dvd_mul hℓ').1 h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ' hℓ).1 (hℓ'.dvd_of_dvd_pow h)) hne
    · exact h
  obtain ⟨t, ht⟩ := hdvd
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ht]
  refine ⟨t * j, ?_⟩
  calc ℓ' * t * (j * (m / ℓ')) = t * j * (ℓ' * (m / ℓ')) := by ring
    _ = t * j * m := by rw [Nat.mul_div_cancel' hℓ'm]
    _ = m * (t * j) := by ring

/-- **The subgroup of order `ℓ` injects modulo `ℓ^{v_ℓ(m)}`** (write-up: proof of
`lem:sparsesum`, "`pr_ℓ` is injective on `P_ℓ`"): for a prime `ℓ ∣ m` and `j, j' < ℓ`,
`c_ℓ · j (m/ℓ) = c_ℓ · j' (m/ℓ)` in `ℤ/mℤ` implies `j = j'`. -/
theorem eq_of_ordCompl_mul_natCast_mul_div_eq {m ℓ : ℕ} (hm : m ≠ 0) (hℓ : ℓ.Prime)
    (hℓm : ℓ ∣ m) {j j' : ℕ} (hj : j < ℓ) (hj' : j' < ℓ)
    (h : ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * ((j * (m / ℓ) : ℕ) : ZMod m) =
      ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * ((j' * (m / ℓ) : ℕ) : ZMod m)) :
    j = j' := by
  set c := m / ℓ ^ m.factorization ℓ with hc
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff'] at h
  have h2 : ((m : ℕ) : ℤ) ∣ ((c * (j' * (m / ℓ)) : ℕ) : ℤ) - ((c * (j * (m / ℓ)) : ℕ) : ℤ) :=
    Nat.modEq_iff_dvd.1 h
  have hmℓ : ℓ * (m / ℓ) = m := Nat.mul_div_cancel' hℓm
  have hq : (m / ℓ : ℤ) ≠ 0 := by
    have : 0 < m / ℓ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hℓm) hℓ.pos
    exact_mod_cast this.ne'
  have h3 : ((ℓ : ℤ) * ((m / ℓ : ℕ) : ℤ)) ∣ ((c : ℤ) * ((j' : ℤ) - j)) * ((m / ℓ : ℕ) : ℤ) := by
    have e1 : ((ℓ : ℤ) * ((m / ℓ : ℕ) : ℤ)) = ((m : ℕ) : ℤ) := by exact_mod_cast hmℓ
    have e2 : ((c * (j' * (m / ℓ)) : ℕ) : ℤ) - ((c * (j * (m / ℓ)) : ℕ) : ℤ) =
        ((c : ℤ) * ((j' : ℤ) - j)) * ((m / ℓ : ℕ) : ℤ) := by push_cast; ring
    rw [e1, ← e2]
    exact h2
  have h4 : (ℓ : ℤ) ∣ (c : ℤ) * ((j' : ℤ) - j) :=
    (mul_dvd_mul_iff_right (by exact_mod_cast hq)).1 h3
  rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h4 with h5 | h5
  · exact absurd (Int.natCast_dvd_natCast.1 h5) (Nat.not_dvd_ordCompl hℓ hm)
  · have h6 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
    omega

/-- **Avoiding the support modulo `ℓ^{v_ℓ(m)}`** (write-up: proof of `lem:sparsesum`,
`eq:avoid`): if `ℓ ∣ m` is a prime and `|𝔰| < ℓ`, there is `j < ℓ` such that `s₀ - j (m/ℓ)`
is not congruent modulo `ℓ^{v_ℓ(m)}` to any element of `𝔰`. -/
theorem exists_lt_forall_ordCompl_mul_ne {m ℓ : ℕ} (hm : m ≠ 0) (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m)
    (s₀ : ZMod m) (𝔰 : Finset (ZMod m)) (h𝔰 : 𝔰.card < ℓ) :
    ∃ j < ℓ, ∀ s ∈ 𝔰, ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * s ≠
      ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * (s₀ - ((j * (m / ℓ) : ℕ) : ZMod m)) := by
  classical
  set c : ZMod m := ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) with hc
  by_contra hcon
  have hall : ∀ j < ℓ, ∃ s ∈ 𝔰, c * s = c * (s₀ - ((j * (m / ℓ) : ℕ) : ZMod m)) := by
    intro j hj
    by_contra hne
    exact hcon ⟨j, hj, fun s hs hcs => hne ⟨s, hs, hcs⟩⟩
  let φ : ℕ → ZMod m := fun j => c * (s₀ - ((j * (m / ℓ) : ℕ) : ZMod m))
  have hinj : Set.InjOn φ (Finset.range ℓ : Set ℕ) := by
    intro j hj j' hj' hjj
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have : c * ((j * (m / ℓ) : ℕ) : ZMod m) = c * ((j' * (m / ℓ) : ℕ) : ZMod m) := by
      have := hjj
      simp only [φ, mul_sub, sub_right_inj] at this
      exact this
    exact eq_of_ordCompl_mul_natCast_mul_div_eq hm hℓ hℓm hj hj' this
  have hsub : (Finset.range ℓ).image φ ⊆ 𝔰.image (fun s => c * s) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s, hs, hcs⟩ := hall j (Finset.mem_range.1 hj)
    exact Finset.mem_image.2 ⟨s, hs, hcs⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  have h2 := Finset.card_image_le (s := 𝔰) (f := fun s => c * s)
  omega

/-- **Sums of few roots of unity** (write-up: `lem:sparsesum`).  Let `m ≥ 2`, `ζ` a primitive
`m`-th root of unity in a field of characteristic `0`, and `f : ℤ/mℤ → ℚ` with at least one
and fewer than `P⁻(m)` nonzero values.  Then `∑_s f_s ζ^s ≠ 0`. -/
theorem sum_mul_pow_ne_zero_of_card_lt_minFac {K : Type*} [Field K] [CharZero K] {m : ℕ}
    [NeZero m] (hm : 2 ≤ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) (f : ZMod m → ℚ)
    (hpos : 0 < (Finset.univ.filter fun s => f s ≠ 0).card)
    (hlt : (Finset.univ.filter fun s => f s ≠ 0).card < m.minFac) :
    ∑ s : ZMod m, (f s : K) * ζ ^ s.val ≠ 0 := by
  classical
  intro hsum
  set 𝔰 := Finset.univ.filter fun s => f s ≠ 0 with h𝔰
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.1 hpos
  have hfs₀ : f s₀ ≠ 0 := (Finset.mem_filter.1 hs₀).2
  have hm0 : m ≠ 0 := NeZero.ne m
  set P := m.primeFactors with hP
  have hchoice : ∀ ℓ ∈ P, ∃ j < ℓ, ∀ s ∈ 𝔰,
      ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * s ≠
        ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * (s₀ - ((j * (m / ℓ) : ℕ) : ZMod m)) := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓm := Nat.dvd_of_mem_primeFactors hℓ
    exact exists_lt_forall_ordCompl_mul_ne hm0 hℓp hℓm s₀ 𝔰
      (lt_of_lt_of_le hlt (Nat.minFac_le_of_dvd hℓp.two_le hℓm))
  choose! j hj hjne using hchoice
  set b : ℕ → ZMod m := fun ℓ => ((j ℓ * (m / ℓ) : ℕ) : ZMod m) with hb
  -- iterate the difference operators `F ↦ F - F(· - b_ℓ)`
  have key : ∀ L : Finset ℕ, L ⊆ P → ∃ F : ZMod m → ℚ, F s₀ = f s₀ ∧
      (∀ t, F t ≠ 0 → ∀ ℓ ∈ P, ℓ ∉ L → ∃ s ∈ 𝔰,
        ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * s =
          ((m / ℓ ^ m.factorization ℓ : ℕ) : ZMod m) * t) ∧
      ∀ ξ : K, ξ ^ m = 1 → ∑ t : ZMod m, (F t : K) * ξ ^ t.val =
        (∑ t : ZMod m, (f t : K) * ξ ^ t.val) * ∏ ℓ ∈ L, (1 - ξ ^ (b ℓ).val) := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨f, rfl, fun t ht ℓ _ _ => ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩, rfl⟩,
        fun ξ _ => by simp⟩
    | insert ℓ L hℓL ih =>
      intro hsub
      have hℓP : ℓ ∈ P := hsub (Finset.mem_insert_self ℓ L)
      obtain ⟨F, hF0, hFsupp, hFev⟩ := ih ((Finset.subset_insert ℓ L).trans hsub)
      refine ⟨fun t => F t - F (t - b ℓ), ?_, ?_, ?_⟩
      · have hz : F (s₀ - b ℓ) = 0 := by
          by_contra hne
          obtain ⟨s, hs, hcs⟩ := hFsupp _ hne ℓ hℓP hℓL
          exact hjne ℓ hℓP s hs hcs
        simp only [hF0, hz, sub_zero]
      · intro t ht ℓ' hℓ'P hℓ'L
        have hne : ℓ' ≠ ℓ := fun h => hℓ'L (h ▸ Finset.mem_insert_self _ _)
        have hℓ'L' : ℓ' ∉ L := fun h => hℓ'L (Finset.mem_insert_of_mem h)
        by_cases hFt : F t = 0
        · have hFt' : F (t - b ℓ) ≠ 0 := by
            intro h
            apply ht
            simp only [hFt, h, sub_zero]
          obtain ⟨s, hs, hcs⟩ := hFsupp _ hFt' ℓ' hℓ'P hℓ'L'
          refine ⟨s, hs, ?_⟩
          rw [hcs, mul_sub, hb, ordCompl_mul_natCast_mul_div_eq_zero
            (Nat.prime_of_mem_primeFactors hℓ'P) (Nat.prime_of_mem_primeFactors hℓP)
            (Nat.dvd_of_mem_primeFactors hℓP) hne.symm, sub_zero]
        · exact hFsupp t hFt ℓ' hℓ'P hℓ'L'
      · intro ξ hξ
        rw [sum_sub_shift_mul_pow hξ F (b ℓ), hFev ξ hξ, Finset.prod_insert hℓL]
        ring
  obtain ⟨F, hF0, -, hFev⟩ := key P subset_rfl
  -- `f` vanishes at all primitive `m`-th roots of unity (its conjugates)
  have hprim : ∀ ξ : K, IsPrimitiveRoot ξ m → ∑ t : ZMod m, (f t : K) * ξ ^ t.val = 0 := by
    intro ξ hξ
    let Q : Polynomial ℚ := ∑ t : ZMod m, Polynomial.C (f t) * Polynomial.X ^ t.val
    have haeval : ∀ η : K, Polynomial.aeval η Q = ∑ t : ZMod m, (f t : K) * η ^ t.val := by
      intro η
      simp [Q, map_sum]
    have hmζ := Polynomial.cyclotomic_eq_minpoly_rat hζ (NeZero.pos m)
    have hmξ := Polynomial.cyclotomic_eq_minpoly_rat hξ (NeZero.pos m)
    have hdvd : minpoly ℚ ζ ∣ Q := minpoly.dvd ℚ ζ (by rw [haeval]; exact hsum)
    rw [← hmζ, hmξ] at hdvd
    obtain ⟨R, hR⟩ := hdvd
    rw [← haeval, hR, map_mul, minpoly.aeval, zero_mul]
  -- hence `F` vanishes at all `m`-th roots of unity
  have hall : ∀ k : Fin m, ∑ t : ZMod m, (F t : K) * (ζ ^ (k : ℕ)) ^ t.val = 0 := by
    intro k
    have hξm : (ζ ^ (k : ℕ)) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hFev _ hξm]
    by_cases hcop : Nat.Coprime k m
    · rw [hprim _ (hζ.pow_of_coprime k hcop), zero_mul]
    · obtain ⟨ℓ, hℓ, hℓk, hℓm⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ (k : ℕ) ∧ ℓ ∣ m :=
        ⟨(Nat.gcd k m).minFac, Nat.minFac_prime hcop,
          (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
          (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
      have hℓP : ℓ ∈ P := Nat.mem_primeFactors.2 ⟨hℓ, hℓm, hm0⟩
      rw [Finset.prod_eq_zero hℓP, mul_zero]
      rw [sub_eq_zero, eq_comm, hb]
      simp only
      rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hξm, ← pow_mul]
      obtain ⟨k', hk'⟩ := hℓk
      have hmℓ := Nat.mul_div_cancel' hℓm
      rw [hk', show ℓ * k' * (j ℓ * (m / ℓ)) = (k' * j ℓ) * (ℓ * (m / ℓ)) by ring, hmℓ,
        mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  -- a polynomial of degree `< m` vanishing at the `m` distinct roots of unity is zero
  let PF : Polynomial K := ∑ t : ZMod m, Polynomial.C (F t : K) * Polynomial.X ^ t.val
  have hPFeval : ∀ η : K, PF.eval η = ∑ t : ZMod m, (F t : K) * η ^ t.val := by
    intro η
    simp [PF, Polynomial.eval_finsetSum]
  have hdeg : PF.natDegree < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have : PF.natDegree ≤ m - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := ZMod.val_lt t; omega)
    omega
  have hinj : Function.Injective fun k : Fin m => ζ ^ (k : ℕ) := fun a b hab =>
    Fin.ext (hζ.pow_inj a.2 b.2 hab)
  have hPF0 : PF = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero PF hinj
    (fun k => by rw [hPFeval]; exact hall k) hdeg
  have hcoeff : PF.coeff s₀.val = (F s₀ : K) := by
    simp only [PF, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro t _ ht
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (ZMod.val_injective m h).symm ht
    · simp
  rw [hPF0, Polynomial.coeff_zero, hF0] at hcoeff
  exact hfs₀ (by exact_mod_cast hcoeff.symm)

end DembowskiOstrom
