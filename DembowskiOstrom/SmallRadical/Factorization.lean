module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.RingTheory.Int.Basic
public import DembowskiOstrom.Basic.Arith
public import DembowskiOstrom.SmallRadical.GcdApprox
public import DembowskiOstrom.SmallRadical.Elementary

@[expose] public section

/-!
# A factorization `n₀ = f h` and the completion to a strip datum

Write-up: `smallradical.tex`, Section "Simultaneous approximation" (`sec:gcdapprox`):
`cor:factorization` and `lem:gammacoprime`.

* For `y ∈ ℤ/n₀ℤ` and `h ∣ n₀`, the write-up's `[e y]_h` is
  `centredResidue h (e * y.val)` (it depends only on the class of `y` because `h ∣ n₀`).
* The inequality `|[e y]_h| ≤ h/(Λ f)` is stated multiplied out, in `ℤ`.
* `gcd(γ, m) = 1` is `IsCoprime γ (m : ℤ)`.
-/

namespace DembowskiOstrom.SmallRadical

/-- `|[x]_h| ≤ h ‖x/h‖` for `h ≥ 1` (write-up: proof of `cor:factorization`,
`|[e y]_h| = h ‖e ỹ/h‖`; only this inequality is needed). -/
theorem abs_centredResidue_le_mul_norm {h : ℕ} (hh : 0 < h) (x : ℤ) :
    (|centredResidue h x| : ℝ) ≤ h * ‖(((x : ℝ) / h : ℝ) : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  set r := round ((x : ℝ) / h)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key := abs_centredResidue_le (h := h) (a := x) (b := x - r * h) ⟨r, by ring⟩
  calc (|centredResidue h x| : ℝ) = ((|centredResidue h x| : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ ((|x - r * h| : ℤ) : ℝ) := by exact_mod_cast key
    _ = |(h : ℝ) * ((x : ℝ) / h - r)| := by
      push_cast
      congr 1
      field_simp
    _ = h * |(x : ℝ) / h - r| := by rw [abs_mul, abs_of_pos hh']

/-- **Factorization** (write-up: `cor:factorization`).  Let `k ≥ 1` and `c(k)` be as in
`lem:gcdapprox`, let `n₀ ≥ 1` and `R ≥ 2` be integers such that every prime factor of `n₀`
divides `R`, let `P ⊆ ℤ/n₀ℤ` have at most `k` elements and let `Λ ≥ 2`.  Then there are
positive integers `f, h, e` with `n₀ = f h`, `gcd(e, h) = 1`, `f e ≤ (Λ R)^{c(k)}` and
`|[e y]_h| ≤ h/(Λ f)` for all `y ∈ P`.  (Proof: `lem:gcdapprox` for the numbers `ỹ/n₀`,
`f = gcd(b, n₀)`, `h = n₀/f`, `e = b/f`.) -/
theorem exists_factorization (k : ℕ) (hk : 1 ≤ k) {n₀ R : ℕ} (hn₀ : 1 ≤ n₀) (hR : 2 ≤ R)
    (hrad : ∀ ℓ ∈ n₀.primeFactors, ℓ ∣ R) (P : Finset (ZMod n₀)) (hP : P.card ≤ k)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) :
    ∃ f h e : ℕ, 0 < f ∧ 0 < h ∧ 0 < e ∧ n₀ = f * h ∧ Nat.Coprime e h ∧
      f * e ≤ (Λ * R) ^ gcdApproxExponent k ∧
      ∀ y ∈ P, |centredResidue h ((e : ℤ) * (y.val : ℤ))| * Λ * f ≤ h := by
  classical
  let α : Fin k → ℝ := fun i =>
    if hi : (i : ℕ) < P.card then (((P.equivFin.symm ⟨i, hi⟩ : ZMod n₀).val : ℝ) / n₀) else 0
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_gcd_mul_norm_le k hk hn₀ hR hrad hΛ α
  have hcop := Nat.coprime_div_gcd_div_gcd (m := b) (n := n₀) (Nat.gcd_pos_of_pos_left _ hb1)
  have hf0 := Nat.gcd_pos_of_pos_left n₀ hb1
  obtain ⟨e, he⟩ := Nat.gcd_dvd_left b n₀
  obtain ⟨h, hh⟩ := Nat.gcd_dvd_right b n₀
  generalize Nat.gcd b n₀ = f at *
  subst he
  rw [Nat.mul_div_cancel_left _ hf0, hh, Nat.mul_div_cancel_left _ hf0] at hcop
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, mul_zero] at hh; omega
    · exact h0
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, mul_zero] at hb1; omega
    · exact h0
  refine ⟨f, h, e, hf0, hh0, he0, hh, hcop, hb2, ?_⟩
  intro y hy
  let j := P.equivFin ⟨y, hy⟩
  have hjk : (j : ℕ) < k := lt_of_lt_of_le j.2 hP
  have hα : α ⟨j, hjk⟩ = (y.val : ℝ) / n₀ := by
    simp only [α, j.2, dite_true, Fin.eta, j, Equiv.symm_apply_apply]
  have h3 := hb3 ⟨j, hjk⟩
  rw [hα] at h3
  have hx : ((f * e : ℕ) : ℝ) * ((y.val : ℝ) / n₀) = (((e : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / h := by
    have hn : (n₀ : ℝ) = f * h := by exact_mod_cast hh
    rw [hn]
    have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf0.ne'
    have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh0.ne'
    push_cast
    field_simp
  rw [hx] at h3
  have key := abs_centredResidue_le_mul_norm hh0 ((e : ℤ) * (y.val : ℤ))
  set N := ‖((((((e : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / h : ℝ)) : UnitAddCircle)‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
  have hreal : (|centredResidue h ((e : ℤ) * (y.val : ℤ))| : ℝ) * Λ * f ≤ h := by
    calc (|centredResidue h ((e : ℤ) * (y.val : ℤ))| : ℝ) * Λ * f
        ≤ (h * N) * Λ * f := by gcongr
      _ = h * Λ * (f * N) := by ring
      _ ≤ h * Λ * (1 / Λ) := by gcongr
      _ = h := by field_simp
  exact_mod_cast hreal

/-- **Bézout coefficients with `γ` prime to `m`** (write-up: `lem:gammacoprime`).  Let
`h, m, e` be positive integers with `gcd(e, h) = 1`.  Then there are integers `α, γ` with
`e α + h γ = 1` and `gcd(γ, m) = 1`.  (Proof: shift a Bézout pair by multiples of `(-h, e)`
and avoid, by the Chinese remainder theorem, one residue class modulo each prime factor of
`m` not dividing `e`.) -/
theorem exists_bezout_isCoprime {h m e : ℕ} (_hh : 0 < h) (hm : 0 < m) (_he : 0 < e)
    (heh : Nat.Coprime e h) :
    ∃ α γ : ℤ, (e : ℤ) * α + (h : ℤ) * γ = 1 ∧ IsCoprime γ (m : ℤ) := by
  classical
  obtain ⟨α₀, γ₀, hαγ⟩ : ∃ α₀ γ₀ : ℤ, (e : ℤ) * α₀ + (h : ℤ) * γ₀ = 1 := by
    have := Nat.gcd_eq_gcd_ab e h
    rw [Nat.Coprime.gcd_eq_one heh, Nat.cast_one] at this
    exact ⟨_, _, this.symm⟩
  set x : ℕ := ∏ ℓ ∈ m.primeFactors.filter (fun ℓ : ℕ => ¬ (ℓ : ℤ) ∣ γ₀), ℓ with hx
  refine ⟨α₀ - h * x, γ₀ + e * x, by linear_combination hαγ, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  show Nat.Coprime (γ₀ + e * x).natAbs (m : ℤ).natAbs
  rw [Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro ℓ hℓ hℓγ hℓm
  have hℓγ' : (ℓ : ℤ) ∣ γ₀ + e * x := Int.natCast_dvd.mpr hℓγ
  -- `ℓ ∣ x` iff `ℓ ∤ γ₀`
  have hdx : ℓ ∣ x ↔ ¬ (ℓ : ℤ) ∣ γ₀ := by
    rw [hx, Prime.dvd_finsetProd_iff hℓ.prime]
    constructor
    · rintro ⟨q, hq, hℓq⟩
      rw [Finset.mem_filter] at hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
      rw [(Nat.prime_dvd_prime_iff_eq hℓ hqp).mp hℓq]
      exact hq.2
    · intro hn
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ, hℓm, hm.ne'⟩, hn⟩, dvd_rfl⟩
  by_cases hγ : (ℓ : ℤ) ∣ γ₀
  · have hnx : ¬ ℓ ∣ x := fun hd => (hdx.mp hd) hγ
    have hex : (ℓ : ℤ) ∣ (e : ℤ) * x := (Int.dvd_add_right hγ).mp hℓγ'
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)).dvd_or_dvd hex with h1 | h1
    · -- `ℓ ∣ e` and `ℓ ∣ γ₀` contradict `e α₀ + h γ₀ = 1`
      have : (ℓ : ℤ) ∣ 1 := by
        rw [← hαγ]
        exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left hγ _)
      have := Int.eq_one_of_dvd_one (by positivity) this
      have := hℓ.two_le
      omega
    · exact hnx (Int.natCast_dvd_natCast.mp h1)
  · have hdx' : (ℓ : ℤ) ∣ (e : ℤ) * x :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (hdx.mpr hγ)) _
    exact hγ ((Int.dvd_add_left hdx').mp hℓγ')

end DembowskiOstrom.SmallRadical
