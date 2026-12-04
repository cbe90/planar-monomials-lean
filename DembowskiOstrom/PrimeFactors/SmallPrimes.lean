module

public import Mathlib.Data.Nat.Factorization.Basic
public import DembowskiOstrom.Basic.Arith
public import DembowskiOstrom.Overview.Restriction
public import DembowskiOstrom.Lifting.LiftingTheorem

@[expose] public section

/-!
# Small prime factors of the degree; simultaneous approximation

Write-up: `primefactors.tex`, Section "Relations with few terms" (`sec:shortrelations`):
`lem:smallprimes`, its uniform consequence used at the start of the proof of
`prop:norelation` ("every prime factor of `n` is greater than `ℓ₀`"), and
`lem:simultaneous` (Dirichlet's simultaneous approximation, by the pigeonhole principle).

`lem:simultaneous` is not the dilation lemma `exists_dilation` (`lem:dilation`,
`Overview/Dilation.lean`): here `h = n`, there is no condition on `rad(n)`, and `e` is not
required to be prime to `n`.
-/

namespace DembowskiOstrom

/-- **Small primes do not divide the degree** (write-up: `lem:smallprimes`).  For every
prime `ℓ` there is `p(ℓ)` (the integer of `thm:lifting` for `r = ℓ`, enlarged if
necessary) such that for every prime `p ≥ p(ℓ)` and every minimal counterexample `(n, d)`
at `p`, `ℓ` does not divide `n`. -/
theorem not_dvd_of_isMinimalCounterexample (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ pℓ : ℕ, ∀ p : ℕ, pℓ ≤ p → p.Prime → ∀ n : ℕ, ∀ d : ZMod (p ^ n - 1),
      IsMinimalCounterexample p n d → ¬ ℓ ∣ n := by
  obtain ⟨pr, hpr⟩ := lifting_theorem ℓ hℓ.one_lt.le
  refine ⟨max pr 3, fun p hp hpp n d hd hdvd => ?_⟩
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  have hn : 0 < n := hd.1.1
  have hdvd' : n / ℓ ∣ n := Nat.div_dvd_of_dvd hdvd
  have hpos : 0 < n / ℓ := Nat.div_pos (Nat.le_of_dvd hn hdvd) hℓ.pos
  have hlt : n / ℓ < n := Nat.div_lt_self hn hℓ.one_lt
  have hDO := hd.isDOExponent_reduceExponent hpp hodd hpos hdvd' hlt
  exact hd.1.2.2 (hpr p (le_trans (le_max_left _ _) hp) hpp n (n / ℓ) hpos
    (Nat.mul_div_cancel' hdvd).symm d hd.1.2.1 hDO)

/-- **All prime factors of the degree are large** (write-up: step in proof of
`prop:norelation`, "by `lem:smallprimes` every prime factor of `n` is greater than
`ℓ₀`").  For every `ℓ₀` there is `P` such that for every prime `p ≥ P` and every minimal
counterexample `(n, d)` at `p`, every prime factor of `n` exceeds `ℓ₀`.  (Take for `P` the
maximum of the integers `p(ℓ)` of `not_dvd_of_isMinimalCounterexample`, `ℓ ≤ ℓ₀`.) -/
theorem lt_of_mem_primeFactors_of_le_of_isMinimalCounterexample (ℓ₀ : ℕ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ n : ℕ, ∀ d : ZMod (p ^ n - 1),
      IsMinimalCounterexample p n d → ∀ ℓ ∈ n.primeFactors, ℓ₀ < ℓ := by
  classical
  have H := fun ℓ (hℓ : ℓ.Prime) => not_dvd_of_isMinimalCounterexample ℓ hℓ
  choose P hP using H
  let f : ℕ → ℕ := fun ℓ => if hℓ : ℓ.Prime then P ℓ hℓ else 0
  refine ⟨(Finset.range (ℓ₀ + 1)).sup f, fun p hp hpp n d hd ℓ hℓ => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have h1 : f ℓ ≤ (Finset.range (ℓ₀ + 1)).sup f :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have h2 : f ℓ = P ℓ hℓp := by simp [f, hℓp]
  exact hP ℓ hℓp p (by omega) hpp n d hd (Nat.dvd_of_mem_primeFactors hℓ)

/-- `[x]_h` has the least absolute value among the integers congruent to `x` modulo `h`:
`|[x]_h| ≤ |y|` whenever `h ∣ y - x` (for `h ≥ 1`). -/
theorem abs_centredResidue_le_of_dvd_sub {h : ℕ} (hh : 0 < h) {x y : ℤ}
    (hxy : (h : ℤ) ∣ y - x) : |centredResidue h x| ≤ |y| := by
  have hH : (0 : ℤ) < h := by exact_mod_cast hh
  have hmod : y % h = x % h :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hxy)
  have hr0 := Int.emod_nonneg x hH.ne'
  have hrl := Int.emod_lt_of_pos x hH
  have hy := Int.mul_ediv_add_emod y h
  rw [hmod] at hy
  unfold centredResidue
  generalize x % h = r at *
  generalize y / h = q at *
  have ht : (q < 0 → (h : ℤ) * q ≤ -h) ∧ (q = 0 → (h : ℤ) * q = 0) ∧
      (0 < q → (h : ℤ) ≤ h * q) :=
    ⟨fun hq => by nlinarith, fun hq => by rw [hq, mul_zero], fun hq => by nlinarith⟩
  generalize (h : ℤ) * q = t at *
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]
    split_ifs <;> rw [abs_le] <;> constructor <;> omega
  · rw [abs_of_nonpos hy0]
    split_ifs <;> rw [abs_le] <;> constructor <;> omega

/-- **Simultaneous approximation** (write-up: `lem:simultaneous`).  Let `n ≥ 1`, let
`𝔖 ⊆ ℤ/nℤ` have `s` elements and let `Λ ≥ 2`.  Then there is an integer `1 ≤ e ≤ Λ^s` with
`|[e a]_n| < n/Λ` (here in the form `|[e a]_n| · Λ < n`) for all `a ∈ 𝔖`. -/
theorem exists_abs_centredResidue_mul_lt (n : ℕ) (hn : 0 < n) (S : Finset (ZMod n)) (Λ : ℕ)
    (hΛ : 2 ≤ Λ) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ Λ ^ S.card ∧
      ∀ a ∈ S, |centredResidue n ((e : ℤ) * (a.val : ℤ))| * (Λ : ℤ) < (n : ℤ) := by
  classical
  let F : ℕ → S → ℕ := fun j a => Λ * (j * (a : ZMod n).val % n) / n
  -- two integers `j₁ < j₂` with the same family give `e = j₂ - j₁`
  have key : ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ ≤ Λ ^ S.card → F j₁ = F j₂ →
      ∃ e : ℕ, 1 ≤ e ∧ e ≤ Λ ^ S.card ∧
        ∀ a ∈ S, |centredResidue n ((e : ℤ) * (a.val : ℤ))| * (Λ : ℤ) < (n : ℤ) := by
    intro j₁ j₂ hlt hle hF
    refine ⟨j₂ - j₁, by omega, by omega, fun a ha => ?_⟩
    have hFa : Λ * (j₁ * a.val % n) / n = Λ * (j₂ * a.val % n) / n := congrFun hF ⟨a, ha⟩
    have e1 := Nat.div_add_mod (j₁ * a.val) n
    have e2 := Nat.div_add_mod (j₂ * a.val) n
    have d1 := Nat.div_add_mod (Λ * (j₁ * a.val % n)) n
    have d2 := Nat.div_add_mod (Λ * (j₂ * a.val % n)) n
    have r1 := Nat.mod_lt (Λ * (j₁ * a.val % n)) hn
    have r2 := Nat.mod_lt (Λ * (j₂ * a.val % n)) hn
    rw [hFa] at d1
    generalize Λ * (j₂ * a.val % n) / n = q at *
    generalize Λ * (j₁ * a.val % n) % n = s1 at *
    generalize Λ * (j₂ * a.val % n) % n = s2 at *
    generalize j₁ * a.val % n = u at *
    generalize j₂ * a.val % n = v at *
    generalize j₁ * a.val / n = Q1 at *
    generalize j₂ * a.val / n = Q2 at *
    have hdvd : (n : ℤ) ∣ ((v : ℤ) - u) - ((j₂ - j₁ : ℕ) : ℤ) * (a.val : ℤ) := by
      refine ⟨(Q1 : ℤ) - Q2, ?_⟩
      rw [Nat.cast_sub hlt.le]
      have e1' : (n : ℤ) * Q1 + u = j₁ * a.val := by exact_mod_cast e1
      have e2' : (n : ℤ) * Q2 + v = j₂ * a.val := by exact_mod_cast e2
      linear_combination e2' - e1'
    have habs := abs_centredResidue_le_of_dvd_sub hn hdvd
    have d1' : (n : ℤ) * q + s1 = Λ * u := by exact_mod_cast d1
    have d2' : (n : ℤ) * q + s2 = Λ * v := by exact_mod_cast d2
    have hs1 : (s1 : ℤ) < n := by exact_mod_cast r1
    have hs2 : (s2 : ℤ) < n := by exact_mod_cast r2
    have hs1' : (0 : ℤ) ≤ s1 := Nat.cast_nonneg _
    have hs2' : (0 : ℤ) ≤ s2 := Nat.cast_nonneg _
    have hΛ0 : (0 : ℤ) ≤ Λ := Nat.cast_nonneg _
    calc |centredResidue n (((j₂ - j₁ : ℕ) : ℤ) * (a.val : ℤ))| * (Λ : ℤ)
        ≤ |(v : ℤ) - u| * Λ := mul_le_mul_of_nonneg_right habs hΛ0
      _ = |((v : ℤ) - u) * Λ| := by rw [abs_mul, abs_of_nonneg hΛ0]
      _ < n := by
          rw [abs_lt]
          constructor <;> linarith
  have hmaps : ∀ j ∈ Finset.range (Λ ^ S.card + 1),
      F j ∈ Fintype.piFinset (fun _ : S => Finset.range Λ) := by
    intro j _
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_range]
    have := Nat.mod_lt (j * (a : ZMod n).val) hn
    show Λ * (j * (a : ZMod n).val % n) / n < Λ
    rw [Nat.div_lt_iff_lt_mul hn]
    nlinarith
  have hcard : (Fintype.piFinset (fun _ : S => Finset.range Λ)).card <
      (Finset.range (Λ ^ S.card + 1)).card := by
    simp [Fintype.card_piFinset]
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hF⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hj₁ hj₂
  rcases lt_or_gt_of_ne hne with h | h
  · exact key j₁ j₂ h (by omega) hF
  · exact key j₂ j₁ h (by omega) hF.symm

end DembowskiOstrom
