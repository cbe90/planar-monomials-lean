module

public import Mathlib.Data.Nat.PrimeFin
public import DembowskiOstrom.Basic.Circle
public import DembowskiOstrom.SmallRadical.ReducedBasis
public import DembowskiOstrom.SmallRadical.Elementary
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Simultaneous approximation with a gain from the greatest common divisor

Write-up: `smallradical.tex`, Section "Simultaneous approximation" (`sec:gcdapprox`):
`lem:gcdapprox`.

Formalisation notes.

* A point `P = (q, v) ∈ ℤ^{k+1} = ℤ × ℤ^k` is a function `P : Fin (k+1) → ℤ` with
  `q(P) = P 0` and `v_i = P i.succ`.  The write-up's `ν(P) = max_i |q(P) α_i - v_i|` only
  enters through bounds `ν(P) ≤ ε`, which are written `∀ i, |q(P) α_i - v_i| ≤ ε`.
* `‖ξ‖` for `ξ ∈ ℝ/ℤ` is Mathlib's norm on `UnitAddCircle`.
* The integers `κ_j`, `E_j` and `c(k) = κ_{k+2}` of the proof are definitions
  (`gcdKappa`, `gcdE`, `gcdApproxExponent`), so `lem:gcdapprox` is stated with the explicit
  exponent `c(k)`.
* Proof structure: Step 1 is `exists_dirichlet`; Steps 2 and 3 are `exists_level_reducedBasis`
  (Step 3 itself, the Mahler–Weyl lemma, is `exists_reducedBasis` in
  `SmallRadical/ReducedBasis`); Step 4 is `exists_gcd_approx_of_level`; Step 5 is
  `gcdE_le_pow`.
-/

namespace DembowskiOstrom.SmallRadical

/-- The integers `κ_j` of Step 5 of the proof of `lem:gcdapprox`: `κ_0 = 1`,
`κ_{j+1} = 2k κ_j + k + 3`. -/
def gcdKappa (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * k * gcdKappa k j + k + 3

/-- The exponent `c(k) = κ_{k+2}` of `lem:gcdapprox` (write-up: Step 5 of its proof). -/
def gcdApproxExponent (k : ℕ) : ℕ := gcdKappa k (k + 2)

/-- `c(k) ≥ 1` (write-up: `lem:gcdapprox`). -/
theorem one_le_gcdApproxExponent (k : ℕ) : 1 ≤ gcdApproxExponent k := by
  simp only [gcdApproxExponent, gcdKappa]
  omega

/-- The integers `E_j` of the proof of `lem:gcdapprox`: `E_0 = 2`,
`E_{j+1} = (k+2)^2 Λ R E_j^{2k}`. -/
def gcdE (k Λ R : ℕ) : ℕ → ℕ
  | 0 => 2
  | j + 1 => (k + 2) ^ 2 * Λ * R * gcdE k Λ R j ^ (2 * k)

/-- `E_j ≥ 1` (write-up: proof of `lem:gcdapprox`). -/
theorem one_le_gcdE {k Λ R : ℕ} (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) (j : ℕ) : 1 ≤ gcdE k Λ R j := by
  induction j with
  | zero => simp [gcdE]
  | succ j ih =>
    simp only [gcdE]
    have : 1 ≤ gcdE k Λ R j ^ (2 * k) := Nat.one_le_pow _ _ ih
    have h2 : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc 1 = 1 * 1 * 1 * 1 := by ring
      _ ≤ (k + 2) ^ 2 * Λ * R * gcdE k Λ R j ^ (2 * k) := by gcongr

/-- `E_j ≤ E_{j+1}` (write-up: proof of `lem:gcdapprox`, `E_0 < E_1 < ⋯`). -/
theorem gcdE_le_succ {k Λ R : ℕ} (hk : 1 ≤ k) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) (j : ℕ) :
    gcdE k Λ R j ≤ gcdE k Λ R (j + 1) := by
  simp only [gcdE]
  have hE := one_le_gcdE (k := k) hΛ hR j
  have h1 : gcdE k Λ R j ≤ gcdE k Λ R j ^ (2 * k) :=
    Nat.le_self_pow (by omega) _
  have h2 : 1 ≤ (k + 2) ^ 2 * Λ * R := by
    have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ (k + 2) ^ 2 * Λ * R := by gcongr
  calc gcdE k Λ R j = 1 * gcdE k Λ R j := by ring
    _ ≤ (k + 2) ^ 2 * Λ * R * gcdE k Λ R j ^ (2 * k) := Nat.mul_le_mul h2 h1

/-- `E_j` is monotone in `j` (write-up: proof of `lem:gcdapprox`). -/
theorem gcdE_mono {k Λ R : ℕ} (hk : 1 ≤ k) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R) {j j' : ℕ} (h : j ≤ j') :
    gcdE k Λ R j ≤ gcdE k Λ R j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (gcdE_le_succ hk hΛ hR _)

/-- The Dirichlet point attached to two integers `x < y ≤ E^k` with the same family
`(⌊E {j α_i}⌋)_i` (write-up: Step 1 in the proof of `lem:gcdapprox`). -/
theorem exists_dirichlet_of_floor_eq {k : ℕ} (α : Fin k → ℝ) {E : ℕ} (hE : 2 ≤ E) {x y : ℕ}
    (hxy : x < y) (hy : y ≤ E ^ k)
    (hf : ∀ i, ⌊(E : ℝ) * Int.fract ((x : ℝ) * α i)⌋ = ⌊(E : ℝ) * Int.fract ((y : ℝ) * α i)⌋) :
    ∃ P : Fin (k + 1) → ℤ, 1 ≤ P 0 ∧ P 0 ≤ (E : ℤ) ^ k ∧
      ∀ i : Fin k, |(P 0 : ℝ) * α i - P i.succ| < 1 / E := by
  refine ⟨Fin.cons ((y : ℤ) - x) (fun i => ⌊(y : ℝ) * α i⌋ - ⌊(x : ℝ) * α i⌋), ?_, ?_, ?_⟩
  · simp only [Fin.cons_zero]
    omega
  · simp only [Fin.cons_zero]
    have : ((y : ℤ) - x) ≤ (y : ℤ) := by omega
    exact this.trans (by exact_mod_cast hy)
  · intro i
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hE' : (0 : ℝ) < E := by positivity
    set a := Int.fract ((x : ℝ) * α i) with ha
    set b := Int.fract ((y : ℝ) * α i) with hb
    have hrw : (((y : ℤ) - x : ℤ) : ℝ) * α i - ((⌊(y : ℝ) * α i⌋ - ⌊(x : ℝ) * α i⌋ : ℤ) : ℝ) =
        b - a := by
      rw [ha, hb, Int.fract, Int.fract]
      push_cast
      ring
    rw [hrw, lt_div_iff₀ hE']
    have h1 := Int.floor_le ((E : ℝ) * a)
    have h2 := Int.lt_floor_add_one ((E : ℝ) * a)
    have h3 := Int.floor_le ((E : ℝ) * b)
    have h4 := Int.lt_floor_add_one ((E : ℝ) * b)
    rw [hf i] at h1 h2
    have : |b - a| * E = |(E : ℝ) * b - E * a| := by
      rw [← mul_sub, abs_mul, abs_of_pos hE', mul_comm]
    rw [this, abs_lt]
    constructor <;> linarith

/-- **Dirichlet's theorem** (write-up: Step 1 in the proof of `lem:gcdapprox`).  For every
integer `E ≥ 2` there is `P ∈ ℤ^{k+1}` with `1 ≤ q(P) ≤ E^k` and `ν(P) < 1/E`. -/
theorem exists_dirichlet {k : ℕ} (α : Fin k → ℝ) {E : ℕ} (hE : 2 ≤ E) :
    ∃ P : Fin (k + 1) → ℤ, 1 ≤ P 0 ∧ P 0 ≤ (E : ℤ) ^ k ∧
      ∀ i : Fin k, |(P 0 : ℝ) * α i - P i.succ| < 1 / E := by
  classical
  let f : ℕ → (Fin k → ℤ) := fun j i => ⌊(E : ℝ) * Int.fract ((j : ℝ) * α i)⌋
  have hmaps : ∀ j ∈ Finset.range (E ^ k + 1),
      f j ∈ Fintype.piFinset (fun _ : Fin k => Finset.Ico (0 : ℤ) E) := by
    intro j _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    have h0 := Int.fract_nonneg ((j : ℝ) * α i)
    have h1 := Int.fract_lt_one ((j : ℝ) * α i)
    have hE' : (0 : ℝ) < E := by positivity
    constructor
    · exact Int.floor_nonneg.mpr (by positivity)
    · rw [Int.floor_lt]
      push_cast
      nlinarith
  have hcard : (Fintype.piFinset (fun _ : Fin k => Finset.Ico (0 : ℤ) E)).card <
      (Finset.range (E ^ k + 1)).card := by
    rw [Fintype.card_piFinset, Finset.card_range]
    simp
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hx hy
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact exists_dirichlet_of_floor_eq α hE hlt (by omega) (fun i => congrFun hxy i)
  · exact exists_dirichlet_of_floor_eq α hE hlt (by omega) (fun i => (congrFun hxy i).symm)

/-- **A level with `V_j = V_{j+1}`** (write-up: Step 2 in the proof of `lem:gcdapprox`): a
decreasing family `V_0 ⊇ ⋯ ⊇ V_{k+1}` of subspaces of `ℝ^{k+1}` with `V_{k+1} ≠ 0` has two equal
consecutive members `V_j = V_{j+1}`, `j ≤ k`. -/
theorem exists_succ_eq_of_antitone {k : ℕ} (V : ℕ → Submodule ℝ (Fin (k + 1) → ℝ))
    (hV : ∀ j ≤ k, V (j + 1) ≤ V j) (hne : V (k + 1) ≠ ⊥) :
    ∃ j ≤ k, V (j + 1) = V j := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have key : ∀ j ≤ k + 1, Module.finrank ℝ (V j) + j ≤ k + 1 := by
    intro j hj
    induction j with
    | zero =>
      have := Submodule.finrank_le (V 0)
      rw [Module.finrank_fin_fun] at this
      omega
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 : Module.finrank ℝ (V (j + 1)) < Module.finrank ℝ (V j) :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hV j (by omega)) (hcon j (by omega)))
      omega
  have := key (k + 1) le_rfl
  have h0 : Module.finrank ℝ (V (k + 1)) = 0 := by omega
  exact hne (Submodule.finrank_eq_zero.mp h0)

/-- **A triangular combination with coefficients in `[0, 1]`** (write-up: Step 3 in the proof of
`lem:gcdapprox`, proof of `eq:reducedbasis`): if `0 ≤ c_l ≤ 1`, `c_l = 0` for `l > i` and
`|X_l| ≤ B`, then `|∑_l c_l X_l| ≤ (i + 1) B`. -/
theorem abs_sum_triangular_le {r : ℕ} (i : Fin r) (c X : Fin r → ℝ) {B : ℝ}
    (hc : ∀ l, 0 ≤ c l ∧ c l ≤ 1) (hc0 : ∀ l, i < l → c l = 0) (hX : ∀ l, |X l| ≤ B) :
    |∑ l, c l * X l| ≤ ((i : ℕ) + 1 : ℝ) * B := by
  have hsub : ∑ l ∈ Finset.Iic i, c l * X l = ∑ l, c l * X l :=
    Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
      rw [Finset.mem_Iic, not_le] at hl
      rw [hc0 l hl, zero_mul]
  rw [← hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l ∈ Finset.Iic i, |c l * X l| ≤ B := fun l _ => by
    rw [abs_mul, abs_of_nonneg (hc l).1]
    have hB : 0 ≤ B := (abs_nonneg _).trans (hX l)
    calc c l * |X l| ≤ 1 * B := mul_le_mul (hc l).2 (hX l) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
  push_cast
  rfl

/-- **A level with `V_j = V_{j+1}` and its reduced basis** (write-up: Steps 2 and 3 in the
proof of `lem:gcdapprox`).  Let `k ≥ 1`, `Λ, R ≥ 2` and `Q = E_{k+1}^k`.  There are an index
`j ≤ k`, a point `P` with `1 ≤ q(P) ≤ E_j^k` (from Step 1 with `E = E_j`, `eq:dirichletpoint`),
and `r ≤ k + 1` points `P'_0, …, P'_{r-1}` (a basis of `Γ = V_j ∩ ℤ^{k+1}`) such that `P` is an
integer combination of the `P'_i` and `|q(P'_i)| ≤ (i+1) Q`, `ν(P'_i) ≤ (i+1)/E_{j+1}`
(`eq:reducedbasis`, with indices shifted by one).  Uses `exists_dirichlet` and
`exists_reducedBasis`. -/
theorem exists_level_reducedBasis {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℝ) {Λ R : ℕ}
    (hΛ : 2 ≤ Λ) (hR : 2 ≤ R) :
    ∃ j ≤ k, ∃ P : Fin (k + 1) → ℤ, 1 ≤ P 0 ∧ P 0 ≤ (gcdE k Λ R j : ℤ) ^ k ∧
      ∃ (r : ℕ) (P' : Fin r → Fin (k + 1) → ℤ) (u : Fin r → ℤ), r ≤ k + 1 ∧
        P = ∑ i, u i • P' i ∧
        ∀ i : Fin r, |P' i 0| ≤ ((i : ℕ) + 1 : ℤ) * (gcdE k Λ R (k + 1) : ℤ) ^ k ∧
          ∀ l : Fin k, |(P' i 0 : ℝ) * α l - P' i l.succ| ≤
            ((i : ℕ) + 1 : ℝ) / gcdE k Λ R (j + 1) := by
  classical
  set E : ℕ → ℕ := gcdE k Λ R with hE
  have hEpos : ∀ j, 1 ≤ E j := one_le_gcdE (by omega) (by omega)
  have hE2 : ∀ j, 2 ≤ E j := by
    intro j
    cases j with
    | zero => simp [hE, gcdE]
    | succ j =>
      have h1 := gcdE_le_succ (k := k) (Λ := Λ) (R := R) hk (by omega) (by omega) j
      have h2 : 2 ≤ E 0 := by simp [hE, gcdE]
      exact h2.trans (gcdE_mono hk (by omega) (by omega) (Nat.zero_le _))
  set Q : ℤ := (E (k + 1) : ℤ) ^ k with hQ
  -- the sets `𝒞_j` and the spaces `V_j`
  let C : ℕ → Set (Fin (k + 1) → ℤ) := fun j =>
    {P | |P 0| ≤ Q ∧ ∀ l : Fin k, |(P 0 : ℝ) * α l - P l.succ| ≤ 1 / (E j : ℝ)}
  let V : ℕ → Submodule ℝ (Fin (k + 1) → ℝ) := fun j =>
    Submodule.span ℝ (intVecToReal '' C j)
  have hCmono : ∀ j, C (j + 1) ⊆ C j := by
    intro j P ⟨h1, h2⟩
    refine ⟨h1, fun l => (h2 l).trans ?_⟩
    have a := hEpos j
    have b := gcdE_le_succ (k := k) (Λ := Λ) (R := R) hk (by omega) (by omega) j
    apply one_div_le_one_div_of_le (by exact_mod_cast a)
    exact_mod_cast b
  -- Dirichlet points lie in `𝒞_j`
  have hdir : ∀ j ≤ k + 1, ∃ P : Fin (k + 1) → ℤ, 1 ≤ P 0 ∧ P 0 ≤ (E j : ℤ) ^ k ∧ P ∈ C j := by
    intro j hj
    obtain ⟨P, h1, h2, h3⟩ := exists_dirichlet α (hE2 j)
    refine ⟨P, h1, h2, ?_, fun l => (h3 l).le⟩
    rw [abs_of_nonneg (by omega)]
    exact h2.trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast gcdE_mono hk (by omega) (by omega) hj) k)
  have hVne : V (k + 1) ≠ ⊥ := by
    obtain ⟨P, h1, -, hP⟩ := hdir (k + 1) le_rfl
    intro hbot
    have hmem : intVecToReal P ∈ V (k + 1) := Submodule.subset_span ⟨P, hP, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem 0
    simp only [intVecToReal, Pi.zero_apply, Int.cast_eq_zero] at this
    omega
  obtain ⟨j, hj, hVj⟩ := exists_succ_eq_of_antitone V
    (fun j _ => Submodule.span_mono (Set.image_mono (hCmono j))) hVne
  -- the Dirichlet point for `E_j`
  obtain ⟨P, hP1, hP2, hPC⟩ := hdir j (by omega)
  refine ⟨j, hj, P, hP1, hP2, ?_⟩
  -- a basis of `V_{j+1}` taken from `𝒞_{j+1}`
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (intVecToReal '' C (j + 1))
  have hfin : b.Finite := hli.setFinite
  have := hfin.fintype
  set e := (Fintype.equivFin b).symm
  have hpre : ∀ x : b, ∃ P ∈ C (j + 1), intVecToReal P = x := fun x => hbs x.2
  choose Pb hPbC hPbeq using hpre
  set Pl : Fin (Fintype.card b) → Fin (k + 1) → ℤ := fun l => Pb (e l)
  have hPl : (fun l => intVecToReal (Pl l)) = (fun x : b => (x : Fin (k + 1) → ℝ)) ∘ e := by
    funext l
    simp [Pl, hPbeq]
  have hliPl : LinearIndependent ℝ fun l => intVecToReal (Pl l) := by
    rw [hPl]
    exact hli.comp e e.injective
  obtain ⟨P', c, hP'c, hc, hc0, hgen⟩ := exists_reducedBasis Pl hliPl
  have hr : Fintype.card b ≤ k + 1 := by
    have := hliPl.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at this
  have hrange : Set.range (fun l => intVecToReal (Pl l)) = b := by
    rw [hPl, Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  obtain ⟨u, hu⟩ := hgen P (by
    rw [hrange, hspan]
    change intVecToReal P ∈ V (j + 1)
    rw [hVj]
    exact Submodule.subset_span ⟨P, hPC, rfl⟩)
  refine ⟨Fintype.card b, P', u, hr, hu, fun i => ⟨?_, fun l => ?_⟩⟩
  · -- `|q(P'_i)| ≤ (i+1) Q`
    have h0 := congrFun (hP'c i) 0
    simp only [intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hb := abs_sum_triangular_le i (c i) (fun l => ((Pl l 0 : ℤ) : ℝ)) (B := (Q : ℝ))
      (hc i) (hc0 i) (fun l => by exact_mod_cast (hPbC (e l)).1)
    rw [← h0] at hb
    exact_mod_cast hb
  · -- `ν(P'_i) ≤ (i+1)/E_{j+1}`
    have h0 := congrFun (hP'c i) 0
    have h1 := congrFun (hP'c i) l.succ
    simp only [intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hb := abs_sum_triangular_le i (c i)
      (fun l' => ((Pl l' 0 : ℤ) : ℝ) * α l - ((Pl l' l.succ : ℤ) : ℝ))
      (B := 1 / (E (j + 1) : ℝ)) (hc i) (hc0 i) (fun l' => (hPbC (e l')).2 l)
    have : ∑ l', c i l' * (((Pl l' 0 : ℤ) : ℝ) * α l - ((Pl l' l.succ : ℤ) : ℝ)) =
        (P' i 0 : ℝ) * α l - P' i l.succ := by
      rw [h0, h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l' _ => by ring
    rw [this] at hb
    rw [mul_one_div] at hb
    exact hb

/-- `2 |[a]_M| ≤ M` for `M ≥ 1` (write-up: notation `[a]_h`, `introduction.tex`). -/
theorem two_mul_abs_centredResidue_le {M : ℕ} (hM : 0 < M) (a : ℤ) :
    2 * |centredResidue M a| ≤ M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h0 := Int.emod_nonneg a hM'.ne'
  have h1 := Int.emod_lt_of_pos a hM'
  unfold centredResidue
  split_ifs with h
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_nonneg h0]
    linarith

/-- `2 ∑_{i < r} (i + 1) = r (r + 1)` (write-up: Step 4 in the proof of `lem:gcdapprox`). -/
theorem two_mul_sum_fin_succ (r : ℕ) : 2 * ∑ i : Fin r, ((i : ℕ) + 1 : ℝ) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    push_cast
    ring

/-- `‖x‖ ≤ |x - v|` for every integer `v` (write-up: `eq:nuquality`). -/
theorem norm_coe_le_abs_sub (x : ℝ) (v : ℤ) : ‖(x : UnitAddCircle)‖ ≤ |x - v| := by
  rw [UnitAddCircle.norm_eq]
  exact round_le x v

/-- **The multiplier `b`** (write-up: Step 4 in the proof of `lem:gcdapprox`).  Given the data
of `exists_level_reducedBasis`, let `m_i ≡ u_i (mod qR)` with `-qR/2 < m_i ≤ qR/2`,
`P'' = ∑ m_i P'_i` and `b = |q(P'')|`.  Then `1 ≤ b ≤ E_{k+2}` and
`gcd(b, n₀) ‖b α_i‖ ≤ 1/(4Λ)` for all `i`; here every prime factor of `n₀` divides `R`, so
that `gcd(b, n₀) = gcd(q, n₀) ≤ q`. -/
theorem exists_gcd_approx_of_level {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℝ) {Λ R n₀ : ℕ}
    (hΛ : 2 ≤ Λ) (hR : 2 ≤ R) (hn₀ : 1 ≤ n₀) (hrad : ∀ ℓ ∈ n₀.primeFactors, ℓ ∣ R)
    {j : ℕ} (hj : j ≤ k) {P : Fin (k + 1) → ℤ} (hP1 : 1 ≤ P 0)
    (hP2 : P 0 ≤ (gcdE k Λ R j : ℤ) ^ k) {r : ℕ} (hr : r ≤ k + 1)
    (P' : Fin r → Fin (k + 1) → ℤ) (u : Fin r → ℤ) (hPu : P = ∑ i, u i • P' i)
    (hP' : ∀ i : Fin r, |P' i 0| ≤ ((i : ℕ) + 1 : ℤ) * (gcdE k Λ R (k + 1) : ℤ) ^ k ∧
      ∀ l : Fin k, |(P' i 0 : ℝ) * α l - P' i l.succ| ≤
        ((i : ℕ) + 1 : ℝ) / gcdE k Λ R (j + 1)) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ gcdE k Λ R (k + 2) ∧
      ∀ i, (Nat.gcd b n₀ : ℝ) * ‖(((b : ℝ) * α i : ℝ) : UnitAddCircle)‖ ≤ 1 / (4 * Λ) := by
  -- `q = q(P)` as a natural number and `M = q R`
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = P 0 := ⟨(P 0).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hq1 : 1 ≤ q := by omega
  set M := q * R with hM
  have hM0 : 0 < M := Nat.mul_pos (by omega) (by omega)
  set m : Fin r → ℤ := fun i => centredResidue M (u i) with hm
  have hmM : ∀ i, 2 * |m i| ≤ M := fun i => two_mul_abs_centredResidue_le hM0 (u i)
  have hw : ∀ i, ∃ w : ℤ, m i - u i = M * w := fun i => natCast_dvd_centredResidue_sub M (u i)
  choose w hw using hw
  set P'' : Fin (k + 1) → ℤ := ∑ i, m i • P' i with hP''
  have hP''c : ∀ c, P'' c = ∑ i, m i * P' i c := by
    intro c
    simp [hP'', Finset.sum_apply]
  have hPc : ∀ c, P c = ∑ i, u i * P' i c := by
    intro c
    simp [hPu, Finset.sum_apply]
  -- `q(P'') = q (1 + R W)`
  set W : ℤ := ∑ i, w i * P' i 0 with hW
  have hP''0 : P'' 0 = (q : ℤ) * (1 + R * W) := by
    have : P'' 0 - P 0 = ∑ i, (m i - u i) * P' i 0 := by
      rw [hP''c, hPc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, (m i - u i) * P' i 0 = (M : ℤ) * W := by
      rw [hW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
    rw [h2, hM] at this
    push_cast at this
    linear_combination this - hq
  have hRW : 1 + (R : ℤ) * W ≠ 0 := by
    intro h0
    have : (R : ℤ) ∣ 1 := ⟨-W, by linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    omega
  set b := (P'' 0).natAbs with hb
  have hbq : b = q * (1 + (R : ℤ) * W).natAbs := by
    rw [hb, hP''0, Int.natAbs_mul, Int.natAbs_natCast]
  have hb1 : 1 ≤ b := by
    rw [hbq]
    have : 1 ≤ (1 + (R : ℤ) * W).natAbs := Int.natAbs_pos.mpr hRW
    nlinarith
  -- `gcd(b, n₀) ≤ q`
  have hcop : Nat.Coprime (1 + (R : ℤ) * W).natAbs n₀ := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ h1 h2
    have hℓR : ℓ ∣ R := hrad ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, h2, by omega⟩)
    have h1' : (ℓ : ℤ) ∣ 1 + R * W := Int.natCast_dvd.mpr h1
    have h3 : (ℓ : ℤ) ∣ R * W := Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hℓR) _
    have : (ℓ : ℤ) ∣ 1 := (Int.dvd_add_left h3).mp h1'
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hℓ.two_le
    omega
  have hgcd : Nat.gcd b n₀ ≤ q := by
    rw [hbq, Nat.Coprime.gcd_mul_right_cancel _ hcop]
    exact Nat.gcd_le_left _ (by omega)
  -- monotonicity of `E_j`
  have hEj : gcdE k Λ R j ≤ gcdE k Λ R (k + 1) := gcdE_mono hk (by omega) (by omega) (by omega)
  have hEpos : ∀ i, 1 ≤ gcdE k Λ R i := one_le_gcdE (by omega) (by omega)
  refine ⟨b, hb1, ?_, ?_⟩
  · -- `b ≤ E_{k+2}`
    have hsum : 2 * (b : ℤ) ≤ ∑ i : Fin r, (M : ℤ) * (((i : ℕ) + 1 : ℤ) *
        (gcdE k Λ R (k + 1) : ℤ) ^ k) := by
      rw [hb, Int.natCast_natAbs, hP''c]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul (hmM i) (hP' i).1 (abs_nonneg _) (by positivity)
    have hsum2 : ∑ i : Fin r, (M : ℤ) * (((i : ℕ) + 1 : ℤ) * (gcdE k Λ R (k + 1) : ℤ) ^ k) ≤
        ∑ _i : Fin r, (M : ℤ) * (((k + 1 : ℕ) : ℤ) * (gcdE k Λ R (k + 1) : ℤ) ^ k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have : ((i : ℕ) + 1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by push_cast; omega
      gcongr
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
    have hqE : (q : ℤ) ≤ (gcdE k Λ R (k + 1) : ℤ) ^ k := by
      rw [hq]
      exact hP2.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hEj) k)
    have hfin : 2 * (b : ℤ) ≤ 2 * (gcdE k Λ R (k + 2) : ℤ) := by
      refine (hsum.trans hsum2).trans ?_
      rw [show gcdE k Λ R (k + 2) = (k + 2) ^ 2 * Λ * R * gcdE k Λ R (k + 1) ^ (2 * k) from rfl,
        hM]
      push_cast
      set Q : ℤ := (gcdE k Λ R (k + 1) : ℤ) ^ k
      have hQ : 0 ≤ Q := by positivity
      have hr' : (r : ℤ) ≤ k + 1 := by exact_mod_cast hr
      have hΛ' : (2 : ℤ) ≤ Λ := by exact_mod_cast hΛ
      have e1 : ((gcdE k Λ R (k + 1) : ℕ) : ℤ) ^ (2 * k) = Q * Q := by
        rw [pow_mul', sq]
      rw [e1]
      have hq0 : (0 : ℤ) ≤ q := by positivity
      have hR0 : (0 : ℤ) ≤ R := by positivity
      calc (r : ℤ) * (q * R * ((k + 1) * Q)) ≤ (k + 1) * (Q * R * ((k + 1) * Q)) := by
            gcongr
        _ = ((k + 1) * (k + 1)) * (Q * Q * R) := by ring
        _ ≤ (k + 2) ^ 2 * (Q * Q * R) := by
            have : (k + 1 : ℤ) * (k + 1) ≤ (k + 2) ^ 2 := by nlinarith
            gcongr
        _ ≤ 2 * ((k + 2) ^ 2 * Λ * R * (Q * Q)) := by
            have h5 : 0 ≤ (k + 2 : ℤ) ^ 2 * (Q * Q * R) := by positivity
            nlinarith
    exact_mod_cast (by linarith : (b : ℤ) ≤ gcdE k Λ R (k + 2))
  · -- `gcd(b, n₀) ‖b α_l‖ ≤ 1/(4Λ)`
    intro l
    have hD : (0 : ℝ) < gcdE k Λ R (j + 1) := by exact_mod_cast hEpos (j + 1)
    set D : ℝ := (gcdE k Λ R (j + 1) : ℝ) with hDdef
    -- `ν(P'') ≤ (M/2) ∑ (i+1)/E_{j+1}`
    have hnu : |((P'' 0 : ℤ) : ℝ) * α l - ((P'' l.succ : ℤ) : ℝ)| ≤
        ∑ i : Fin r, (M : ℝ) / 2 * (((i : ℕ) + 1 : ℝ) / D) := by
      rw [hP''c 0, hP''c l.succ]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [show (m i : ℝ) * (P' i 0 : ℝ) * α l - (m i : ℝ) * (P' i l.succ : ℝ) =
          (m i : ℝ) * ((P' i 0 : ℝ) * α l - P' i l.succ) by ring, abs_mul]
      have hm' : |(m i : ℝ)| ≤ (M : ℝ) / 2 := by
        have h1 : (2 * |m i| : ℤ) ≤ (M : ℤ) := hmM i
        have h2 : (2 * |(m i : ℝ)|) ≤ (M : ℝ) := by exact_mod_cast h1
        linarith
      exact mul_le_mul hm' ((hP' i).2 l) (abs_nonneg _) (by positivity)
    have hsumr : ∑ i : Fin r, (M : ℝ) / 2 * (((i : ℕ) + 1 : ℝ) / D) ≤
        (M : ℝ) / 2 * (((k + 1) * (k + 2) / 2) / D) := by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      gcongr
      have := two_mul_sum_fin_succ r
      have hr' : (r : ℝ) ≤ k + 1 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    -- `‖b α_l‖ ≤ ν(P'')`
    have hbR : (b : ℝ) = |((P'' 0 : ℤ) : ℝ)| := by
      rw [hb, Nat.cast_natAbs, Int.cast_abs]
    have hnorm : ‖(((b : ℝ) * α l : ℝ) : UnitAddCircle)‖ ≤
        |((P'' 0 : ℤ) : ℝ) * α l - ((P'' l.succ : ℤ) : ℝ)| := by
      rw [hbR]
      rcases abs_choice ((P'' 0 : ℤ) : ℝ) with h | h <;> rw [h]
      · exact norm_coe_le_abs_sub _ _
      · rw [neg_mul, AddCircle.coe_neg, norm_neg]
        exact norm_coe_le_abs_sub _ _
    have hgcdR : (Nat.gcd b n₀ : ℝ) ≤ q := by exact_mod_cast hgcd
    have hA : (0 : ℝ) < gcdE k Λ R j := by exact_mod_cast hEpos j
    set A : ℝ := (gcdE k Λ R j : ℝ) with hAdef
    have hqA : (q : ℝ) ≤ A ^ k := by
      have : (q : ℤ) ≤ (gcdE k Λ R j : ℤ) ^ k := hq ▸ hP2
      rw [hAdef]
      exact_mod_cast this
    have hDe : D = (k + 2) ^ 2 * Λ * R * A ^ (2 * k) := by
      rw [hDdef, hAdef]
      simp only [gcdE]
      push_cast
      ring
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hΛ0 : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
    have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    calc (Nat.gcd b n₀ : ℝ) * ‖(((b : ℝ) * α l : ℝ) : UnitAddCircle)‖
        ≤ q * ((M : ℝ) / 2 * (((k + 1) * (k + 2) / 2) / D)) := by
          gcongr
          exact hnorm.trans (hnu.trans hsumr)
      _ = ((q : ℝ) * q) * R * ((k + 1) * (k + 2)) / (4 * D) := by
          rw [hM]
          push_cast
          field_simp
          ring
      _ ≤ (A ^ k * A ^ k) * R * ((k + 2) * (k + 2)) / (4 * D) := by
          gcongr
          linarith
      _ = 1 / (4 * Λ) := by
          rw [hDe, ← pow_add, ← two_mul]
          have : A ^ (2 * k) ≠ 0 := by positivity
          field_simp

/-- **`E_j ≤ (Λ R)^{κ_j}`** (write-up: Step 5 in the proof of `lem:gcdapprox`), for
`Λ R ≥ 4`; it uses `(k+2)^2 ≤ 4^{k+2}`. -/
theorem gcdE_le_pow {k Λ R : ℕ} (hΛR : 4 ≤ Λ * R) (j : ℕ) :
    gcdE k Λ R j ≤ (Λ * R) ^ gcdKappa k j := by
  induction j with
  | zero => simp only [gcdE, gcdKappa, pow_one]; omega
  | succ j ih =>
    simp only [gcdE, gcdKappa]
    have h1 : (k + 2) ^ 2 ≤ (Λ * R) ^ (k + 2) := by
      calc (k + 2) ^ 2 ≤ (2 ^ (k + 2)) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
        _ = 4 ^ (k + 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (Λ * R) ^ (k + 2) := Nat.pow_le_pow_left hΛR _
    have h2 : gcdE k Λ R j ^ (2 * k) ≤ ((Λ * R) ^ gcdKappa k j) ^ (2 * k) :=
      Nat.pow_le_pow_left ih _
    calc (k + 2) ^ 2 * Λ * R * gcdE k Λ R j ^ (2 * k)
        = (k + 2) ^ 2 * (Λ * R) * gcdE k Λ R j ^ (2 * k) := by ring
      _ ≤ (Λ * R) ^ (k + 2) * (Λ * R) * ((Λ * R) ^ gcdKappa k j) ^ (2 * k) := by gcongr
      _ = (Λ * R) ^ (2 * k * gcdKappa k j + k + 3) := by ring

/-- **Simultaneous approximation with a gcd gain** (write-up: `lem:gcdapprox`).  Let `k
≥ 1`, let `n₀ ≥ 1` and `R ≥ 2` be integers such that every prime factor of `n₀` divides `R`, let
`Λ ≥ 2` and `α_1, …, α_k ∈ ℝ`.  Then there is an integer `b` with
`1 ≤ b ≤ (Λ R)^{c(k)}` such that `gcd(b, n₀) ‖b α_i‖ ≤ 1/Λ` for all `i`.  The write-up asserts
the existence of some `c(k) ≥ 1`; here `c(k) = κ_{k+2}` is the explicit value of its proof
(`gcdApproxExponent`, `one_le_gcdApproxExponent`). -/
theorem exists_gcd_mul_norm_le (k : ℕ) (hk : 1 ≤ k) {n₀ R : ℕ} (hn₀ : 1 ≤ n₀) (hR : 2 ≤ R)
    (hrad : ∀ ℓ ∈ n₀.primeFactors, ℓ ∣ R) {Λ : ℕ} (hΛ : 2 ≤ Λ) (α : Fin k → ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ (Λ * R) ^ gcdApproxExponent k ∧
      ∀ i, (Nat.gcd b n₀ : ℝ) * ‖(((b : ℝ) * α i : ℝ) : UnitAddCircle)‖ ≤ 1 / Λ := by
  obtain ⟨j, hj, P, hP1, hP2, r, P', u, hr, hPu, hP'⟩ := exists_level_reducedBasis hk α hΛ hR
  obtain ⟨b, hb1, hb2, hb3⟩ :=
    exists_gcd_approx_of_level hk α hΛ hR hn₀ hrad hj hP1 hP2 hr P' u hPu hP'
  have hΛR : 4 ≤ Λ * R := Nat.mul_le_mul hΛ hR
  refine ⟨b, hb1, hb2.trans (gcdE_le_pow hΛR (k + 2)), fun i => (hb3 i).trans ?_⟩
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
  exact one_div_le_one_div_of_le hΛ' (by linarith)

end DembowskiOstrom.SmallRadical
