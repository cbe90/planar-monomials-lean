module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A reduced basis of a lattice (Mahler–Weyl)

Write-up: `smallradical.tex`, Section "Simultaneous approximation" (`sec:gcdapprox`),
Step 3 of the proof of `lem:gcdapprox` (a case of a lemma of Mahler and Weyl,
[Cas59, Chapter V, Lemma 8]).

The statement is pure linear algebra over `ℤ ⊆ ℝ` and independent of the rest of the
chapter.  Points of `ℤ^N` are functions `Fin N → ℤ`; `intVecToReal x ∈ ℝ^N` is the
corresponding real vector.  Indices are `0, …, r-1` instead of the write-up's `1, …, r`.
-/

namespace DembowskiOstrom.SmallRadical

/-- The real vector `(x_i)_i ∈ ℝ^N` of an integer vector `x ∈ ℤ^N`. -/
def intVecToReal {N : ℕ} (x : Fin N → ℤ) : Fin N → ℝ := fun i => (x i : ℝ)

/-- The coefficients of a combination of linearly independent vectors are unique (write-up:
Step 3 in the proof of `lem:gcdapprox`). -/
theorem sum_smul_injective_of_linearIndependent {r N : ℕ} (v : Fin r → Fin N → ℝ)
    (hv : LinearIndependent ℝ v) : Function.Injective fun t : Fin r → ℝ => ∑ l, t l • v l := by
  intro t t' h
  have := Fintype.linearIndependent_iff.mp hv (t - t') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h)
  funext l
  exact sub_eq_zero.mp (this l)

/-- **Finiteness** (write-up: Step 3 in the proof of `lem:gcdapprox`): only finitely many
integer points `∑ t_l P_l` have all coefficients `t_l ∈ [0, 1]` (they are bounded integer
vectors, and the coefficients are unique). -/
theorem finite_unitCoeffs {r N : ℕ} (P : Fin r → Fin N → ℤ)
    (hP : LinearIndependent ℝ fun i => intVecToReal (P i)) :
    {t : Fin r → ℝ | (∀ l, 0 ≤ t l ∧ t l ≤ 1) ∧
      ∃ x : Fin N → ℤ, intVecToReal x = ∑ l, t l • intVecToReal (P l)}.Finite := by
  classical
  set B : Fin N → ℤ := fun i => ∑ l, |P l i| with hB
  let S : Finset (Fin N → ℤ) := Fintype.piFinset fun i => Finset.Icc (-B i) (B i)
  refine ((S.finite_toSet.image intVecToReal).preimage
    (sum_smul_injective_of_linearIndependent _ hP).injOn).subset ?_
  rintro t ⟨ht, x, hx⟩
  refine ⟨x, ?_, hx⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hxi := congrFun hx i
  simp only [intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxi
  have h1 : |(x i : ℝ)| ≤ (B i : ℝ) := by
    rw [hxi, hB]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_nonneg (ht l).1]
    calc t l * |(P l i : ℝ)| ≤ 1 * |(P l i : ℝ)| :=
          mul_le_mul_of_nonneg_right (ht l).2 (abs_nonneg _)
      _ = |(P l i : ℝ)| := one_mul _
  have h2 : |x i| ≤ B i := by exact_mod_cast h1
  rw [Finset.mem_Icc]
  exact abs_le.mp h2

/-- **Reduced basis** (write-up: Step 3 in the proof of `lem:gcdapprox`, a case of the
Mahler–Weyl lemma).  Let `P₀, …, P_{r-1} ∈ ℤ^N` be linearly independent over `ℝ`, and let
`Γ` be the set of integer vectors in their real span.  Then there are `P'₀, …, P'_{r-1} ∈ ℤ^N`
with `P'_i = ∑_{l ≤ i} c_{il} P_l` for real numbers `0 ≤ c_{il} ≤ 1` (so `P'_i ∈ Γ`), such
that every element of `Γ` is an integer combination of the `P'_i`.

The write-up's construction gives moreover `c_{ii} = 1/t_i` and `c_{il} < 1` for `l < i`;
only the bounds stated here are used (they give `eq:reducedbasis`). -/
theorem exists_reducedBasis {N r : ℕ} (P : Fin r → Fin N → ℤ)
    (hP : LinearIndependent ℝ fun i => intVecToReal (P i)) :
    ∃ (P' : Fin r → Fin N → ℤ) (c : Fin r → Fin r → ℝ),
      (∀ i, intVecToReal (P' i) = ∑ l, c i l • intVecToReal (P l)) ∧
      (∀ i l, 0 ≤ c i l ∧ c i l ≤ 1) ∧ (∀ i l, i < l → c i l = 0) ∧
      ∀ x : Fin N → ℤ,
        intVecToReal x ∈ Submodule.span ℝ (Set.range fun i => intVecToReal (P i)) →
          ∃ u : Fin r → ℤ, x = ∑ i, u i • P' i := by
  classical
  induction r with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun x hx => ⟨fun i => i.elim0, ?_⟩⟩
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    funext j
    have := congrFun hx j
    simp only [intVecToReal, Pi.zero_apply, Int.cast_eq_zero] at this
    simp [this]
  | succ r ih =>
    set v : Fin (r + 1) → Fin N → ℝ := fun i => intVecToReal (P i) with hv
    obtain ⟨Q', c', hQ'c, hc', hc'0, hgen'⟩ :=
      ih (fun i => P i.castSucc) (hP.comp _ (Fin.castSucc_injective r))
    set T : Set (Fin (r + 1) → ℝ) := {t | ((∀ l, 0 ≤ t l ∧ t l ≤ 1) ∧
      ∃ x : Fin N → ℤ, intVecToReal x = ∑ l, t l • v l) ∧ 0 < t (Fin.last r)} with hT
    have hTfin : T.Finite := (finite_unitCoeffs P hP).subset fun t ht => ht.1
    have hTne : T.Nonempty := by
      refine ⟨Pi.single (Fin.last r) 1, ⟨⟨fun l => ?_, P (Fin.last r), ?_⟩, by simp⟩⟩
      · by_cases hl : l = Fin.last r
        · subst hl; simp
        · simp [hl]
      · rw [Finset.sum_eq_single (Fin.last r) (fun l _ hl => by simp [hl]) (by simp)]
        simp [hv]
    obtain ⟨ts, hts, hmin⟩ := Set.exists_min_image T (fun t => t (Fin.last r)) hTfin hTne
    obtain ⟨⟨hts01, y, hy⟩, hts0⟩ := hts
    set s := ts (Fin.last r) with hs
    -- the last coefficient of an integer point is a multiple of `s`
    have hkey : ∀ (t : Fin (r + 1) → ℝ) (x : Fin N → ℤ), intVecToReal x = ∑ l, t l • v l →
        ∃ u : ℤ, t (Fin.last r) = u * s := by
      intro t x hx
      set u := ⌊t (Fin.last r) / s⌋ with hu
      refine ⟨u, ?_⟩
      set t'' : Fin (r + 1) → ℝ := fun l =>
        if l = Fin.last r then t l - u * ts l else Int.fract (t l - u * ts l) with ht''
      have hlast : t'' (Fin.last r) = t (Fin.last r) - u * s := by simp [ht'', hs]
      have hu1 : (u : ℝ) ≤ t (Fin.last r) / s := Int.floor_le _
      have hu2 : t (Fin.last r) / s < u + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hts0] at hu1
      rw [div_lt_iff₀ hts0] at hu2
      have h0 : 0 ≤ t'' (Fin.last r) := by rw [hlast]; linarith
      have hlt : t'' (Fin.last r) < s := by rw [hlast]; linarith
      by_contra hne
      have hpos : 0 < t'' (Fin.last r) := lt_of_le_of_ne h0 (fun h => hne (by linarith))
      have hs1 : s ≤ 1 := (hts01 (Fin.last r)).2
      have hmemT : t'' ∈ T := by
        refine ⟨⟨fun l => ?_, ?_⟩, hpos⟩
        · by_cases hl : l = Fin.last r
          · subst hl
            exact ⟨h0, by linarith⟩
          · simp only [ht'', hl, ite_false]
            exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        · refine ⟨x - u • y - ∑ l, (if l = Fin.last r then 0 else ⌊t l - u * ts l⌋) • P l, ?_⟩
          funext i
          have hxi := congrFun hx i
          have hyi := congrFun hy i
          simp only [hv, intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.sub_apply] at hxi hyi ⊢
          push_cast
          rw [hxi, hyi, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : l = Fin.last r
          · simp only [ht'', hl, ite_true]
            ring
          · simp only [ht'', hl, ite_false, Int.fract]
            ring
      have := hmin t'' hmemT
      linarith
    refine ⟨Fin.snoc Q' y, Fin.snoc (fun i => Fin.snoc (c' i) 0) ts, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        exact hy
      · simp only [Fin.snoc_castSucc]
        rw [hQ'c i, Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
    · intro i l
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        exact hts01 l
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simp
        · simp only [Fin.snoc_castSucc]
          exact hc' i l
    · intro i l hil
      cases i using Fin.lastCases with
      | last => exact absurd hil (not_lt.mpr (Fin.le_last l))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        cases l using Fin.lastCases with
        | last => simp
        | cast l =>
          simp only [Fin.snoc_castSucc]
          exact hc'0 i l (Fin.castSucc_lt_castSucc_iff.mp hil)
    · intro x hx
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
      obtain ⟨u, hu⟩ := hkey t x ht.symm
      have hmem : intVecToReal (x - u • y) ∈
          Submodule.span ℝ (Set.range fun i : Fin r => intVecToReal (P i.castSucc)) := by
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun l => t l.castSucc - u * ts l.castSucc, ?_⟩
        have e1 : intVecToReal (x - u • y) = ∑ l, (t l - u * ts l) • v l := by
          funext i
          have hxi := congrFun ht.symm i
          have hyi := congrFun hy i
          simp only [hv, intVecToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.sub_apply] at hxi hyi ⊢
          push_cast
          rw [hxi, hyi, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [e1, Fin.sum_univ_castSucc, hu, ← hs, sub_self, zero_smul, add_zero]
      obtain ⟨u', hu'⟩ := hgen' _ hmem
      refine ⟨Fin.snoc u' u, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hu']
      abel

end DembowskiOstrom.SmallRadical
