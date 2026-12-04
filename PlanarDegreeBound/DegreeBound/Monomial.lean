module

public import PlanarDegreeBound.Planar
public import PlanarDegreeBound.DegreeBound.General

@[expose] public section

/-!
# The degree bound for planar monomials

Write-up: `overview.tex`, proof of `prop:reduction`, part (A3): the inequality `eq:BB`
([BB25], Cor. 1.3).  If `x ↦ x^d` is planar on `𝔽_{p^n}`, then
`2 (s_p(e ⋆ d) - s_p(e)) ≤ n(p-1)` for every `e ∈ {1, …, p^n - 1}`
(`monomialDegreeBound`).  Here `e ⋆ d` is `Planar.star`, the representative in
`{1, …, p^n - 1}` of `e d` modulo `p^n - 1`, as in the write-up.
-/

namespace PlanarDegreeBound

private theorem pow_mul_eq_star
    {K : Type*} [Field K] [Fintype K]
    {p n e d : ℕ} [Fact p.Prime] [CharP K p]
    (hn : 0 < n) (hcard : HasFieldOrder p n K)
    (he : Planar.AdmissibleMultiplier p n e) (hd : 0 < d) :
    (fun x : K ↦ x ^ (e * d)) =
      (fun x : K ↦ x ^ Planar.star p n e d) := by
  funext x
  have hp : p.Prime := Fact.out
  have hmodulus : 0 < Planar.exponentModulus p n := by
    unfold Planar.exponentModulus
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hp.one_lt)
  have hproduct : 0 < e * d := Nat.mul_pos he.1 hd
  have hstar : 0 < Planar.star p n e d := by
    unfold Planar.star
    exact Planar.residue_pos hmodulus
  by_cases hx : x = 0
  · rw [hx, zero_pow hproduct.ne', zero_pow hstar.ne']
  · have hFermat : x ^ Planar.exponentModulus p n = 1 := by
      change Fintype.card K = fieldOrder p n at hcard
      simpa [Planar.exponentModulus, fieldOrder, hcard] using
        FiniteField.pow_card_sub_one_eq_one x hx
    unfold Planar.star Planar.residue Planar.distinguishedResidue
    simp only [hmodulus.ne', ite_false]
    calc
      x ^ (e * d) = x ^ ((e * d) % Planar.exponentModulus p n) :=
        pow_eq_pow_mod _ hFermat
      _ = x ^ (if (e * d) % Planar.exponentModulus p n = 0 then
          Planar.exponentModulus p n
        else (e * d) % Planar.exponentModulus p n) := by
          split_ifs with hzero
          · simp [hzero, hFermat]
          · rfl

/-- **The degree bound for planar monomials** (write-up: `eq:BB` in the proof of
`prop:reduction`, part (A3); [BB25], Cor. 1.3).  The general degree bound applied to
`F = x^d` and `G = x^e`, in terms of the digit sum of `e ⋆ d`. -/
theorem monomialDegreeBound
    {p n : ℕ} {K : Type*}
    [Fact p.Prime] [Field K] [Fintype K] [CharP K p]
    (hn : 0 < n) (hcard : HasFieldOrder p n K)
    {d e : ℕ} (he : Planar.AdmissibleMultiplier p n e)
    (hplanar : Planar.IsPlanar (fun x : K ↦ x ^ d)) :
    Planar.DegreeInequality p n e d := by
  have hd : 0 < d := by
    by_contra hd
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    have hinjective := (hplanar (1 : K) one_ne_zero).injective
    have hzeroone : (0 : K) = 1 := by
      apply hinjective
      simp
    exact zero_ne_one hzeroone
  have hmodulus : 0 < Planar.exponentModulus p n := by
    unfold Planar.exponentModulus
    exact Nat.sub_pos_of_lt
      (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)
  have hmonomial_ne_zero : (fun x : K ↦ x ^ e) ≠ 0 := by
    intro hzero
    have hAtOne := congrFun hzero (1 : K)
    simp at hAtOne
  have hcardEq : Fintype.card K = p ^ n := by
    simpa [HasFieldOrder, fieldOrder] using hcard
  have hrange_lt_card {a : ℕ} (ha : InExponentRange p n a) :
      a < Fintype.card K := by
    change a ≤ Planar.exponentModulus p n at ha
    rw [Planar.exponentModulus, ← hcardEq] at ha
    have hcardPos : 0 < Fintype.card K := Fintype.card_pos
    omega
  have heRange : InExponentRange p n e := he.2
  have hstarRange : InExponentRange p n (Planar.star p n e d) := by
    change Planar.star p n e d ≤ Planar.exponentModulus p n
    unfold Planar.star
    exact Planar.residue_le_modulus hmodulus
  have hcomposition :
      (fun x : K ↦ x ^ e) ∘ (fun x : K ↦ x ^ d) =
        fun x : K ↦ x ^ Planar.star p n e d := by
    calc
      (fun x : K ↦ x ^ e) ∘ (fun x : K ↦ x ^ d) =
          (fun x : K ↦ x ^ (e * d)) := by
            funext x
            simp only [Function.comp_apply]
            rw [← pow_mul, Nat.mul_comm]
      _ = fun x : K ↦ x ^ Planar.star p n e d :=
        pow_mul_eq_star hn hcard he hd
  have hdegreeComp :
      algebraicDegree p
          ((fun x : K ↦ x ^ e) ∘ (fun x : K ↦ x ^ d)) =
        Planar.digitWeight p (Planar.star p n e d) := by
    rw [hcomposition]
    exact algebraicDegree_monomial p _ (hrange_lt_card hstarRange)
  have hdegreeE :
      algebraicDegree p (fun x : K ↦ x ^ e) = Planar.digitWeight p e :=
    algebraicDegree_monomial p e (hrange_lt_card heRange)
  have hgeneral := degreeBound hn hcard hplanar hmonomial_ne_zero
  unfold DegreeBoundInequality at hgeneral
  rw [hdegreeComp, hdegreeE] at hgeneral
  unfold Planar.DegreeInequality Planar.delta Planar.digitTop
  have hgeneralZ :
      ((2 * Planar.digitWeight p (Planar.star p n e d) : ℕ) : ℤ) ≤
        ((2 * Planar.digitWeight p e + n * (p - 1) : ℕ) : ℤ) := by
    exact_mod_cast hgeneral
  omega

end PlanarDegreeBound
