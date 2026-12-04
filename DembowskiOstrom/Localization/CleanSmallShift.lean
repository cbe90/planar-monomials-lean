module

public import DembowskiOstrom.Localization.CleanCommon
public import DembowskiOstrom.Localization.BasicInequality
public import DembowskiOstrom.Localization.SignMultiplier

@[expose] public section

/-!
# The clean clusters, small shift

Write-up: `localization.tex`, Section "The clean clusters" (`sec:clean`),
`prop:clean`(a): if `|t| ≤ v`, then `Π b_𝔠 = 0` for every clean cluster `𝔠`.

The proof (by contradiction, via `prop:basic`) is split into:
* `IsValid.isRelation_xiA`: `(ξ, η' + G)` is a relation, with
  `ξ = X^{-\tilde s} Z A` (`xiA`), `η' = X^{-\tilde s} Z (B - B_𝔠)` (`etaA`);
* `IsValid.cleanA_disjoint`: condition (B2);
* `IsValid.cleanA_bounds`: conditions (B3), (B4) and `1 ≤ λ₁ ≤ b`;
* `IsValid.cleanA_sum`: condition (B5);
* `IsValid.cleanA_basicHyp`: all hypotheses of `prop:basic` with `r = 1`, `j₁ = 0`,
  `G₁ = G`, `b₁ = 1000 v`, `λ₁ = 4v + θ` and the family belonging to `𝓔₀`;
* `IsValid.piElem_mul_coeffB_eq_zero`: the conclusion (numerical contradiction).
Here `(Z, G)` is any pair as in `lem:signmultiplier` for `Δ̃ = X^{-\tilde s} B_𝔠` and
`k = v`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

namespace ClusterData

/-- `ξ = X^{-\tilde s} Z A` (write-up: proof of `prop:clean`(a)). -/
noncomputable def xiA (D : ClusterData p n n₀ R) (s : ZMod n₀) (Z : CyclicPoly n) :
    CyclicPoly n :=
  xPow (-liftRes n s) * Z * D.A

/-- `η' = X^{-\tilde s} Z (B - B_𝔠)` (write-up: proof of `prop:clean`(a)). -/
noncomputable def etaA (D : ClusterData p n n₀ R) (s : ZMod n₀) (Z : CyclicPoly n) :
    CyclicPoly n :=
  xPow (-liftRes n s) * Z * (D.B - D.partB s)

variable {D : ClusterData p n n₀ R}

/-! ### Auxiliary bounds -/

/-- `𝓔₁ = [0, b)` for `r = 1`, `j₁ = 0`, `b₁ = b`. -/
theorem basicUnion_single (k : ℕ) :
    basicUnion n₀ ![(0 : ZMod n)] ![k] = cycInterval (0 : ZMod n₀) k := by
  unfold basicUnion basicInterval
  rw [Finset.univ_unique, Finset.singleton_biUnion]
  simp [residue_zero]

/-- `η' + ∑_{ν ≤ 1} X^{j_ν} G_ν = η' + G` for `r = 1`, `j₁ = 0`. -/
theorem rowSum_single (η' : CyclicPoly n) (G : CyclicPoly R) :
    rowSum n n₀ η' ![(0 : ZMod n)] ![G] = η' + incl n n₀ G := by
  simp [rowSum, xPow_zero']

/-- `‖X^{-\tilde s} B_𝔠‖₁ ≤ ‖B‖₁` and `|supp₀ (X^{-\tilde s} B_𝔠)| ≤ |supp B|`. -/
theorem IsValid.tildeB_bounds (hD : D.IsValid) (s : ZMod n₀) :
    l1Norm (D.tildeB s) ≤ l1Norm D.B ∧ (supp0 n₀ (D.tildeB s)).card ≤ numTerms D.B := by
  have hS' := hD.loc.toSubringSetup
  refine ⟨?_, ?_⟩
  · rw [tildeB, l1Norm_xPow_mul]
    exact l1Norm_restrictRes_le _ _
  · refine (card_supp0_xPow_mul_le hS' _ _).trans ((card_supp0_le_numTerms _).trans ?_)
    rw [numTerms_eq_card_supp, numTerms_eq_card_supp]
    exact Finset.card_le_card fun j hj ↦ (mem_supp_restrictRes hj).2

/-- **The relation of part (a)** (write-up: step in proof of `prop:clean`(a)): if
`(Z Δ̃)(p) = G(p)` with `Δ̃ = X^{-\tilde s} B_𝔠`, then `(ξ, η' + G)` is a relation for
`d`. -/
theorem IsValid.isRelation_xiA (hD : D.IsValid) (s : ZMod n₀) {Z : CyclicPoly n}
    {G : CyclicPoly R} (hZG : evalAtP p n (Z * D.tildeB s) = evalAtP p n (incl n n₀ G)) :
    IsRelation p n D.d (D.xiA s Z) (D.etaA s Z + incl n n₀ G) := by
  have hp : 0 < p := by have := hD.loc.five_le_p; omega
  have hn := hD.loc.toSubringSetup.n_pos
  have hrel := hD.rel
  unfold IsRelation at hrel ⊢
  unfold xiA etaA
  rw [evalAtP_add, ← hZG]
  unfold tildeB partB
  simp only [evalAtP_mul hp hn, evalAtP_sub]
  linear_combination (evalAtP p n (xPow (-liftRes n s)) * evalAtP p n Z) * hrel

/-- **Condition (B2) in part (a)** (write-up: step in proof of `prop:clean`(a)): if `𝔠`
(head `s`) is clean and `Z` has width at most `3v`, then
`I = ⋃_{y ∈ supp₀ ξ} [y, y+θ)` is disjoint from `𝓔₀ ∪ (𝓔₀ - t)` and
`I' = ⋃_{y ∈ supp₀ η'} [y, y+θ)` is disjoint from `𝓔₀`. -/
theorem IsValid.cleanA_disjoint (hD : D.IsValid) {s : ZMod n₀} (hs : s ∈ D.heads)
    (hcl : D.IsClean s) {Z : CyclicPoly n} (hZ : HasWidthLE n₀ (3 * D.v) Z) :
    Disjoint (thicken (supp0 n₀ (D.xiA s Z)) D.theta) (D.E0 ∪ D.E0.image (· - D.t)) ∧
      Disjoint (thicken (supp0 n₀ (D.etaA s Z)) D.theta) D.E0 := by
  have hS' := hD.loc.toSubringSetup
  have : NeZero n₀ := ⟨hS'.n₀_pos.ne'⟩
  obtain ⟨h1, h2, hb⟩ := hD.sizes
  have hθv : 4 * D.theta ≤ D.v := by omega
  have hmarks : ∀ y ∈ D.tags, y ∈ D.marks := fun y hy ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have hfar : ∀ y ∈ D.tags, 1000 * D.v < cabs (y - s) := fun y hy ↦
    hD.far_of_not_mem_cluster hs (hmarks y hy) (Finset.disjoint_right.mp hcl hy)
  have htag1 : ∀ i ∈ supp0 n₀ D.A, i ∈ D.tags := fun i hi ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have htag2 : ∀ i ∈ supp0 n₀ D.A, i + D.t ∈ D.tags := fun i hi ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  constructor
  · rw [thicken, Finset.disjoint_biUnion_left]
    intro y hy
    obtain ⟨z, hz, i, hi, rfl⟩ := mem_supp0_xPow_mul_mul hS' hy
    have hδ := val_le_of_mem_supp0 hZ hz
    have hzeq : ((z.val : ℕ) : ZMod n₀) = z := ZMod.natCast_zmod_val z
    rw [Finset.disjoint_union_right]
    constructor
    · have := disjoint_cycInterval_of_far hθv hb (hfar i (htag1 i hi)) (δ := z.val) (by omega)
      rwa [hzeq] at this
    · have hdis := disjoint_cycInterval_of_far hθv hb (hfar (i + D.t) (htag2 i hi))
        (δ := z.val) (by omega)
      rw [hzeq] at hdis
      rw [Finset.disjoint_left] at hdis ⊢
      intro x hx hxE
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxE
      refine hdis ?_ he
      obtain ⟨l, hl, hxl⟩ := mem_cycInterval.mp hx
      exact mem_cycInterval.mpr ⟨l, hl, by linear_combination hxl⟩
  · rw [thicken, Finset.disjoint_biUnion_left]
    intro y hy
    obtain ⟨z, hz, i, hi, rfl⟩ := mem_supp0_xPow_mul_mul hS' hy
    have hδ := val_le_of_mem_supp0 hZ hz
    have hzeq : ((z.val : ℕ) : ZMod n₀) = z := ZMod.natCast_zmod_val z
    obtain ⟨hiB, hic⟩ := mem_supp0_sub_restrictRes (K := D.cluster s) (E := D.B) hi
    have hm : i ∈ D.marks := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hiB))
    have := disjoint_cycInterval_of_far hθv hb (hD.far_of_not_mem_cluster hs hm hic)
      (δ := z.val) (by omega)
    rwa [hzeq] at this

/-- **Conditions (B3), (B4) in part (a)** (write-up: step in proof of `prop:clean`(a)):
for `(Z, G)` as in `lem:signmultiplier` (with `k = v`), `m ≤ M₀⁴`, every coefficient `c` of
`ξ` and of `η'` satisfies `m |c| < p^{θ-1}`, every coefficient of `G` has absolute value
at most `p^{λ₁ - 1}` with `λ₁ = 4v + θ`, and `1 ≤ λ₁ ≤ b = 1000 v`. -/
theorem IsValid.cleanA_bounds (hD : D.IsValid) {s : ZMod n₀} (_hs : s ∈ D.heads)
    {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : IsSignMultiplier p n₀ R D.v (D.tildeB s) Z G) :
    (supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card ≤ D.M0 ^ 4 ∧
      (∀ i, ((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card) *
        ((D.xiA s Z).coeff i).natAbs < p ^ (D.theta - 1)) ∧
      (∀ i, ((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card) *
        ((D.etaA s Z).coeff i).natAbs < p ^ (D.theta - 1)) ∧
      (∀ q, (G.coeff q).natAbs ≤ p ^ (4 * D.v + D.theta - 1)) ∧
      1 ≤ 4 * D.v + D.theta ∧ 4 * D.v + D.theta ≤ 1000 * D.v := by
  have hS' := hD.loc.toSubringSetup
  have hp : 2 ≤ p := by have := hD.loc.five_le_p; omega
  obtain ⟨hθ1, hθ2, -⟩ := hD.sizes
  obtain ⟨hM0, hM1⟩ := hD.one_le_M0_M1
  obtain ⟨hA1, hB1, hA0, hB0⟩ := le_M0_M1 (D := D)
  obtain ⟨hΔ1, hΔ0⟩ := hD.tildeB_bounds s
  obtain ⟨hθp, hθlt⟩ := hD.theta_bound
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  -- the number of residues
  have hZcard := hZG.card_supp0_Z
  have hξ : (supp0 n₀ (D.xiA s Z)).card ≤ (supp0 n₀ (D.tildeB s)).card ^ 3 * numTerms D.A := by
    unfold xiA
    rw [mul_assoc]
    refine (card_supp0_xPow_mul_le hS' _ _).trans ((card_supp0_mul_le hS' _ _).trans ?_)
    exact Nat.mul_le_mul hZcard (card_supp0_le_numTerms _)
  have hη : (supp0 n₀ (D.etaA s Z)).card ≤ (supp0 n₀ (D.tildeB s)).card ^ 3 * numTerms D.B := by
    unfold etaA
    rw [mul_assoc]
    refine (card_supp0_xPow_mul_le hS' _ _).trans ((card_supp0_mul_le hS' _ _).trans ?_)
    refine Nat.mul_le_mul hZcard ?_
    refine (Finset.card_le_card fun y hy ↦ (mem_supp0_sub_restrictRes hy).1).trans
      (card_supp0_le_numTerms _)
  have hcube : (supp0 n₀ (D.tildeB s)).card ^ 3 ≤ D.M0 ^ 3 :=
    Nat.pow_le_pow_left (hΔ0.trans hB0) 3
  have hm : (supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card ≤ D.M0 ^ 4 := by
    calc (supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card
        ≤ D.M0 ^ 3 * numTerms D.A + D.M0 ^ 3 * numTerms D.B :=
          Nat.add_le_add (hξ.trans (Nat.mul_le_mul_right _ hcube))
            (hη.trans (Nat.mul_le_mul_right _ hcube))
      _ = D.M0 ^ 3 * D.M0 := by rw [← mul_add]; rfl
      _ = D.M0 ^ 4 := by ring
  -- the norms
  have hZ1 := hZG.l1Norm_Z_le
  have hΔ4 : l1Norm (D.tildeB s) ^ 3 ≤ D.M1 ^ 3 := Nat.pow_le_pow_left (hΔ1.trans hB1) 3
  have hξ1 : l1Norm (D.xiA s Z) ≤ 8 * R ^ 4 * D.M1 ^ 4 := by
    unfold xiA
    rw [mul_assoc, l1Norm_xPow_mul]
    calc l1Norm (Z * D.A) ≤ l1Norm Z * l1Norm D.A := l1Norm_mul_le _ _
      _ ≤ (8 * R ^ 4 * D.M1 ^ 3) * D.M1 :=
          Nat.mul_le_mul (hZ1.trans (Nat.mul_le_mul_left _ hΔ4)) hA1
      _ = 8 * R ^ 4 * D.M1 ^ 4 := by ring
  have hη1 : l1Norm (D.etaA s Z) ≤ 8 * R ^ 4 * D.M1 ^ 4 := by
    unfold etaA
    rw [mul_assoc, l1Norm_xPow_mul]
    calc l1Norm (Z * (D.B - D.partB s)) ≤ l1Norm Z * l1Norm (D.B - D.partB s) :=
          l1Norm_mul_le _ _
      _ ≤ (8 * R ^ 4 * D.M1 ^ 3) * D.M1 :=
          Nat.mul_le_mul (hZ1.trans (Nat.mul_le_mul_left _ hΔ4))
            ((l1Norm_sub_restrictRes_le _ _).trans hB1)
      _ = 8 * R ^ 4 * D.M1 ^ 4 := by ring
  have hM04 : D.M0 ^ 4 ≤ D.M0 ^ 8 := Nat.pow_le_pow_right hM0 (by norm_num)
  have hM14 : D.M1 ^ 4 ≤ D.M1 ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  have hkey : D.M0 ^ 4 * (8 * R ^ 4 * D.M1 ^ 4) ≤ 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 := by
    calc D.M0 ^ 4 * (8 * R ^ 4 * D.M1 ^ 4) ≤ D.M0 ^ 8 * (32 * R ^ 4 * D.M1 ^ 8) :=
          Nat.mul_le_mul hM04 (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hM14)
      _ = 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 := by ring
  have hcoef : ∀ (E : CyclicPoly n), l1Norm E ≤ 8 * R ^ 4 * D.M1 ^ 4 → ∀ i,
      ((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card) * (E.coeff i).natAbs <
        p ^ (D.theta - 1) := by
    intro E hE i
    calc ((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card) * (E.coeff i).natAbs
        ≤ D.M0 ^ 4 * (8 * R ^ 4 * D.M1 ^ 4) :=
          Nat.mul_le_mul hm ((natAbs_coeff_le_l1Norm E i).trans hE)
      _ ≤ 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 := hkey
      _ ≤ p ^ (D.theta - 2) := hθp
      _ < p ^ (D.theta - 1) := hθlt
  refine ⟨hm, hcoef _ hξ1, hcoef _ hη1, fun q ↦ ?_, by omega, by omega⟩
  -- the coefficients of `G`
  have hG1 := hZG.l1Norm_G_le
  calc (G.coeff q).natAbs ≤ l1Norm G := natAbs_coeff_le_l1Norm G q
    _ ≤ 8 * R ^ 4 * p ^ (4 * D.v) * l1Norm (D.tildeB s) ^ 4 := hG1
    _ ≤ 8 * R ^ 4 * p ^ (4 * D.v) * D.M1 ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hΔ1.trans hB1) 4)
    _ ≤ p ^ (4 * D.v) * (32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8) := by
        have h8 : 1 ≤ D.M0 ^ 8 := Nat.one_le_pow _ _ hM0
        calc 8 * R ^ 4 * p ^ (4 * D.v) * D.M1 ^ 4
            ≤ p ^ (4 * D.v) * (32 * R ^ 4 * 1 * D.M1 ^ 8) := by
              rw [show 8 * R ^ 4 * p ^ (4 * D.v) * D.M1 ^ 4 =
                p ^ (4 * D.v) * (8 * R ^ 4 * 1 * D.M1 ^ 4) by ring]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (by norm_num))) hM14)
          _ ≤ p ^ (4 * D.v) * (32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8))
    _ ≤ p ^ (4 * D.v) * p ^ (D.theta - 2) := Nat.mul_le_mul_left _ hθp
    _ = p ^ (4 * D.v + D.theta - 2) := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ p ^ (4 * D.v + D.theta - 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Condition (B5) in part (a)** (write-up: step in proof of `prop:clean`(a)):
`∑_s a_s > 3 (p-1)(|I| + |I'|)` for the family belonging to `𝓔₀`. -/
theorem IsValid.cleanA_sum [NeZero n₀] (hD : D.IsValid) {s : ZMod n₀} (hs : s ∈ D.heads)
    {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : IsSignMultiplier p n₀ R D.v (D.tildeB s) Z G) :
    3 * ((p : ℤ) - 1) * (((thicken (supp0 n₀ (D.xiA s Z)) D.theta).card : ℤ) +
        (thicken (supp0 n₀ (D.etaA s Z)) D.theta).card) <
      ∑ y, plainFamily p D.t D.E0 y := by
  obtain ⟨hm, -, -, -, -, -⟩ := hD.cleanA_bounds hs hZG
  obtain ⟨hθ1, hθ2, hb⟩ := hD.sizes
  obtain ⟨hM0, -⟩ := hD.one_le_M0_M1
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  have hp5 := hD.loc.five_le_p
  have hodd : Odd p := hD.loc.prime.odd_of_ne_two (by omega)
  have hprice := sum_plainFamily (p := p) hodd D.t D.E0
  have hU : (D.E0 ∪ D.E0.image (· - D.t)).card ≤ 2 * (1000 * D.v) := by
    have h1 := Finset.card_union_le D.E0 (D.E0.image (· - D.t))
    have h2 : D.E0.card ≤ 1000 * D.v := Finset.card_image_le.trans (Finset.card_range _).le
    have h3 := Finset.card_image_le (s := D.E0) (f := (· - D.t))
    omega
  have hIcard : (thicken (supp0 n₀ (D.xiA s Z)) D.theta).card +
      (thicken (supp0 n₀ (D.etaA s Z)) D.theta).card ≤ D.M0 ^ 4 * D.theta := by
    have h1 := card_thicken_le (supp0 n₀ (D.xiA s Z)) D.theta
    have h2 := card_thicken_le (supp0 n₀ (D.etaA s Z)) D.theta
    calc _ ≤ (supp0 n₀ (D.xiA s Z)).card * D.theta + (supp0 n₀ (D.etaA s Z)).card * D.theta :=
          Nat.add_le_add h1 h2
      _ = ((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card) * D.theta := by ring
      _ ≤ D.M0 ^ 4 * D.theta := Nat.mul_le_mul_right _ hm
  have hM48 : D.M0 ^ 4 * D.theta ≤ D.M0 ^ 8 * D.theta :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM0 (by norm_num))
  have hv : 4 * (D.M0 ^ 4 * D.theta) ≤ D.v := by omega
  have hv1 : 1 ≤ D.v := by
    have : 1 ≤ D.M0 ^ 8 * D.theta := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    omega
  have hIz : ((thicken (supp0 n₀ (D.xiA s Z)) D.theta).card : ℤ) +
      (thicken (supp0 n₀ (D.etaA s Z)) D.theta).card ≤ (D.M0 ^ 4 * D.theta : ℕ) := by
    exact_mod_cast hIcard
  have hUz : ((D.E0 ∪ D.E0.image (· - D.t)).card : ℤ) ≤ 2 * (1000 * D.v : ℕ) := by
    exact_mod_cast hU
  have hn₀z : (4 * (1000 * D.v) : ℕ) ≤ (n₀ : ℤ) := by exact_mod_cast hb
  have hvz : (4 * (D.M0 ^ 4 * D.theta) : ℕ) ≤ (D.v : ℤ) := by exact_mod_cast hv
  have hv1z : (1 : ℤ) ≤ D.v := by exact_mod_cast hv1
  have hp1 : (4 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    linarith
  push_cast at hIz hUz hn₀z hvz
  have hp0 : (0 : ℤ) ≤ (p : ℤ) - 1 := by linarith
  have ha := mul_le_mul_of_nonneg_left (show (2000 : ℤ) * D.v ≤ (n₀ : ℤ) -
    ((D.E0 ∪ D.E0.image (· - D.t)).card : ℤ) by linarith) hp0
  have hb' := mul_le_mul_of_nonneg_left hIz hp0
  have hc := mul_le_mul_of_nonneg_left hvz hp0
  have hd : (0 : ℤ) < ((p : ℤ) - 1) * D.v := mul_pos (by linarith) (by linarith)
  linarith

/-- **The hypotheses of `prop:basic` in part (a)** (write-up: step in proof of
`prop:clean`(a)): `prop:basic` applies with `r = 1`, `j₁ = 0`, `G₁ = G`, `b₁ = 1000 v`,
`λ₁ = 4v + θ`, and the family belonging to `𝓔₀`. -/
theorem IsValid.cleanA_basicHyp [NeZero n₀] (hD : D.IsValid) {s : ZMod n₀}
    (hs : s ∈ D.heads) (hcl : D.IsClean s) {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : IsSignMultiplier p n₀ R D.v (D.tildeB s) Z G) :
    BasicHyp p n n₀ R D.d D.t (plainFamily p D.t D.E0) (D.xiA s Z) (D.etaA s Z)
      ![(0 : ZMod n)] ![G] ![1000 * D.v] ![4 * D.v + D.theta] D.theta := by
  obtain ⟨-, hξ, hη, hG, hl1, hlb⟩ := hD.cleanA_bounds hs hZG
  obtain ⟨hdI, hdI'⟩ := hD.cleanA_disjoint hs hcl hZG.width_Z
  have hp5 := hD.loc.five_le_p
  have hodd : Odd p := hD.loc.prime.odd_of_ne_two (by omega)
  have hEU : basicUnion n₀ ![(0 : ZMod n)] ![1000 * D.v] = D.E0 := basicUnion_single _
  refine
    { a_nonneg := plainFamily_nonneg D.t D.E0
      a_add_le := plainFamily_add_le hodd D.t D.E0
      rel := ?_
      one_le_lam := fun ν ↦ by fin_cases ν; exact hl1
      lam_le_b := fun ν ↦ by fin_cases ν; exact hlb
      one_le_theta := by have := two_le_locTheta p R D.M0 D.M1; exact le_trans (by norm_num) this
      disjoint_E := fun ν ν' hne ↦ absurd (Subsingleton.elim ν ν') hne
      a_eq_zero := fun y hy ↦ by
        rw [hEU] at hy
        exact plainFamily_eq_zero D.t D.E0 hy
      disjoint_I := by rw [hEU]; exact hdI
      disjoint_I' := by rw [hEU]; exact hdI'
      coeff_ξ := hξ
      coeff_η' := hη
      coeff_G := fun ν q ↦ by fin_cases ν; exact hG q
      sum_a := hD.cleanA_sum hs hZG }
  rw [rowSum_single]
  exact hD.isRelation_xiA s hZG.evalAtP_eq

/-- **Clean clusters for a small shift** (write-up: `prop:clean`(a)).  If `|t| ≤ v`, then
`Π b_𝔠 = 0` for every clean cluster `𝔠`. -/
theorem IsValid.piElem_mul_coeffB_eq_zero (hD : D.IsValid) (ht : cabs D.t ≤ D.v)
    {s : ZMod n₀} (hs : s ∈ D.heads) (hcl : D.IsClean s) : piElem R * D.coeffB s = 0 := by
  have hS' := hD.loc.toSubringSetup
  have : NeZero n₀ := ⟨hS'.n₀_pos.ne'⟩
  have hp5 := hD.loc.five_le_p
  by_contra hPi
  obtain ⟨hθ1, hθ2, hb⟩ := hD.sizes
  obtain ⟨hM0, -⟩ := hD.one_le_M0_M1
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  obtain ⟨Z, G, hZG⟩ := exists_isSignMultiplier hS' (by omega) hD.R_ge hD.loc.coprime_R_six
    (k := D.v) (by omega) (hD.hasWidthLE_tildeB hs) hPi
  have hB := hD.cleanA_basicHyp hs hcl hZG
  have hineq := basic_inequality hD.loc hB
  obtain ⟨hm, -, -, -, hl1, hlb⟩ := hD.cleanA_bounds hs hZG
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hineq
  -- the left side
  have hRr : (0 : ℝ) < R := by exact_mod_cast hS'.R_pos
  have hneg : (19 : ℝ) / 25 ≤ (negCount G : ℝ) / R := by
    rw [div_le_div_iff₀ (by norm_num) hRr]
    have := hZG.negCount_ge
    have : ((19 * R : ℕ) : ℝ) ≤ ((25 * negCount G : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hbl : (0 : ℝ) ≤ ((1000 * D.v : ℕ) : ℝ) - ((4 * D.v + D.theta : ℕ) : ℝ) := by
    have : ((4 * D.v + D.theta : ℕ) : ℝ) ≤ ((1000 * D.v : ℕ) : ℝ) := by exact_mod_cast hlb
    linarith
  have hL := mul_le_mul_of_nonneg_right hneg hbl
  -- the right side
  have hodd : Odd p := hD.loc.prime.odd_of_ne_two (by omega)
  have hprice := sum_plainFamily (p := p) hodd D.t D.E0
  have hpr : (4 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hS : (∑ y, (plainFamily p D.t D.E0 y : ℝ)) / ((p : ℝ) - 1) =
      ((n₀ : ℝ) - ((D.E0 ∪ D.E0.image (· - D.t)).card : ℝ)) / 2 := by
    have h := (Int.cast_inj (α := ℝ)).mpr hprice
    push_cast at h
    rw [div_eq_div_iff (by linarith) (by norm_num)]
    linarith
  have hU := card_cycInterval_union_sub_le ht (1000 * D.v)
  have hUr : (((cycInterval (0 : ZMod n₀) (1000 * D.v)) ∪
      (cycInterval 0 (1000 * D.v)).image (· - D.t)).card : ℝ) ≤ 1000 * D.v + D.v := by
    exact_mod_cast hU
  have hIcard : (thicken (supp0 n₀ (D.xiA s Z)) D.theta).card +
      (thicken (supp0 n₀ (D.etaA s Z)) D.theta).card ≤ D.M0 ^ 4 * D.theta := by
    have h1 := card_thicken_le (supp0 n₀ (D.xiA s Z)) D.theta
    have h2 := card_thicken_le (supp0 n₀ (D.etaA s Z)) D.theta
    calc _ ≤ (supp0 n₀ (D.xiA s Z)).card * D.theta + (supp0 n₀ (D.etaA s Z)).card * D.theta :=
          Nat.add_le_add h1 h2
      _ = ((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card) * D.theta := by ring
      _ ≤ D.M0 ^ 4 * D.theta := Nat.mul_le_mul_right _ hm
  have hIr : ((thicken (supp0 n₀ (D.xiA s Z)) D.theta).card : ℝ) +
      (thicken (supp0 n₀ (D.etaA s Z)) D.theta).card ≤ ((D.M0 ^ 4 * D.theta : ℕ) : ℝ) := by
    exact_mod_cast hIcard
  have hm1 : (((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card : ℕ) : ℝ) + 1 ≤
      ((D.M0 ^ 4 * D.theta : ℕ) : ℝ) := by
    have h4 : 1 ≤ D.M0 ^ 4 := Nat.one_le_pow _ _ hM0
    have : (supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card + 1 ≤
        D.M0 ^ 4 * D.theta := by
      calc _ ≤ D.M0 ^ 4 + D.M0 ^ 4 := by omega
        _ = D.M0 ^ 4 * 2 := by ring
        _ ≤ D.M0 ^ 4 * D.theta := Nat.mul_le_mul_left _ hθ2'
    exact_mod_cast this
  have hm2 : (((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card : ℕ) + 1 : ℝ) /
      ((p : ℝ) - 1) ≤ ((D.M0 ^ 4 * D.theta : ℕ) : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have h0 : (0 : ℝ) ≤ (((supp0 n₀ (D.xiA s Z)).card + (supp0 n₀ (D.etaA s Z)).card : ℕ) : ℝ) :=
      by positivity
    nlinarith
  have hM48 : D.M0 ^ 4 * D.theta ≤ D.M0 ^ 8 * D.theta :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM0 (by norm_num))
  have hX : 4 * ((D.M0 ^ 4 * D.theta : ℕ) : ℝ) ≤ D.v := by
    have : 4 * (D.M0 ^ 4 * D.theta) ≤ D.v := by omega
    exact_mod_cast this
  have hθr : 4 * (D.theta : ℝ) ≤ D.v := by
    have : 4 * D.theta ≤ D.v := by
      have : D.theta ≤ D.M0 ^ 8 * D.theta := hθ1
      omega
    exact_mod_cast this
  have hvpos : (8 : ℝ) ≤ D.v := by
    have : 8 ≤ D.v := by
      have h8 : 1 ≤ D.M0 ^ 8 := Nat.one_le_pow _ _ hM0
      have : 2 ≤ D.M0 ^ 8 * D.theta := le_trans hθ2' (Nat.le_mul_of_pos_left _ h8)
      omega
    exact_mod_cast this
  rw [hS] at hineq
  simp only [E0] at hineq
  push_cast at hineq hL hUr hIr hm2 hX
  nlinarith

end ClusterData

end DembowskiOstrom.Localization
