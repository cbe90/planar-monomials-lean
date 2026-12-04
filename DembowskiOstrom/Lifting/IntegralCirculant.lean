module

public import DembowskiOstrom.Lifting.ThetaBound

@[expose] public section

/-!
# The integral circulant

Write-up: `lifting.tex`, Section "The integral circulant", `prop:intcirc` (with `eq:cbound`).

`liftingCoeff p σ U a = c_a = p θ_a - θ_{a-σ}` (rounded to an integer; it is an integer
when `U` is a graph, `liftingCoeff_eq`).  The circulant `Γ = ∑_a c_a S^a` is
`circulant (liftingCoeff p σ U)`; the proof of `thm:general` uses this specific circulant,
so `integral_circulant` is stated for it (which implies the existential form of the
write-up).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

variable {G : Type*} [AddCommGroup G]

/-- The coefficients `c_a = p θ_a - θ_{a-σ}` of the integral circulant (write-up: proof of
`prop:intcirc`), rounded to the nearest integer. -/
noncomputable def liftingCoeff (p : ℕ) (σ : G) (U : AddSubgroup (FamilyPair G)) (a : G) : ℤ :=
  round ((p : ℝ) * liftingTheta p σ U a - liftingTheta p σ U (a - σ))

/-- A graph homomorphism maps `0` to `0`. -/
theorem IsGraphHom.apply_zero_eq_zero {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {F : (G → UnitAddCircle) → (G → UnitAddCircle)} (hF : IsGraphHom p σ U F) : F 0 = 0 := by
  have h := hF.map_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  have h' : F 0 + 0 = F 0 + F 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

/-- The restriction of a graph homomorphism `F` to `H_{G,σ}`, as an additive map. -/
noncomputable def IsGraphHom.addHomOnConfigurations {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} {F : (G → UnitAddCircle) → (G → UnitAddCircle)}
    (hF : IsGraphHom p σ U F) : configurations p σ →+ (G → UnitAddCircle) :=
  AddMonoidHom.mk' (fun x => F x) (fun x y => hF.map_add x x.2 y y.2)

/-- A graph homomorphism commutes with integer linear combinations of configurations. -/
theorem IsGraphHom.map_sum_zsmul_configurations {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)}
    {F : (G → UnitAddCircle) → (G → UnitAddCircle)} (hF : IsGraphHom p σ U F)
    {ι : Type*} (s : Finset ι) (z : ι → ℤ) (y : ι → G → UnitAddCircle)
    (hy : ∀ i, y i ∈ configurations p σ) :
    F (∑ i ∈ s, z i • y i) = ∑ i ∈ s, z i • F (y i) := by
  have h1 : (∑ i ∈ s, z i • y i) =
      ((∑ i ∈ s, z i • (⟨y i, hy i⟩ : configurations p σ) : configurations p σ) :
        G → UnitAddCircle) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [h1]
  change hF.addHomOnConfigurations _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

/-- A graph homomorphism commutes with multiplication by natural numbers on `H`. -/
theorem IsGraphHom.map_nsmul_configuration {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    {F : (G → UnitAddCircle) → (G → UnitAddCircle)} (hF : IsGraphHom p σ U F)
    {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) (k : ℕ) :
    F (k • x) = k • F x := by
  have := hF.map_sum_zsmul_configurations {()} (fun _ => (k : ℤ)) (fun _ => x) (fun _ => hx)
  simpa [natCast_zsmul] using this

/-- The projection `ℝ → ℝ/ℤ` commutes with finite sums. -/
theorem coe_finsetSum_unitAddCircle {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : UnitAddCircle) = ∑ i ∈ s, ((f i : ℝ) : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f s

/-- A real number whose class in `ℝ/ℤ` is `0` is an integer. -/
theorem exists_int_eq_of_coe_eq_zero {t : ℝ} (ht : (t : UnitAddCircle) = 0) :
    ∃ m : ℤ, (m : ℝ) = t := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 ht
  exact ⟨m, by simpa using hm⟩

variable [Fintype G]

/-- **The numbers `c_a` are integers** (write-up: proof of `prop:intcirc`, first step).
`p u^{(a)} = u^{(a-σ)}` (`lem:units`(a)), so `p θ_a` and `θ_{a-σ}` represent the same point
of `ℝ/ℤ`. -/
theorem liftingCoeff_eq {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G} {U : AddSubgroup (FamilyPair G)}
    (hD : IsLiftingDatum r ε p σ U) (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G))))
    (a : G) :
    (liftingCoeff p σ U a : ℝ) = p * liftingTheta p σ U a - liftingTheta p σ U (a - σ) := by
  have hp2 := hD.prime.two_le
  have h1 : graphFun (U : Set (FamilyPair G)) (elementaryConfig p σ (a - σ)) =
      p • graphFun (U : Set (FamilyPair G)) (elementaryConfig p σ a) := by
    rw [← nsmul_elementaryConfig hp2,
      hF.map_nsmul_configuration (elementaryConfig_mem_configurations hp2 σ a)]
  have h2 : (((p * liftingTheta p σ U a - liftingTheta p σ U (a - σ) : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    unfold liftingTheta
    rw [(centredRep_spec _).2.2.1, (centredRep_spec _).2.2.1, h1]
    simp
  obtain ⟨m, hm⟩ := exists_int_eq_of_coe_eq_zero h2
  unfold liftingCoeff
  rw [← hm, round_intCast]

/-- **Bound for the coefficients** (write-up: proof of `prop:intcirc`, `eq:cbound`).
`∑ |c_a| ≤ ∑ c_a² ≤ 2(p² + 1) Θ ≤ 4 p² Θ`. -/
theorem sum_natAbs_liftingCoeff_le {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G)))) :
    ((∑ a, (liftingCoeff p σ U a).natAbs : ℕ) : ℝ) ≤ 4 * (p : ℝ) ^ 2 * liftingThetaSq p σ U := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hD.prime.one_lt.le
  set θ := liftingTheta p σ U
  have habs : ∀ a, ((liftingCoeff p σ U a).natAbs : ℝ) ≤ (liftingCoeff p σ U a : ℝ) ^ 2 := by
    intro a
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases eq_or_ne (liftingCoeff p σ U a) 0 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ |((liftingCoeff p σ U a : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      rw [← sq_abs]
      nlinarith
  have hsq : ∀ a, (liftingCoeff p σ U a : ℝ) ^ 2 ≤ 2 * p ^ 2 * θ a ^ 2 + 2 * θ (a - σ) ^ 2 := by
    intro a
    rw [liftingCoeff_eq hD hF a]
    nlinarith [sq_nonneg ((p : ℝ) * θ a + θ (a - σ))]
  have hshift : ∑ a, θ (a - σ) ^ 2 = ∑ a, θ a ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight σ) _ _ (fun _ => rfl)
  have hΘ : 0 ≤ liftingThetaSq p σ U := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc ((∑ a, (liftingCoeff p σ U a).natAbs : ℕ) : ℝ)
      = ∑ a, ((liftingCoeff p σ U a).natAbs : ℝ) := by push_cast; rfl
    _ ≤ ∑ a, (2 * p ^ 2 * θ a ^ 2 + 2 * θ (a - σ) ^ 2) :=
        Finset.sum_le_sum fun a _ => (habs a).trans (hsq a)
    _ = 2 * p ^ 2 * liftingThetaSq p σ U + 2 * liftingThetaSq p σ U := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
        rfl
    _ ≤ 4 * (p : ℝ) ^ 2 * liftingThetaSq p σ U := by
        have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hΘ]

/-- **`F(x)_0 = (Γx)_0`** (write-up: proof of `prop:intcirc`, step "The graph of `Γ`"). -/
theorem graphFun_apply_zero_eq_circulant {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G))))
    {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) :
    graphFun (U : Set (FamilyPair G)) x 0 = circulant (liftingCoeff p σ U) x 0 := by
  have hp2 := hD.prime.two_le
  have hFx : graphFun (U : Set (FamilyPair G)) x =
      ∑ j, digit p x j • graphFun (U : Set (FamilyPair G)) (elementaryConfig p σ j) := by
    conv_lhs => rw [eq_sum_digit_smul_elementaryConfig hp2 hx]
    exact hF.map_sum_zsmul_configurations _ _ _
      (fun j => elementaryConfig_mem_configurations hp2 σ j)
  have hθ : ∀ j, graphFun (U : Set (FamilyPair G)) (elementaryConfig p σ j) 0 =
      ((liftingTheta p σ U j : ℝ) : UnitAddCircle) :=
    fun j => ((centredRep_spec _).2.2.1).symm
  have h1 : graphFun (U : Set (FamilyPair G)) x 0 =
      ((∑ j, (digit p x j : ℝ) * liftingTheta p σ U j : ℝ) : UnitAddCircle) := by
    rw [hFx, Finset.sum_apply, coe_finsetSum_unitAddCircle]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, hθ, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  have h2 : ∑ j, (digit p x j : ℝ) * liftingTheta p σ U j =
      ∑ j, (liftingCoeff p σ U j : ℝ) * frac (x j) := by
    simp_rw [digit_eq_sub hp2 hx, liftingCoeff_eq hD hF, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [← Fintype.sum_equiv (Equiv.subRight σ)
        (fun j => frac (x j) * liftingTheta p σ U (j - σ))
        (fun j => frac (x (j + σ)) * liftingTheta p σ U j)
        (fun j => by rw [Equiv.subRight_apply, sub_add_cancel])]
      exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : circulant (liftingCoeff p σ U) x 0 =
      ((∑ j, (liftingCoeff p σ U j : ℝ) * frac (x j) : ℝ) : UnitAddCircle) := by
    unfold circulant
    rw [coe_finsetSum_unitAddCircle]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, coe_frac]
  rw [h1, h2, h3]

/-- **The graph of `Γ`** (write-up: proof of `prop:intcirc`, second step).  By
`lem:units`(b), `x = ∑_a D_a(x) u^{(a)}`, so `F(x)_0` is represented by
`∑_a D_a(x) θ_a = ∑_a c_a {x_a}`, i.e. `F(x)_0 = (Γ x)_0`; by shift equivariance
`F(x) = Γ x` and `U = {(x, Γ x) : x ∈ H}`. -/
theorem coe_eq_circulantGraph_liftingCoeff {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hF : IsGraphHom p σ U (graphFun (U : Set (FamilyPair G)))) :
    (U : Set (FamilyPair G)) = circulantGraph p σ (liftingCoeff p σ U) := by
  have hFΓ : ∀ x ∈ configurations p σ,
      graphFun (U : Set (FamilyPair G)) x = circulant (liftingCoeff p σ U) x := by
    intro x hx
    funext g
    have h1 := graphFun_apply_zero_eq_circulant hD hF (shift_mem_configurations hx g)
    rw [hF.shift_comm x hx g] at h1
    simp only [shift, zero_add] at h1
    rw [h1]
    unfold circulant
    simp only [zero_add, shift]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_comm a g]
  rw [hF.graph_eq]
  ext ⟨x, y⟩
  simp only [circulantGraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, rfl⟩; exact ⟨hx, hFΓ x hx⟩
  · rintro ⟨hx, rfl⟩; exact ⟨hx, (hFΓ x hx).symm⟩

/-- **The sum of the coefficients** (write-up: proof of `prop:intcirc`, third step).  If
`U = {(x, Γ x)}` for an integral circulant with `∑ |c_a| + 4 ≤ p`, then `∑ c_a = 2`: the
constant configuration `ω = (1/(p-1))_g` satisfies `(ω, 2ω) ∈ U` by (L4), so
`∑ c_a ≡ 2 (mod p-1)`. -/
theorem sum_eq_two_of_coe_eq_circulantGraph {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U) {c : G → ℤ}
    (hc : (U : Set (FamilyPair G)) = circulantGraph p σ c)
    (hp : ∑ a, (c a).natAbs + 4 ≤ p) : ∑ a, c a = 2 := by
  have hp2 := hD.prime.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  set ω : G → UnitAddCircle := fun _ => (((1 : ℝ) / (p - 1) : ℝ) : UnitAddCircle) with hω
  have hωH : ω ∈ configurations p σ := by
    intro g
    simp only [hω]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have : (p : ℝ) * (1 / (p - 1)) = 1 / (p - 1) + 1 := by field_simp; ring
    rw [this, AddCircle.coe_add]
    simp
  obtain ⟨i₀, j₀, hL4⟩ := hD.twoShift
  have hmem := hL4 ω hωH (fun _ _ _ => rfl)
  rw [← SetLike.mem_coe, hc] at hmem
  obtain ⟨-, h2⟩ := hmem
  have h0 := congrFun h2 0
  simp only [shift, hω, Pi.add_apply, circulant] at h0
  -- `2 ω_0 = (∑ c_a) ω_0`
  set S := ∑ a, c a with hS
  set t : ℝ := 1 / ((p : ℝ) - 1) with ht
  have e1 : ((t : ℝ) : UnitAddCircle) + (t : UnitAddCircle) = (((2 * t : ℝ)) : UnitAddCircle) := by
    rw [← AddCircle.coe_add, two_mul]
  have e2 : ∑ a, c a • ((t : ℝ) : UnitAddCircle) = (((S : ℝ) * t : ℝ) : UnitAddCircle) := by
    rw [← Finset.sum_smul, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  have h3 : (((2 * t - S * t : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, ← e1, ← e2, h0, sub_self]
  obtain ⟨m, hm⟩ := exists_int_eq_of_coe_eq_zero h3
  have hm' : (m : ℝ) * ((p : ℝ) - 1) = 2 - S := by
    rw [hm, ht]; field_simp
  have hmz : m * ((p : ℤ) - 1) = 2 - S := by exact_mod_cast hm'
  set N : ℤ := ((∑ a, (c a).natAbs : ℕ) : ℤ) with hN
  have hSabs : |S| ≤ N := by
    rw [hS, hN]; push_cast
    exact Finset.abs_sum_le_sum_abs _ _
  have hp' : N + 4 ≤ p := by rw [hN]; exact_mod_cast hp
  obtain ⟨hS1, hS2⟩ := abs_le.1 hSabs
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : m * ((p : ℤ) - 1) ≤ -((p : ℤ) - 1) := by nlinarith
    linarith
  · subst hm0; linarith
  · have : (p : ℤ) - 1 ≤ m * ((p : ℤ) - 1) := by nlinarith
    linarith

/-- **Integral circulant** (write-up: `prop:intcirc`).  For every `r ≥ 1` there are
`p₃(r)`, `ε₂(r) > 0` and `M(r) ≥ 2` such that for every lifting datum `(p, G, σ, U)` of index
`r` and defect `ε₂(r)` with `p ≥ p₃(r)`: `U` is the graph of the homomorphism `graphFun U`
(`prop:graphprop`), and the integral circulant `Γ = ∑_a c_a S^a` with
`c = liftingCoeff p σ U` satisfies `∑ c_a = 2`, `∑ |c_a| ≤ M(r)` and
`U = {(x, Γ x) : x ∈ H}`.  (Stated for the specific `c` constructed in the proof, which is
the circulant used in the proof of `thm:general`.) -/
theorem integral_circulant (r : ℕ) (hr : 1 ≤ r) :
    ∃ (p₃ : ℕ) (ε₂ : ℝ) (M : ℕ), 0 < ε₂ ∧ 2 ≤ M ∧
      ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G)
        (U : AddSubgroup (FamilyPair G)), p₃ ≤ p → IsLiftingDatum r ε₂ p σ U →
          IsGraphHom p σ U (graphFun (U : Set (FamilyPair G))) ∧
          ∑ a, liftingCoeff p σ U a = 2 ∧ ∑ a, (liftingCoeff p σ U a).natAbs ≤ M ∧
          (U : Set (FamilyPair G)) = circulantGraph p σ (liftingCoeff p σ U) := by
  obtain ⟨p₁, ε₁, hε₁, hGP⟩ := graph_property r hr
  obtain ⟨p₂, ε₂, M₀, hε₂, hΘ⟩ := thetaSq_bound r hr
  set M : ℕ := max 2 ⌈4 * M₀⌉₊ with hM
  refine ⟨max (max p₁ p₂) (M + 4), min ε₁ ε₂, M, lt_min hε₁ hε₂, le_max_left _ _,
    fun p G _ _ σ U hp hD => ?_⟩
  have hp₁ : p₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp₂ : p₂ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hpM : M + 4 ≤ p := le_trans (le_max_right _ _) hp
  have hD₁ := hD.mono (min_le_left ε₁ ε₂)
  have hD₂ := hD.mono (min_le_right ε₁ ε₂)
  have hF := (hGP p G σ U hp₁ hD₁).1
  have hU := coe_eq_circulantGraph_liftingCoeff hD hF
  have hbound : ∑ a, (liftingCoeff p σ U a).natAbs ≤ M := by
    have h1 := sum_natAbs_liftingCoeff_le hD hF
    have h2 := hΘ p G σ U hp₂ hD₂
    have h3 : ((∑ a, (liftingCoeff p σ U a).natAbs : ℕ) : ℝ) ≤ M := by
      calc ((∑ a, (liftingCoeff p σ U a).natAbs : ℕ) : ℝ) ≤ 4 * M₀ := by linarith
        _ ≤ ⌈4 * M₀⌉₊ := Nat.le_ceil _
        _ ≤ M := by exact_mod_cast le_max_right _ _
    exact_mod_cast h3
  exact ⟨hF, sum_eq_two_of_coe_eq_circulantGraph hD hU (by omega), hbound, hU⟩

end DembowskiOstrom
