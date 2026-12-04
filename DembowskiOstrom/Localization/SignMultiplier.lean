module

public import DembowskiOstrom.Localization.SignTest

@[expose] public section

/-!
# The sign multiplier

Write-up: `localization.tex`, Section "A sign test" (`sec:signtest`),
`lem:signmultiplier`.

The construction of the proof is made explicit: for `Δ = Δ̃°` and a multiplier `Q`
(supplied by `lem:signtest`),
* `P = T₁Δ · T₂Δ · T₃Δ · T₄Δ` is `signP Δ`,
* `Z = ∑_j γ_j T_j^{-1}(Π Q) ∏_{q ≠ j} T_j^{-1} T_q Δ̃` is `signZ n₀ Δ̃ Q`,
* `G = ∑_j γ_j T_j^{-1}(Π Q P)` is `signG n₀ p Δ̃ Q`,
and the parts (a)–(d) are proved for this construction separately.  The conclusions
(a)–(d) are bundled in `IsSignMultiplier`, which is the form used in `prop:clean`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-- `P = T₁Δ · T₂Δ · T₃Δ · T₄Δ ∈ ℛ'` (write-up: proof of `lem:signmultiplier`). -/
noncomputable def signP {R : ℕ} (Δ : CyclicPoly R) : CyclicPoly R :=
  ∏ q ∈ Finset.Icc (1 : ℕ) 4, conjR (q : ZMod R) Δ

/-- `Z = ∑_{j=1}^4 γ_j T_j^{-1}(Π Q) ∏_{q ≠ j} T_j^{-1} T_q Δ̃ ∈ ℛ_n` (write-up: proof of
`lem:signmultiplier`), with `T_j^{-1} T_q = T_{j^{-1} q}`. -/
noncomputable def signZ (n₀ : ℕ) {n R : ℕ} (Δt : CyclicPoly n) (Q : CyclicPoly R) :
    CyclicPoly n :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 4, gammaCoeff j •
    (incl n n₀ (conjR ((j : ZMod R)⁻¹) (piElem R * Q)) *
      ∏ q ∈ (Finset.Icc (1 : ℕ) 4).erase j, conjN n₀ ((j : ZMod R)⁻¹ * (q : ZMod R)) Δt)

/-- `G = ∑_{j=1}^4 γ_j T_j^{-1}(Π Q P)` with `P = signP Δ̃°` (write-up: proof of
`lem:signmultiplier`). -/
noncomputable def signG (n₀ p : ℕ) {n R : ℕ} (Δt : CyclicPoly n) (Q : CyclicPoly R) :
    CyclicPoly R :=
  gammaSum (piElem R * Q * signP (collected n₀ R p Δt))

/-- **The conclusions of `lem:signmultiplier`** for `Δ̃` of width at most `k`
(write-up: `lem:signmultiplier`(a)–(d)). -/
structure IsSignMultiplier (p n₀ R k : ℕ) {n : ℕ} (Δt Z : CyclicPoly n) (G : CyclicPoly R) :
    Prop where
  /-- (a) `(Z Δ̃)° = G`. -/
  collected_eq : collected n₀ R p (Z * Δt) = G
  /-- (a) `(Z Δ̃)(p) = G(p)`. -/
  evalAtP_eq : evalAtP p n (Z * Δt) = evalAtP p n (incl n n₀ G)
  /-- (b) at least `19R/25` of the `R` coefficients of `G` are negative. -/
  negCount_ge : 19 * R ≤ 25 * negCount G
  /-- (c) `‖Z‖₁ ≤ 8 R⁴ ‖Δ̃‖₁³`. -/
  l1Norm_Z_le : l1Norm Z ≤ 8 * R ^ 4 * l1Norm Δt ^ 3
  /-- (c) `‖G‖₁ ≤ 8 R⁴ p^{4k} ‖Δ̃‖₁⁴`. -/
  l1Norm_G_le : l1Norm G ≤ 8 * R ^ 4 * p ^ (4 * k) * l1Norm Δt ^ 4
  /-- (d) every element of `supp₀ Z` is the sum of three elements of `supp₀ Δ̃`. -/
  supp0_Z : ∀ y ∈ supp0 n₀ Z, ∃ y₁ ∈ supp0 n₀ Δt, ∃ y₂ ∈ supp0 n₀ Δt, ∃ y₃ ∈ supp0 n₀ Δt,
    y = y₁ + y₂ + y₃
  /-- (d) `Z` has width at most `3k`. -/
  width_Z : HasWidthLE n₀ (3 * k) Z
  /-- (d) `|supp₀ Z| ≤ |supp₀ Δ̃|³`. -/
  card_supp0_Z : (supp0 n₀ Z).card ≤ (supp0 n₀ Δt).card ^ 3

/-! ### Auxiliary facts -/

/-- `1, 2, 3, 4` are units of `ℤ/Rℤ` when `R` is prime to `6`. -/
theorem isUnit_natCast_of_mem_Icc (hR6 : Nat.Coprime R 6) {j : ℕ} (hj : j ∈ Finset.Icc 1 4) :
    IsUnit (j : ZMod R) := by
  rw [ZMod.isUnit_iff_coprime]
  have h2 : Nat.Coprime 2 R := (Nat.Coprime.coprime_dvd_right (by norm_num) hR6).symm
  have h3 : Nat.Coprime 3 R := (Nat.Coprime.coprime_dvd_right (by norm_num) hR6).symm
  rw [Finset.mem_Icc] at hj
  obtain ⟨h1, h4⟩ := hj
  interval_cases j
  · exact Nat.coprime_one_left R
  · exact h2
  · exact h3
  · simpa using Nat.Coprime.pow_left 2 h2

/-- `j⁻¹` is a unit for `j ∈ {1, …, 4}`. -/
theorem isUnit_inv_natCast_of_mem_Icc (hR6 : Nat.Coprime R 6) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 4) : IsUnit ((j : ZMod R)⁻¹) :=
  IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ (isUnit_natCast_of_mem_Icc hR6 hj))

/-- `∏_{1 ≤ j ≤ 4} f(j) = f(1) f(2) f(3) f(4)`. -/
theorem prod_Icc_one_four {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 4, f j = f 1 * f 2 * f 3 * f 4 := by
  rw [Finset.prod_Icc_succ_top (by norm_num), Finset.prod_Icc_succ_top (by norm_num),
    Finset.prod_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.prod_singleton]

/-- `‖c E‖₁ ≤ |c| ‖E‖₁`. -/
theorem l1Norm_zsmul_le {m : ℕ} (c : ℤ) (E : CyclicPoly m) :
    l1Norm (c • E) ≤ c.natAbs * l1Norm E := by
  rw [l1Norm_eq_sum_of_subset (c • E) (s := supp E) ?_, l1Norm, Finsupp.sum, Finset.mul_sum]
  · refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul]
  · intro a ha
    rw [mem_supp_iff] at ha ⊢
    intro h0
    apply ha
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero]

/-- `(c E)° = c E°`. -/
theorem collected_zsmul (c : ℤ) (E : CyclicPoly n) :
    collected n₀ R p (c • E) = c • collected n₀ R p E :=
  map_zsmul (collectedHom n₀ R p n) c E

/-- The collected form of a product of four elements of width at most `k`, `4k < n₀`. -/
theorem collected_prod_four (hS : SubringSetup n n₀ R) {k : ℕ} (hk : 4 * k < n₀)
    (B : ℕ → CyclicPoly n) (hB : ∀ q, HasWidthLE n₀ k (B q)) :
    collected n₀ R p (∏ q ∈ Finset.Icc 1 4, B q) =
      ∏ q ∈ Finset.Icc 1 4, collected n₀ R p (B q) := by
  rw [prod_Icc_one_four, prod_Icc_one_four]
  have h2 := hasWidthLE_mul hS (hB 1) (hB 2) (by omega)
  have h3 := hasWidthLE_mul hS h2 (hB 3) (by omega)
  rw [collected_mul hS h3 (hB 4) (by omega), collected_mul hS h2 (hB 3) (by omega),
    collected_mul hS (hB 1) (hB 2) (by omega)]

/-- `supp₀ (c E) ⊆ supp₀ E`. -/
theorem supp0_zsmul_subset (c : ℤ) (E : CyclicPoly n) : supp0 n₀ (c • E) ⊆ supp0 n₀ E := by
  apply Finset.image_subset_image
  intro j hj
  rw [mem_supp_iff] at hj ⊢
  intro h0
  apply hj
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero]

/-- The residues of the exponents of a sum. -/
theorem mem_supp0_sum {ι : Type*} (s : Finset ι) (E : ι → CyclicPoly n) {y : ZMod n₀}
    (hy : y ∈ supp0 n₀ (∑ i ∈ s, E i)) : ∃ i ∈ s, y ∈ supp0 n₀ (E i) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_supp_iff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hj
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact ⟨i, hi, Finset.mem_image_of_mem _ (mem_supp_iff.mpr hne)⟩

/-- `supp₀ (G E) ⊆ supp₀ E` for `G ∈ ℛ'`. -/
theorem supp0_incl_mul_subset (hS : SubringSetup n n₀ R) (G : CyclicPoly R) (E : CyclicPoly n) :
    supp0 n₀ (incl n n₀ G * E) ⊆ supp0 n₀ E := by
  have := hS.neZero
  intro y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := exists_add_of_mem_supp0_mul hS.dvd hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy₁
  rw [supp_incl hS, Finset.mem_image] at ha
  obtain ⟨q, _, rfl⟩ := ha
  rw [residue_natCast hS.dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  exact hy₂

/-- **`Π P ≠ 0`** (write-up: step in proof of `lem:signmultiplier`): if `Π Δ ≠ 0` and `R`
is prime to `6`, then `Π T₁Δ T₂Δ T₃Δ T₄Δ ≠ 0` (via `lem:primitivezero` and
`eq:conjvalue`). -/
theorem piElem_mul_signP_ne_zero (hR : 0 < R) (hR6 : Nat.Coprime R 6) {Δ : CyclicPoly R}
    (hΔ : piElem R * Δ ≠ 0) : piElem R * signP Δ ≠ 0 := by
  have : NeZero R := ⟨hR.ne'⟩
  intro h
  rw [piElem_mul_eq_zero_iff_forall hR] at h
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ R := ⟨_, Complex.isPrimitiveRoot_exp R hR.ne'⟩
  have hP := h ζ hζ
  have hprod := map_prod (evalCRingHom hR hζ.pow_eq_one) (fun q : ℕ ↦ conjR (q : ZMod R) Δ)
    (Finset.Icc 1 4)
  change evalC (signP Δ) ζ = ∏ q ∈ Finset.Icc (1 : ℕ) 4, evalC (conjR ((q : ℕ) : ZMod R) Δ) ζ
    at hprod
  rw [hprod, Finset.prod_eq_zero_iff] at hP
  obtain ⟨q, hq, hq0⟩ := hP
  rw [evalC_conjR hR hζ.pow_eq_one] at hq0
  have hcop : Nat.Coprime (q : ZMod R).val R := by
    have hu : IsUnit (((q : ZMod R).val : ℕ) : ZMod R) := by
      rw [ZMod.natCast_zmod_val]
      exact isUnit_natCast_of_mem_Icc hR6 hq
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  exact hΔ ((piElem_mul_eq_zero_iff_exists hR Δ).mpr ⟨_, hζ.pow_of_coprime _ hcop, hq0⟩)

/-- **The product `Z Δ̃`** (write-up: step in proof of `lem:signmultiplier`):
`Z Δ̃ = ∑_j γ_j T_j^{-1}(Π Q) ∏_{q=1}^4 T_j^{-1} T_q Δ̃`, because `T_j^{-1} T_j = id`. -/
theorem signZ_mul_self (hS : SubringSetup n n₀ R) (hR6 : Nat.Coprime R 6) (Δt : CyclicPoly n)
    (Q : CyclicPoly R) :
    signZ n₀ Δt Q * Δt =
      ∑ j ∈ Finset.Icc (1 : ℕ) 4, gammaCoeff j •
        (incl n n₀ (conjR ((j : ZMod R)⁻¹) (piElem R * Q)) *
          ∏ q ∈ Finset.Icc (1 : ℕ) 4, conjN n₀ ((j : ZMod R)⁻¹ * (q : ZMod R)) Δt) := by
  rw [signZ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hu := isUnit_natCast_of_mem_Icc hR6 hj
  rw [smul_mul_assoc, ← Finset.mul_prod_erase (Finset.Icc 1 4)
    (fun q : ℕ ↦ conjN n₀ ((j : ZMod R)⁻¹ * (q : ZMod R)) Δt) hj]
  rw [ZMod.inv_mul_of_unit _ hu, conjN_one hS]
  congr 1
  ring

/-- **Part (a): the collected form of `Z Δ̃`** (write-up: `lem:signmultiplier`(a)): if `Δ̃`
has width at most `k` with `4k < n₀`, then `(Z Δ̃)° = G`. -/
theorem collected_signZ_mul (hS : SubringSetup n n₀ R) (hR6 : Nat.Coprime R 6) {k : ℕ}
    (hk : 4 * k < n₀) {Δt : CyclicPoly n} (hw : HasWidthLE n₀ k Δt) (Q : CyclicPoly R) :
    collected n₀ R p (signZ n₀ Δt Q * Δt) = signG n₀ p Δt Q := by
  rw [signZ_mul_self hS hR6, collected_sum, signG, gammaSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [collected_zsmul, collected_incl_mul hS,
    collected_prod_four hS hk (fun q : ℕ ↦ conjN n₀ ((j : ZMod R)⁻¹ * (q : ZMod R)) Δt)
      (fun q ↦ hasWidthLE_conjN hS _ hw), signP, map_mul (conjR ((j : ZMod R)⁻¹)) (piElem R * Q),
    map_prod]
  congr 2
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [collected_conjN hS, conjR_conjR]

/-- **Part (c): the norm of `Z`** (write-up: `lem:signmultiplier`(c)):
`‖Z‖₁ ≤ 8 ‖Π‖₁ ‖Q‖₁ ‖Δ̃‖₁³ ≤ 8 R⁴ ‖Δ̃‖₁³` if `‖Q‖₁ ≤ R³`. -/
theorem l1Norm_signZ_le (hS : SubringSetup n n₀ R) (hR6 : Nat.Coprime R 6)
    (Δt : CyclicPoly n) {Q : CyclicPoly R} (hQ : l1Norm Q ≤ R ^ 3) :
    l1Norm (signZ n₀ Δt Q) ≤ 8 * R ^ 4 * l1Norm Δt ^ 3 := by
  have hR0 := hS.R_pos
  rw [signZ]
  refine (l1Norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) 4, l1Norm (gammaCoeff j •
      (incl n n₀ (conjR ((j : ZMod R)⁻¹) (piElem R * Q)) *
        ∏ q ∈ (Finset.Icc (1 : ℕ) 4).erase j, conjN n₀ ((j : ZMod R)⁻¹ * (q : ZMod R)) Δt)) ≤
      (gammaCoeff j).natAbs * (R ^ 4 * l1Norm Δt ^ 3) := by
    intro j hj
    have hu' := isUnit_inv_natCast_of_mem_Icc hR6 hj
    refine (l1Norm_zsmul_le _ _).trans (Nat.mul_le_mul_left _ ?_)
    refine (l1Norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
    · rw [l1Norm_incl hS, l1Norm_conjR hu']
      calc l1Norm (piElem R * Q) ≤ l1Norm (piElem R) * l1Norm Q := l1Norm_mul_le _ _
        _ ≤ R * R ^ 3 := Nat.mul_le_mul (l1Norm_piElem_le_self hR0) hQ
        _ = R ^ 4 := by ring
    · refine (l1Norm_prod_le _ _).trans (le_of_eq ?_)
      rw [Finset.prod_congr rfl fun q hq ↦ l1Norm_conjN hS
          (hu'.mul (isUnit_natCast_of_mem_Icc hR6 (Finset.mem_of_mem_erase hq))) Δt,
        Finset.prod_const, Finset.card_erase_of_mem hj, Nat.card_Icc]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_Icc_one_four]
  norm_num [gammaCoeff]
  ring

/-- **Part (c): the norm of `G`** (write-up: `lem:signmultiplier`(c)):
`‖G‖₁ ≤ 8 R⁴ p^{4k} ‖Δ̃‖₁⁴` if `Δ̃` has width at most `k` and `‖Q‖₁ ≤ R³`. -/
theorem l1Norm_signG_le (hS : SubringSetup n n₀ R) (hR6 : Nat.Coprime R 6) (hp : 0 < p) {k : ℕ}
    {Δt : CyclicPoly n} (hw : HasWidthLE n₀ k Δt) {Q : CyclicPoly R} (hQ : l1Norm Q ≤ R ^ 3) :
    l1Norm (signG n₀ p Δt Q) ≤ 8 * R ^ 4 * p ^ (4 * k) * l1Norm Δt ^ 4 := by
  have hR0 := hS.R_pos
  rw [signG, gammaSum]
  refine (l1Norm_sum_le _ _).trans ?_
  have hΔ : l1Norm (collected n₀ R p Δt) ≤ p ^ k * l1Norm Δt := l1Norm_collected_le hS hp hw
  have hP : l1Norm (signP (collected n₀ R p Δt)) ≤ (p ^ k * l1Norm Δt) ^ 4 := by
    refine (l1Norm_prod_le _ _).trans ?_
    calc ∏ q ∈ Finset.Icc (1 : ℕ) 4, l1Norm (conjR (q : ZMod R) (collected n₀ R p Δt))
        = ∏ _q ∈ Finset.Icc (1 : ℕ) 4, l1Norm (collected n₀ R p Δt) :=
          Finset.prod_congr rfl fun q hq ↦ l1Norm_conjR (isUnit_natCast_of_mem_Icc hR6 hq) _
      _ = l1Norm (collected n₀ R p Δt) ^ 4 := by rw [Finset.prod_const, Nat.card_Icc]
      _ ≤ (p ^ k * l1Norm Δt) ^ 4 := Nat.pow_le_pow_left hΔ 4
  have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) 4, l1Norm (gammaCoeff j •
      conjR ((j : ZMod R)⁻¹) (piElem R * Q * signP (collected n₀ R p Δt))) ≤
      (gammaCoeff j).natAbs * (R ^ 4 * (p ^ k * l1Norm Δt) ^ 4) := by
    intro j hj
    refine (l1Norm_zsmul_le _ _).trans (Nat.mul_le_mul_left _ ?_)
    rw [l1Norm_conjR (isUnit_inv_natCast_of_mem_Icc hR6 hj)]
    refine (l1Norm_mul_le _ _).trans ?_
    calc l1Norm (piElem R * Q) * l1Norm (signP (collected n₀ R p Δt))
        ≤ (R * R ^ 3) * (p ^ k * l1Norm Δt) ^ 4 :=
          Nat.mul_le_mul ((l1Norm_mul_le _ _).trans
            (Nat.mul_le_mul (l1Norm_piElem_le_self hR0) hQ)) hP
      _ = R ^ 4 * (p ^ k * l1Norm Δt) ^ 4 := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_Icc_one_four]
  norm_num [gammaCoeff]
  ring

/-- **Part (d): `supp₀ Z ⊆ 3 supp₀ Δ̃`** (write-up: `lem:signmultiplier`(d)). -/
theorem exists_three_of_mem_supp0_signZ (hS : SubringSetup n n₀ R) (Δt : CyclicPoly n)
    (Q : CyclicPoly R) {y : ZMod n₀} (hy : y ∈ supp0 n₀ (signZ n₀ Δt Q)) :
    ∃ y₁ ∈ supp0 n₀ Δt, ∃ y₂ ∈ supp0 n₀ Δt, ∃ y₃ ∈ supp0 n₀ Δt, y = y₁ + y₂ + y₃ := by
  classical
  have := hS.neZero
  obtain ⟨j, hj, hy'⟩ := mem_supp0_sum _ _ hy
  have hy2 := supp0_incl_mul_subset hS _ _ (supp0_zsmul_subset _ _ hy')
  have hcard : ((Finset.Icc (1 : ℕ) 4).erase j).card = 3 := by
    rw [Finset.card_erase_of_mem hj, Nat.card_Icc]
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp hcard
  rw [hs, Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton] at hy2
  obtain ⟨y₁, h₁, z, hz, rfl⟩ := exists_add_of_mem_supp0_mul hS.dvd hy2
  obtain ⟨y₂, h₂, y₃, h₃, rfl⟩ := exists_add_of_mem_supp0_mul hS.dvd hz
  exact ⟨y₁, supp0_conjN_subset hS _ _ h₁, y₂, supp0_conjN_subset hS _ _ h₂, y₃,
    supp0_conjN_subset hS _ _ h₃, by ring⟩

/-- **Part (d): the width of `Z`** (write-up: `lem:signmultiplier`(d)). -/
theorem hasWidthLE_signZ (hS : SubringSetup n n₀ R) {k : ℕ} (_hk : 3 * k < n₀)
    {Δt : CyclicPoly n} (hw : HasWidthLE n₀ k Δt) (Q : CyclicPoly R) :
    HasWidthLE n₀ (3 * k) (signZ n₀ Δt Q) := by
  intro j hj
  obtain ⟨y₁, h₁, y₂, h₂, y₃, h₃, hy⟩ :=
    exists_three_of_mem_supp0_signZ hS Δt Q (Finset.mem_image_of_mem _ hj)
  have hv : ∀ y ∈ supp0 n₀ Δt, y.val ≤ k := fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact hw a ha
  rw [hy]
  have e1 := ZMod.val_add_le (y₁ + y₂) y₃
  have e2 := ZMod.val_add_le y₁ y₂
  have v1 := hv _ h₁
  have v2 := hv _ h₂
  have v3 := hv _ h₃
  omega

/-- **Part (d): the size of `supp₀ Z`** (write-up: `lem:signmultiplier`(d)). -/
theorem card_supp0_signZ_le (hS : SubringSetup n n₀ R) (Δt : CyclicPoly n)
    (Q : CyclicPoly R) : (supp0 n₀ (signZ n₀ Δt Q)).card ≤ (supp0 n₀ Δt).card ^ 3 := by
  classical
  have hsub : supp0 n₀ (signZ n₀ Δt Q) ⊆
      ((supp0 n₀ Δt ×ˢ supp0 n₀ Δt) ×ˢ supp0 n₀ Δt).image fun x ↦ x.1.1 + x.1.2 + x.2 := by
    intro y hy
    obtain ⟨y₁, h₁, y₂, h₂, y₃, h₃, rfl⟩ := exists_three_of_mem_supp0_signZ hS Δt Q hy
    exact Finset.mem_image.mpr ⟨((y₁, y₂), y₃), by simp [h₁, h₂, h₃], rfl⟩
  calc (supp0 n₀ (signZ n₀ Δt Q)).card
      ≤ (((supp0 n₀ Δt ×ˢ supp0 n₀ Δt) ×ˢ supp0 n₀ Δt).image
          fun x ↦ x.1.1 + x.1.2 + x.2).card := Finset.card_le_card hsub
    _ ≤ ((supp0 n₀ Δt ×ˢ supp0 n₀ Δt) ×ˢ supp0 n₀ Δt).card := Finset.card_image_le
    _ = (supp0 n₀ Δt).card ^ 3 := by
        rw [Finset.card_product, Finset.card_product]
        ring

/-- **Sign multiplier** (write-up: `lem:signmultiplier`).  Suppose `R ≥ 2^50` (prime to
`6`, `n = n₀ R`), `4k < n₀`, and `Δ̃ ∈ ℛ_n` has width at most `k` with `Π Δ̃° ≠ 0`.  Then
there are `Z ∈ ℛ_n` and `G ∈ ℛ'` with the properties (a)–(d) of `IsSignMultiplier`. -/
theorem exists_isSignMultiplier (hS : SubringSetup n n₀ R) (hp : 2 ≤ p) (hR : 2 ^ 50 ≤ R)
    (hR6 : Nat.Coprime R 6) {k : ℕ} (hk : 4 * k < n₀) {Δt : CyclicPoly n}
    (hw : HasWidthLE n₀ k Δt) (hΔ : piElem R * collected n₀ R p Δt ≠ 0) :
    ∃ (Z : CyclicPoly n) (G : CyclicPoly R), IsSignMultiplier p n₀ R k Δt Z G := by
  have hR0 := hS.R_pos
  have hp0 : 0 < p := by omega
  have hPiP := piElem_mul_signP_ne_zero hR0 hR6 hΔ
  obtain ⟨Q, hQ, hneg⟩ := exists_signTest hR hR6 hPiP
  refine ⟨signZ n₀ Δt Q, signG n₀ p Δt Q, ?_⟩
  have hcoll := collected_signZ_mul (p := p) hS hR6 hk hw Q
  exact
    { collected_eq := hcoll
      evalAtP_eq := by rw [← hcoll, evalAtP_incl_collected hS hp]
      negCount_ge := hneg
      l1Norm_Z_le := l1Norm_signZ_le hS hR6 Δt hQ
      l1Norm_G_le := l1Norm_signG_le hS hR6 hp0 hw hQ
      supp0_Z := fun y hy ↦ exists_three_of_mem_supp0_signZ hS Δt Q hy
      width_Z := hasWidthLE_signZ hS (by omega) hw Q
      card_supp0_Z := card_supp0_signZ_le hS Δt Q }

end DembowskiOstrom.Localization
