module

public import DembowskiOstrom.Fourier.Basic
public import DembowskiOstrom.Fourier.Proof

@[expose] public section

/-!
# Random elements with few digits

Write-up: `sparse.tex`, Section "Random elements with few digits" (`lem:dirichlet`,
`lem:randominput`).

`dirichletMean m ξ = D_m(ξ) = m⁻¹ ∑_{j=0}^{m-1} e(jξ)`.  The random element of
`lem:randominput` is a `FinDist (CyclicPoly n)` supported in `ℛ_n^+`.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- `D_m(ξ) = m⁻¹ ∑_{j=0}^{m-1} e(jξ)` (write-up: `lem:dirichlet`). -/
noncomputable def dirichletMean (m : ℕ) (ξ : UnitAddCircle) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, circleExp (j • ξ)

/-- `e(jξ) = e(ξ)^j`. -/
theorem circleExp_nsmul (j : ℕ) (ξ : UnitAddCircle) : circleExp (j • ξ) = circleExp ξ ^ j := by
  rw [← natCast_zsmul, circleExp_zsmul, zpow_natCast]

/-- `1 - cos(2πu) ≥ 8u²` for `|u| ≤ 1/2`. -/
theorem eight_mul_sq_le_one_sub_cos {u : ℝ} (hu : |u| ≤ 1 / 2) :
    8 * u ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u) := by
  have h := two_mul_abs_le_abs_sin_pi_mul hu
  have hc : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
    rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hc]
  have : (2 * |u|) ^ 2 ≤ |Real.sin (Real.pi * u)| ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs] at this
  linarith

/-- `1 - |D_m(ξ)|² = m⁻² ∑_{j,j' < m} (1 - cos(2π(j - j')ξ))`. -/
theorem one_sub_norm_dirichletMean_sq {m : ℕ} (hm : 0 < m) (ξ : UnitAddCircle) :
    1 - ‖dirichletMean m ξ‖ ^ 2 = ((m : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range m,
      ∑ j' ∈ Finset.range m, (1 - cosT (((j : ℤ) - j') • ξ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h1 : ∀ j j' : ℕ, circleExp (j • ξ) * (starRingEnd ℂ) (circleExp (j' • ξ)) =
      circleExp (((j : ℤ) - j') • ξ) := by
    intro j j'
    rw [← circleExp_neg, ← circleExp_add]
    congr 1
    rw [sub_zsmul, natCast_zsmul, natCast_zsmul]
  have hS : ‖∑ j ∈ Finset.range m, circleExp (j • ξ)‖ ^ 2 =
      ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, cosT (((j : ℤ) - j') • ξ) := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum]
    simp_rw [h1]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.re_sum]; rfl
  unfold dirichletMean
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, hS]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- **A bound for the Dirichlet kernel** (write-up: `lem:dirichlet`).  For `m ≥ 2`:
`1 - |D_m(ξ)| ≥ (1/64) min(1, m² ‖ξ‖²)`. -/
theorem min_div_sixtyFour_le_one_sub_norm_dirichletMean {m : ℕ} (hm : 2 ≤ m)
    (ξ : UnitAddCircle) :
    min 1 ((m : ℝ) ^ 2 * ‖ξ‖ ^ 2) / 64 ≤ 1 - ‖dirichletMean m ξ‖ := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hD1 : ‖dirichletMean m ξ‖ ≤ 1 := by
    unfold dirichletMean
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (inv_mul_le_iff₀ hm0).mpr ((norm_sum_le _ _).trans ?_)
    simp [norm_circleExp]
  rcases le_or_gt (1 / (m : ℝ)) ‖ξ‖ with hx | hx
  · have hξ : ξ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx
      have : 0 < 1 / (m : ℝ) := by positivity
      linarith
    have hn0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hS := norm_sum_circleExp_pow_le hξ m
    have hhalf : ‖dirichletMean m ξ‖ ≤ 1 / 2 := by
      unfold dirichletMean
      simp_rw [circleExp_nsmul]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hmx : 1 ≤ (m : ℝ) * ‖ξ‖ := by
        rw [div_le_iff₀ hm0] at hx; linarith
      calc (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, circleExp ξ ^ j‖
          ≤ (m : ℝ)⁻¹ * (1 / (2 * ‖ξ‖)) := by gcongr
        _ = 1 / (2 * ((m : ℝ) * ‖ξ‖)) := by field_simp
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have := min_le_left 1 ((m : ℝ) ^ 2 * ‖ξ‖ ^ 2)
    linarith
  · obtain ⟨x, hxξ, hxn⟩ := exists_coe_eq_and_abs_eq_norm ξ
    set S := Finset.Icc ((m + 3) / 4) (m / 2) with hSdef
    have hcard : (m : ℝ) ≤ 8 * S.card := by
      rw [hSdef, Nat.card_Icc]
      have : m ≤ 8 * (m / 2 + 1 - (m + 3) / 4) := by omega
      exact_mod_cast this
    -- the terms with `j - j' = i ∈ S`
    have hterm : ∀ i ∈ S, (m : ℝ) ^ 2 * ‖ξ‖ ^ 2 / 2 ≤ 1 - cosT ((i : ℤ) • ξ) := by
      intro i hi
      rw [hSdef, Finset.mem_Icc] at hi
      rw [show (i : ℤ) • ξ = (((i : ℝ) * x : ℝ) : UnitAddCircle) by
        rw [← hxξ, ← AddCircle.coe_zsmul, zsmul_eq_mul]; push_cast; rfl, cosT_coe]
      have hu : |(i : ℝ) * x| ≤ 1 / 2 := by
        rw [abs_mul, Nat.abs_cast, hxn]
        have h2i : 2 * (i : ℝ) ≤ m := by exact_mod_cast (show 2 * i ≤ m by omega)
        have : (i : ℝ) * ‖ξ‖ ≤ (m : ℝ) / 2 * ‖ξ‖ := by gcongr; linarith
        have : (m : ℝ) / 2 * ‖ξ‖ < (m : ℝ) / 2 * (1 / m) := by gcongr
        have : (m : ℝ) / 2 * (1 / m) = 1 / 2 := by field_simp
        linarith
      have h8 := eight_mul_sq_le_one_sub_cos hu
      have h4i : (m : ℝ) ≤ 4 * i := by exact_mod_cast (show m ≤ 4 * i by omega)
      have hx2 : x ^ 2 = ‖ξ‖ ^ 2 := by rw [← hxn, sq_abs]
      have : (m : ℝ) ^ 2 * ‖ξ‖ ^ 2 / 2 ≤ 8 * ((i : ℝ) * x) ^ 2 := by
        rw [mul_pow, hx2]
        have : (m : ℝ) ^ 2 ≤ 16 * (i : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖ξ‖]
      linarith
    have hnn : ∀ j j' : ℕ, 0 ≤ 1 - cosT (((j : ℤ) - j') • ξ) := by
      intro j j'
      have := abs_cosT_le_one (((j : ℤ) - j') • ξ)
      rw [abs_le] at this
      linarith
    -- the double sum is at least the sum over the pairs `(j + i, j)`, `i ∈ S`
    have hsub : ∑ i ∈ S, ∑ j ∈ Finset.range (m - i), (1 - cosT ((i : ℤ) • ξ)) ≤
        ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, (1 - cosT (((j : ℤ) - j') • ξ)) := by
      rw [← Finset.sum_product', Finset.sum_sigma']
      have hinj : Set.InjOn (fun ij : (Σ _ : ℕ, ℕ) => (ij.2 + ij.1, ij.2))
          (S.sigma fun i => Finset.range (m - i) : Set (Σ _ : ℕ, ℕ)) := by
        rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, rfl⟩ := h
        have : i = i' := by omega
        subst this
        rfl
      calc ∑ ij ∈ S.sigma fun i => Finset.range (m - i), (1 - cosT ((ij.1 : ℤ) • ξ))
          = ∑ ij ∈ S.sigma fun i => Finset.range (m - i),
              (1 - cosT ((((ij.2 + ij.1 : ℕ) : ℤ) - (ij.2 : ℕ)) • ξ)) := by
            refine Finset.sum_congr rfl fun ij _ => ?_
            congr 3
            push_cast
            ring
        _ = ∑ jj ∈ (S.sigma fun i => Finset.range (m - i)).image
              (fun ij : (Σ _ : ℕ, ℕ) => (ij.2 + ij.1, ij.2)),
              (1 - cosT (((jj.1 : ℤ) - jj.2) • ξ)) := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ jj ∈ Finset.range m ×ˢ Finset.range m, (1 - cosT (((jj.1 : ℤ) - jj.2) • ξ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun jj _ _ => hnn jj.1 jj.2
            intro jj hjj
            obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hjj
            simp only [Finset.mem_sigma, Finset.mem_range] at hij
            simp only [Finset.mem_product, Finset.mem_range]
            omega
    have hlow : (m : ℝ) ^ 4 * ‖ξ‖ ^ 2 / 32 ≤
        ∑ i ∈ S, ∑ j ∈ Finset.range (m - i), (1 - cosT ((i : ℤ) • ξ)) := by
      calc (m : ℝ) ^ 4 * ‖ξ‖ ^ 2 / 32 ≤ (S.card : ℝ) * ((m : ℝ) / 2 * ((m : ℝ) ^ 2 * ‖ξ‖ ^ 2 / 2)) := by
            have h0 : 0 ≤ (m : ℝ) ^ 3 * ‖ξ‖ ^ 2 / 32 := by positivity
            nlinarith [hcard]
        _ = ∑ _i ∈ S, (m : ℝ) / 2 * ((m : ℝ) ^ 2 * ‖ξ‖ ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ∑ j ∈ Finset.range (m - i), (1 - cosT ((i : ℤ) • ξ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hmi : (m : ℝ) / 2 ≤ ((m - i : ℕ) : ℝ) := by
              have hi' := (Finset.mem_Icc.mp hi).2
              rw [Nat.cast_sub (by omega)]
              have : (i : ℝ) ≤ (m : ℝ) / 2 := by
                have : 2 * i ≤ m := by omega
                have : (2 : ℝ) * i ≤ m := by exact_mod_cast this
                linarith
              linarith
            exact mul_le_mul hmi (hterm i hi) (by positivity) (by positivity)
    have hsq := one_sub_norm_dirichletMean_sq (by omega : 0 < m) ξ
    have hge : (m : ℝ) ^ 2 * ‖ξ‖ ^ 2 / 32 ≤ 1 - ‖dirichletMean m ξ‖ ^ 2 := by
      rw [hsq]
      have := hlow.trans hsub
      rw [le_inv_mul_iff₀ (by positivity)]
      nlinarith
    have hD0 := norm_nonneg (dirichletMean m ξ)
    have h1 : 1 - ‖dirichletMean m ξ‖ ^ 2 ≤ 2 * (1 - ‖dirichletMean m ξ‖) := by nlinarith
    have := min_le_right 1 ((m : ℝ) ^ 2 * ‖ξ‖ ^ 2)
    linarith

/-! ### The random element of `lem:randominput` -/

/-- `‖digitPoly p c 0 K‖₁ = 0`. -/
theorem l1Norm_digitPoly_le_ite (hp : 1 ≤ p) (c : ZMod n) (v K : ℕ) :
    l1Norm (digitPoly p c v K) ≤ if v = 0 then 0 else K * (p - 1) := by
  split_ifs with hv
  · subst hv
    refine (l1Norm_sum_le _ _).trans (le_of_eq ?_)
    simp [l1Norm_monomial]
  · exact l1Norm_digitPoly_le hp c v K

/-- The pushforward of a finitely supported probability weight `P` on a finset `Ω` under `F`
(a random element of a finite set, `FinDist`). -/
noncomputable def FinDist.map {β α : Type*} [DecidableEq α] (Ω : Finset β) (P : β → ℝ)
    (hP : ∀ b ∈ Ω, 0 ≤ P b) (h1 : ∑ b ∈ Ω, P b = 1) (F : β → α) : FinDist α where
  supp := Ω.image F
  wt a := ∑ b ∈ Ω.filter (fun b => F b = a), P b
  wt_nonneg a _ := Finset.sum_nonneg fun b hb => hP b (Finset.mem_filter.mp hb).1
  sum_wt := by
    rw [Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem F hb)]
    exact h1

theorem FinDist.expect_map {β α M : Type*} [DecidableEq α] [AddCommMonoid M] [Module ℝ M]
    (Ω : Finset β) (P : β → ℝ) (hP : ∀ b ∈ Ω, 0 ≤ P b) (h1 : ∑ b ∈ Ω, P b = 1) (F : β → α)
    (f : α → M) :
    (FinDist.map Ω P hP h1 F).expect f = ∑ b ∈ Ω, P b • f (F b) := by
  unfold FinDist.expect FinDist.map
  simp only
  rw [← Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem F hb)
    (f := fun b => P b • f (F b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.mp hb).2]

/-- **Random elements with few digits** (write-up: `lem:randominput`).  Let
`d ∈ ℤ/Nℤ`, `τ ≥ p` and `0 < α ≤ 1`.  There is a random element `Ξ` of a finite subset of
`ℛ_n^+` with (a) `𝔼‖Ξ‖₁ ≤ α (1 + log_p τ) n (p-1)` and (b)
`|𝔼 e(f d Ξ(p)/N)| ≤ exp(-α E_τ(df)/64)` for every `f ∈ ℤ/Nℤ`.  (The write-up assumes
`p ≥ 11` prime; `p ≥ 2` suffices.) -/
theorem exists_randomInput [NeZero n] (hp : 2 ≤ p) (d : ZMod (p ^ n - 1)) {τ α : ℝ}
    (hτ : (p : ℝ) ≤ τ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ Ξ : FinDist (CyclicPoly n), (∀ X ∈ Ξ.supp, X.IsNonneg) ∧
      Ξ.expect (fun X => (l1Norm X : ℝ)) ≤
        α * (1 + Real.logb p τ) * ((n : ℝ) * ((p : ℝ) - 1)) ∧
      ∀ f : ZMod (p ^ n - 1),
        ‖Ξ.expect (fun X => circleExp (divN p n (f * (d * evalAtP p n X))))‖ ≤
          Real.exp (-(α * energy p n τ (d * f)) / 64) := by
  classical
  have hp0 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set m := ⌈τ⌉₊ with hm
  have hτm : τ ≤ m := Nat.le_ceil τ
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by positivity
  set k₀ := Nat.log p (m - 1) + 1 with hk₀
  have hk : m - 1 < p ^ k₀ := Nat.lt_pow_succ_log_self (by omega) _
  have hk₀τ : (k₀ : ℝ) ≤ 1 + Real.logb p τ := by
    have h1 : p ^ Nat.log p (m - 1) ≤ m - 1 := Nat.pow_log_le_self p (by omega)
    have h2 : ((m - 1 : ℕ) : ℝ) < τ := by
      rw [Nat.cast_sub (by omega)]
      have := Nat.ceil_lt_add_one (show 0 ≤ τ by linarith)
      push_cast
      linarith
    have h3 : (Nat.log p (m - 1) : ℝ) ≤ Real.logb p τ := by
      rw [Real.le_logb_iff_rpow_le (by linarith) (by linarith), Real.rpow_natCast]
      have : ((p ^ Nat.log p (m - 1) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith [h2]
    rw [hk₀]; push_cast; linarith
  -- the distribution of one coordinate
  set π : ℕ → ℝ := fun j => if j = 0 then 1 - α + α / m else α / m with hπ
  have hπ0 : ∀ j, 0 ≤ π j := by
    intro j
    simp only [hπ]
    split_ifs
    · have : 0 ≤ α / m := by positivity
      linarith
    · positivity
  have hπsum : ∑ j ∈ Finset.range m, π j = 1 := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [hπ, Nat.add_one_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]
    field_simp
    ring
  set Ω := Fintype.piFinset fun _ : ZMod n => Finset.range m with hΩ
  set P : (ZMod n → ℕ) → ℝ := fun ζ => ∏ g, π (ζ g) with hP
  have hP0 : ∀ ζ ∈ Ω, 0 ≤ P ζ := fun ζ _ => Finset.prod_nonneg fun g _ => hπ0 _
  have hP1 : ∑ ζ ∈ Ω, P ζ = 1 := by
    rw [hΩ, hP, ← Finset.prod_univ_sum]
    simp [hπsum]
  set F : (ZMod n → ℕ) → CyclicPoly n := fun ζ => ∑ g, digitPoly p g (ζ g) k₀ with hF
  refine ⟨FinDist.map Ω P hP0 hP1 F, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨ζ, -, rfl⟩ := Finset.mem_image.mp hX
    exact isNonneg_finset_sum _ _ fun g _ => digitPoly_isNonneg _ _ _
  · rw [FinDist.expect_map]
    -- `‖F ζ‖₁ ≤ k₀(p-1) #{g : ζ_g ≠ 0}`
    have hF : ∀ ζ, (l1Norm (F ζ) : ℝ) ≤ ∑ g, (if ζ g = 0 then 0 else (k₀ : ℝ) * ((p : ℝ) - 1)) := by
      intro ζ
      have := (l1Norm_sum_le Finset.univ fun g => digitPoly p g (ζ g) k₀).trans
        (Finset.sum_le_sum fun g _ => l1Norm_digitPoly_le_ite (n := n) (by omega) g (ζ g) k₀)
      have hc : ((∑ g, (if ζ g = 0 then 0 else k₀ * (p - 1)) : ℕ) : ℝ) =
          ∑ g, (if ζ g = 0 then 0 else (k₀ : ℝ) * ((p : ℝ) - 1)) := by
        push_cast
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> simp [Nat.cast_sub (by omega : 1 ≤ p)]
      rw [← hc]
      exact_mod_cast this
    -- `ℙ(ζ_g ≠ 0) ≤ α`
    have hprob : ∀ g, ∑ ζ ∈ Ω, P ζ * (if ζ g = 0 then 0 else 1) ≤ α := by
      intro g
      have hprod : ∀ ζ, P ζ * (if ζ g = 0 then 0 else 1) =
          ∏ g', π (ζ g') * (if g' = g then (if ζ g' = 0 then 0 else 1) else 1) := by
        intro ζ
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ g]
        simp [hP]
      simp_rw [hprod]
      rw [hΩ, ← Finset.prod_univ_sum (fun _ => Finset.range m)
        (fun g' j => π j * (if g' = g then (if j = 0 then 0 else 1) else 1))]
      rw [Finset.prod_eq_single g]
      · simp only [↓reduceIte]
        rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [hπ, Nat.add_one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have key : ((m : ℝ) - 1) * (α / m) = α - α / m := by field_simp
        have : 0 ≤ α / m := by positivity
        linarith
      · intro g' _ hg'
        simp only [hg', ↓reduceIte, mul_one]
        exact hπsum
      · simp
    calc ∑ ζ ∈ Ω, P ζ • (l1Norm (F ζ) : ℝ)
        ≤ ∑ ζ ∈ Ω, P ζ * ∑ g, (if ζ g = 0 then 0 else (k₀ : ℝ) * ((p : ℝ) - 1)) :=
          Finset.sum_le_sum fun ζ hζ => by
            rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hF ζ) (hP0 ζ hζ)
      _ = (k₀ : ℝ) * ((p : ℝ) - 1) * ∑ g, ∑ ζ ∈ Ω, P ζ * (if ζ g = 0 then 0 else 1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun ζ _ => by
            split_ifs <;> ring
      _ ≤ (k₀ : ℝ) * ((p : ℝ) - 1) * ∑ _g : ZMod n, α := by
          gcongr with g
          · have : (1 : ℝ) ≤ p - 1 := by linarith
            have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
            positivity
          · exact hprob g
      _ = α * k₀ * ((n : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
      _ ≤ α * (1 + Real.logb p τ) * ((n : ℝ) * ((p : ℝ) - 1)) := by
          have : (0 : ℝ) ≤ (n : ℝ) * ((p : ℝ) - 1) := by
            have : (1 : ℝ) ≤ p - 1 := by linarith
            positivity
          gcongr
  · intro f
    rw [FinDist.expect_map]
    set x : ZMod n → UnitAddCircle := toConfig p n (d * f) with hx
    have hval : ∀ ζ ∈ Ω, circleExp (divN p n (f * (d * evalAtP p n (F ζ)))) =
        ∏ g, circleExp (x g) ^ (ζ g) := by
      intro ζ hζ
      have hev : evalAtP p n (F ζ) =
          ∑ g, (p : ZMod (p ^ n - 1)) ^ g.val * ((ζ g : ℕ) : ZMod (p ^ n - 1)) := by
        rw [hF, evalAtP_sum]
        refine Finset.sum_congr rfl fun g _ => evalAtP_digitPoly (by omega) g ?_
        have := Fintype.mem_piFinset.mp hζ g
        rw [Finset.mem_range] at this
        omega
      have hdiv : divN p n (f * (d * evalAtP p n (F ζ))) = ∑ g, (ζ g) • x g := by
        rw [hev, Finset.mul_sum, Finset.mul_sum, show divN p n = divNHom hp from rfl, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        change divN p n _ = _
        rw [show f * (d * ((p : ZMod (p ^ n - 1)) ^ g.val * ((ζ g : ℕ) : ZMod (p ^ n - 1)))) =
          (((ζ g : ℕ) : ℤ) : ZMod (p ^ n - 1)) * ((p : ZMod (p ^ n - 1)) ^ g.val * (d * f)) by
          push_cast; ring]
        rw [divN_intCast_mul hp, ← toConfig_eq_divN hp, natCast_zsmul]
      rw [hdiv, circleExp_sum]
      exact Finset.prod_congr rfl fun g _ => circleExp_nsmul _ _
    rw [Finset.sum_congr rfl fun ζ hζ => by rw [hval ζ hζ]]
    have hprod : ∑ ζ ∈ Ω, P ζ • ∏ g, circleExp (x g) ^ (ζ g) =
        ∏ g, ∑ j ∈ Finset.range m, ((π j : ℝ) : ℂ) * circleExp (x g) ^ j := by
      rw [hΩ, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      rw [hP, Complex.real_smul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rw [hprod, norm_prod]
    -- each factor
    have hfactor : ∀ g, ‖∑ j ∈ Finset.range m, ((π j : ℝ) : ℂ) * circleExp (x g) ^ j‖ ≤
        Real.exp (-(α * min 1 (τ ^ 2 * ‖x g‖ ^ 2)) / 64) := by
      intro g
      have hD : ∑ j ∈ Finset.range m, ((π j : ℝ) : ℂ) * circleExp (x g) ^ j =
          ((1 - α : ℝ) : ℂ) + (α : ℂ) * dirichletMean m (x g) := by
        unfold dirichletMean
        simp_rw [circleExp_nsmul]
        rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ' _ (m - 1)]
        simp only [hπ, Nat.add_one_ne_zero, ↓reduceIte, pow_zero, mul_one]
        rw [← Finset.mul_sum, show m - 1 + 1 = m by omega]
        push_cast
        field_simp
        ring
      rw [hD]
      have hDm := min_div_sixtyFour_le_one_sub_norm_dirichletMean hm2 (x g)
      have hmτ : min 1 (τ ^ 2 * ‖x g‖ ^ 2) ≤ min 1 ((m : ℝ) ^ 2 * ‖x g‖ ^ 2) := by
        have : τ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hτm 2
        exact min_le_min_left _ (mul_le_mul_of_nonneg_right this (sq_nonneg _))
      calc ‖((1 - α : ℝ) : ℂ) + (α : ℂ) * dirichletMean m (x g)‖
          ≤ (1 - α) + α * ‖dirichletMean m (x g)‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hα0.le]
        _ ≤ 1 - α * min 1 (τ ^ 2 * ‖x g‖ ^ 2) / 64 := by nlinarith
        _ ≤ Real.exp (-(α * min 1 (τ ^ 2 * ‖x g‖ ^ 2)) / 64) := by
            have := Real.add_one_le_exp (-(α * min 1 (τ ^ 2 * ‖x g‖ ^ 2)) / 64)
            linarith
    calc ∏ g, ‖∑ j ∈ Finset.range m, ((π j : ℝ) : ℂ) * circleExp (x g) ^ j‖
        ≤ ∏ g, Real.exp (-(α * min 1 (τ ^ 2 * ‖x g‖ ^ 2)) / 64) :=
          Finset.prod_le_prod₀ (fun g _ => norm_nonneg _) fun g _ => hfactor g
      _ = Real.exp (-(α * energy p n τ (d * f)) / 64) := by
          rw [← Real.exp_sum]
          congr 1
          unfold energy
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

end DembowskiOstrom
