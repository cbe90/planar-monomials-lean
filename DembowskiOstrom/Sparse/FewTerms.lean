module

public import DembowskiOstrom.Fourier.Basic
public import DembowskiOstrom.Fourier.ThreeLemmas

@[expose] public section

/-!
# Elements with small `E_{p^K}` have sparse representations

Write-up: `sparse.tex`, Section "Proof of Theorem `thm:sparse`", `lem:fewterms` and its
proof, split into: the centred digit expansion (`eq:centreddigits`), the counting bound for
separated sets of places, and the grouping into blocks (the lemma itself).
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-! ### Centred representatives -/

/-- The representative of `ξ ∈ ℝ/ℤ` in `[-1/2, 1/2)` (the same function as `centredRep` in
`Lifting/ThetaRandom.lean`, which is not imported here). -/
noncomputable def balancedRep (ξ : UnitAddCircle) : ℝ :=
  if frac ξ < 1 / 2 then frac ξ else frac ξ - 1

/-- `balancedRep ξ` represents `ξ`. -/
theorem coe_balancedRep (ξ : UnitAddCircle) : ((balancedRep ξ : ℝ) : UnitAddCircle) = ξ := by
  unfold balancedRep
  split_ifs
  · exact coe_frac ξ
  · rw [AddCircle.coe_sub, coe_frac]
    simp

/-- `balancedRep ξ ∈ [-1/2, 1/2)`. -/
theorem balancedRep_mem (ξ : UnitAddCircle) : -(1 / 2) ≤ balancedRep ξ ∧ balancedRep ξ < 1 / 2 := by
  have h0 := frac_nonneg ξ
  have h1 := frac_lt_one ξ
  unfold balancedRep
  split_ifs <;> constructor <;> linarith

/-- Two representatives in `[-1/2, 1/2)` of the same point coincide. -/
theorem eq_of_coe_eq_of_balanced {a b : ℝ} (ha : -(1 / 2) ≤ a ∧ a < 1 / 2)
    (hb : -(1 / 2) ≤ b ∧ b < 1 / 2) (h : (a : UnitAddCircle) = (b : UnitAddCircle)) : a = b := by
  have h' : ((a - b : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h'
  rw [zsmul_eq_mul, mul_one] at hk
  have hk1 : (k : ℝ) < 1 := by linarith
  have hk2 : -1 < (k : ℝ) := by linarith
  have : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    omega
  subst this
  simp at hk
  linarith

/-- A real number in `[-1/2, 1/2)` is the balanced representative of its class. -/
theorem balancedRep_eq_of_mem {a : ℝ} (ha : -(1 / 2) ≤ a ∧ a < 1 / 2) :
    balancedRep (a : UnitAddCircle) = a :=
  eq_of_coe_eq_of_balanced (balancedRep_mem _) ha (coe_balancedRep _)

/-- `|balancedRep ξ| = ‖ξ‖`. -/
theorem abs_balancedRep (ξ : UnitAddCircle) : |balancedRep ξ| = ‖ξ‖ := by
  conv_rhs => rw [← coe_balancedRep ξ]
  have hm := balancedRep_mem ξ
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr]
  rw [abs_one, abs_le]
  constructor <;> linarith [hm.1, hm.2]

/-- **Centred digits** (write-up: proof of `lem:fewterms`, `eq:centreddigits`).  With
`ϑ_g ∈ [-1/2, 1/2)` representing `x(y)_g` and `c_g = p ϑ_g - ϑ_{g+1} ∈ ℤ`:
`|c_g| ≤ (p+1)/2`, `y = ∑_g c_g p^{-1-g}` in `ℤ/Nℤ`, and `‖x(y)_g‖ ≥ 1/(2p)` whenever
`c_g ≠ 0`. -/
theorem exists_centredDigits [NeZero n] (hp : 3 ≤ p) (y : ZMod (p ^ n - 1)) :
    ∃ c : ZMod n → ℤ, (∀ g, 2 * |c g| ≤ (p : ℤ) + 1) ∧
      y = ∑ g, (c g : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (-1 - g).val ∧
      ∀ g, c g ≠ 0 → 1 / (2 * (p : ℝ)) ≤ ‖toConfig p n y g‖ := by
  have hp2 : 2 ≤ p := by omega
  have hn := NeZero.pos n
  set x := toConfig p n y with hx
  set ϑ : ZMod n → ℝ := fun g => balancedRep (x g) with hϑ
  have hstep : ∀ g, ((p : ℝ) * ϑ g : UnitAddCircle) = x (g + 1) := by
    intro g
    have h1 : x (g + 1) = p • x g := (toConfig_mem_configurations hp2 y g).symm
    rw [h1]
    conv_rhs => rw [← coe_balancedRep (x g)]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hint : ∀ g, ∃ k : ℤ, (p : ℝ) * ϑ g - ϑ (g + 1) = k := by
    intro g
    have : (((p : ℝ) * ϑ g - ϑ (g + 1) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hstep, coe_balancedRep, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp this
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  choose c hc using hint
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨c, ?_, ?_, ?_⟩
  · -- `|c_g| ≤ (p + 1)/2`
    intro g
    have h1 := balancedRep_mem (x g)
    have h2 := balancedRep_mem (x (g + 1))
    have : (2 * |c g| : ℝ) ≤ (p : ℝ) + 1 := by
      rw [Int.cast_abs, ← hc g]
      simp only [hϑ]
      have hb : |(p : ℝ) * balancedRep (x g) - balancedRep (x (g + 1))| ≤ ((p : ℝ) + 1) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      linarith
    exact_mod_cast this
  · -- the telescoping sum
    set θ : ℕ → ℝ := fun i => ϑ (i : ZMod n) with hθ
    set M : ℤ := ∑ i ∈ Finset.range n, c (i : ZMod n) * (p : ℤ) ^ (n - 1 - i) with hM
    have hMR : (M : ℝ) = ((p : ℝ) ^ n - 1) * θ 0 := by
      have hterm : ∀ i ∈ Finset.range n, ((c (i : ZMod n) * (p : ℤ) ^ (n - 1 - i) : ℤ) : ℝ) =
          θ i * (p : ℝ) ^ (n - i) - θ (i + 1) * (p : ℝ) ^ (n - (i + 1)) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        push_cast
        rw [← hc]
        have e1 : n - i = (n - 1 - i) + 1 := by omega
        have e2 : n - (i + 1) = n - 1 - i := by omega
        rw [e1, e2, pow_succ]
        simp only [hθ]
        push_cast
        ring
      rw [hM, Int.cast_sum, Finset.sum_congr rfl hterm,
        Finset.sum_range_sub' (fun i => θ i * (p : ℝ) ^ (n - i))]
      simp only [hθ, Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, ZMod.natCast_self,
        Nat.cast_zero]
      ring
    -- `M ≡ y (mod N)`
    have hN : 0 < p ^ n - 1 := pow_sub_one_pos_of_neZero hp2
    have hx0 : x 0 = (((y.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) := by
      simp [hx, toConfig]
    have hθ0 : ((θ 0 : ℝ) : UnitAddCircle) = (((y.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) :
        UnitAddCircle) := by
      simp only [hθ, Nat.cast_zero]
      rw [coe_balancedRep, hx0]
    have hdiff : (((θ 0 - (y.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hθ0, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hdiff
    rw [zsmul_eq_mul, mul_one] at hk
    have hNR : ((p ^ n - 1 : ℕ) : ℝ) = (p : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
    have hNR0 : ((p ^ n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hMeq : M = (y.val : ℤ) + ((p ^ n - 1 : ℕ) : ℤ) * k := by
      have : (M : ℝ) = (y.val : ℝ) + ((p ^ n - 1 : ℕ) : ℝ) * k := by
        rw [hMR, ← hNR, hk]
        field_simp
        ring
      exact_mod_cast this
    have hMy : (M : ZMod (p ^ n - 1)) = y := by
      have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
      rw [hMeq]
      push_cast
      simp only [ZMod.natCast_self, zero_mul, add_zero]
      exact ZMod.natCast_zmod_val y
    rw [← hMy, hM]
    push_cast
    rw [← sum_zmod_val_eq_sum_range (fun i => ((c (i : ZMod n) : ℤ) : ZMod (p ^ n - 1)) *
      (p : ZMod (p ^ n - 1)) ^ (n - 1 - i))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ZMod.natCast_zmod_val]
    congr 1
    refine pow_eq_pow_val_zmod (by omega) ?_
    have hg := ZMod.val_lt g
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_val,
      ZMod.cast_id', id]
    push_cast
    ring
  · -- marked places
    intro g hg
    by_contra hlt
    push Not at hlt
    apply hg
    have hpos : (0 : ℝ) < p := by linarith
    have hϑg : |ϑ g| < 1 / (2 * p) := by
      simp only [hϑ]
      rw [abs_balancedRep]
      exact hlt
    have hmem : -(1 / 2) ≤ (p : ℝ) * ϑ g ∧ (p : ℝ) * ϑ g < 1 / 2 := by
      rw [abs_lt] at hϑg
      have e : (p : ℝ) * (1 / (2 * p)) = 1 / 2 := by field_simp
      constructor <;> nlinarith
    have heq : ϑ (g + 1) = (p : ℝ) * ϑ g := by
      simp only [hϑ]
      rw [← hstep g]
      exact balancedRep_eq_of_mem hmem
    have := hc g
    rw [heq, sub_self] at this
    exact_mod_cast this.symm

/-- `‖x(y)_g‖ ≤ p^i ‖x(y)_{g - i}‖`. -/
theorem norm_toConfig_le_pow_mul [NeZero n] (hp : 2 ≤ p) (y : ZMod (p ^ n - 1)) (g : ZMod n)
    (i : ℕ) : ‖toConfig p n y g‖ ≤ (p : ℝ) ^ i * ‖toConfig p n y (g - i)‖ := by
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    have h1 := ih g
    have h2 : toConfig p n y (g - i) = p • toConfig p n y (g - (i + 1 : ℕ)) := by
      rw [toConfig_mem_configurations hp y (g - (i + 1 : ℕ))]
      congr 1
      push_cast
      ring
    have h3 : ‖toConfig p n y (g - i)‖ ≤ (p : ℝ) * ‖toConfig p n y (g - (i + 1 : ℕ))‖ := by
      rw [h2]
      exact norm_nsmul_le.trans (le_of_eq (by simp))
    calc ‖toConfig p n y g‖ ≤ (p : ℝ) ^ i * ‖toConfig p n y (g - i)‖ := h1
      _ ≤ (p : ℝ) ^ i * ((p : ℝ) * ‖toConfig p n y (g - (i + 1 : ℕ))‖) := by gcongr
      _ = (p : ℝ) ^ (i + 1) * ‖toConfig p n y (g - (i + 1 : ℕ))‖ := by ring

/-- **Separated places contribute `K/4` each** (write-up: proof of `lem:fewterms`, second
and third paragraphs).  Let `1 ≤ K ≤ n` and let `𝔊₀ ⊆ ℤ/nℤ` be a set of places with
`‖x(y)_g‖ ≥ 1/(2p)` such that no two different elements differ by the class of an integer
`i` with `|i| ≤ K - 1`.  Then `K |𝔊₀| / 4 ≤ E_{p^K}(y)`. -/
theorem card_mul_div_four_le_energy [NeZero n] (hp : 2 ≤ p) {K : ℕ} (_hK : 1 ≤ K)
    (hKn : K ≤ n) (y : ZMod (p ^ n - 1)) (G₀ : Finset (ZMod n))
    (hsep : ∀ g ∈ G₀, ∀ g' ∈ G₀, g ≠ g' → ∀ i : ℤ, |i| ≤ (K : ℤ) - 1 →
      g' - g ≠ (i : ZMod n))
    (hbig : ∀ g ∈ G₀, 1 / (2 * (p : ℝ)) ≤ ‖toConfig p n y g‖) :
    (K : ℝ) * G₀.card / 4 ≤ energy p n ((p : ℝ) ^ K) y := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hquarter : ∀ g ∈ G₀, ∀ i < K, (1 : ℝ) / 4 ≤
      min 1 (((p : ℝ) ^ K) ^ 2 * ‖toConfig p n y (g - (i : ZMod n))‖ ^ 2) := by
    intro g hg i hi
    refine le_min (by norm_num) ?_
    have h1 := norm_toConfig_le_pow_mul hp y g i
    have h2 := hbig g hg
    have hpi : (0 : ℝ) < (p : ℝ) ^ i := pow_pos hp0 i
    have h3 : 1 / 2 ≤ (p : ℝ) ^ K * ‖toConfig p n y (g - (i : ZMod n))‖ := by
      have hK' : (p : ℝ) ^ (i + 1) ≤ (p : ℝ) ^ K :=
        pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
      have : 1 / 2 ≤ (p : ℝ) ^ (i + 1) * ‖toConfig p n y (g - (i : ZMod n))‖ := by
        rw [pow_succ]
        have : 1 / (2 * (p : ℝ)) ≤ (p : ℝ) ^ i * ‖toConfig p n y (g - (i : ZMod n))‖ :=
          h2.trans h1
        rw [div_le_iff₀ (by positivity)] at this
        nlinarith
      nlinarith [norm_nonneg (toConfig p n y (g - (i : ZMod n)))]
    nlinarith
  have hinj : Set.InjOn (fun gi : ZMod n × ℕ => gi.1 - (gi.2 : ZMod n))
      ((G₀ ×ˢ Finset.range K : Finset (ZMod n × ℕ)) : Set (ZMod n × ℕ)) := by
    rintro ⟨g, i⟩ hgi ⟨g', i'⟩ hgi' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hgi hgi'
    simp only at h
    have hdiff : g' - g = (((i' : ℤ) - i : ℤ) : ZMod n) := by
      push_cast
      linear_combination -h
    by_cases hgg : g = g'
    · subst hgg
      have : (i : ZMod n) = (i' : ZMod n) := by linear_combination -h
      have hi : i = i' := by
        rw [ZMod.natCast_eq_natCast_iff'] at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      rw [hi]
    · exact absurd hdiff (hsep g hgi.1 g' hgi'.1 hgg _ (by rw [abs_le]; constructor <;> omega))
  calc (K : ℝ) * G₀.card / 4 = ∑ _gi ∈ G₀ ×ˢ Finset.range K, (1 : ℝ) / 4 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ gi ∈ G₀ ×ˢ Finset.range K,
          min 1 (((p : ℝ) ^ K) ^ 2 * ‖toConfig p n y (gi.1 - (gi.2 : ZMod n))‖ ^ 2) :=
        Finset.sum_le_sum fun gi hgi => by
          rw [Finset.mem_product, Finset.mem_range] at hgi
          exact hquarter gi.1 hgi.1 gi.2 hgi.2
    _ = ∑ h ∈ (G₀ ×ˢ Finset.range K).image (fun gi : ZMod n × ℕ => gi.1 - (gi.2 : ZMod n)),
          min 1 (((p : ℝ) ^ K) ^ 2 * ‖toConfig p n y h‖ ^ 2) := by
        rw [Finset.sum_image hinj]
    _ ≤ energy p n ((p : ℝ) ^ K) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun h _ _ => le_min zero_le_one (by positivity))

/-- `(p + 1) ∑_{e<m} p^e ≤ 2 (p^m - 1)` for `p ≥ 3`. -/
theorem add_one_mul_geom_sum_le (hp : 3 ≤ p) (m : ℕ) :
    (p + 1) * ∑ e ∈ Finset.range m, p ^ e ≤ 2 * (p ^ m - 1) := by
  have h := geom_sum_mul_sub_one (p := p) (by omega) m
  calc (p + 1) * ∑ e ∈ Finset.range m, p ^ e ≤ (2 * (p - 1)) * ∑ e ∈ Finset.range m, p ^ e :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((∑ e ∈ Finset.range m, p ^ e) * (p - 1)) := by ring
    _ = 2 * (p ^ m - 1) := by rw [h]

/-- **Few terms** (write-up: `lem:fewterms`).  Let `K ≥ 1` with `2K - 1 ≤ n`,
`C > 0`, and `E_{p^K}(y) ≤ C K²`.  Then `y = B(p)` for some `B ∈ ℛ_n` with at most `4CK`
terms, all of whose coefficients have absolute value at most `p^{2K-1}`.  (The write-up
assumes `p ≥ 11` prime; `p ≥ 3` suffices.) -/
theorem exists_sparse_rep_of_energy_le [NeZero n] (hp : 3 ≤ p) {K : ℕ} (hK : 1 ≤ K)
    (hKn : 2 * K - 1 ≤ n) {C : ℝ} (_hC : 0 < C) {y : ZMod (p ^ n - 1)}
    (hy : energy p n ((p : ℝ) ^ K) y ≤ C * (K : ℝ) ^ 2) :
    ∃ B : CyclicPoly n, evalAtP p n B = y ∧ (numTerms B : ℝ) ≤ 4 * C * K ∧
      ∀ a, |B.coeff a| ≤ (p : ℤ) ^ (2 * K - 1) := by
  classical
  have hp2 : 2 ≤ p := by omega
  have hn := NeZero.pos n
  obtain ⟨c, hcb, hcy, hcbig⟩ := exists_centredDigits hp y
  set G := Finset.univ.filter (fun g : ZMod n => c g ≠ 0) with hG
  set Sep := G.powerset.filter (fun H => ∀ g ∈ H, ∀ g' ∈ H, g ≠ g' → ∀ i : ℤ,
    |i| ≤ (K : ℤ) - 1 → g' - g ≠ (i : ZMod n)) with hSep
  obtain ⟨G₀, hG₀mem, hmax⟩ := Finset.exists_max_image Sep Finset.card
    ⟨∅, by simp [hSep]⟩
  have hG₀G : G₀ ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hG₀mem).1
  have hG₀sep := (Finset.mem_filter.mp hG₀mem).2
  have hcover : ∀ g ∈ G, ∃ g₀ ∈ G₀, ∃ i : ℤ, |i| ≤ (K : ℤ) - 1 ∧ g - g₀ = (i : ZMod n) := by
    intro g hg
    by_cases hg0 : g ∈ G₀
    · exact ⟨g, hg0, 0, by simp; omega, by simp⟩
    · by_contra hno
      push Not at hno
      have hsep' : insert g G₀ ∈ Sep := by
        rw [hSep, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset hg hG₀G, ?_⟩
        intro a ha b hb hab i hi
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · intro h
            exact hno b hb' (-i) (by rw [abs_neg]; exact hi) (by push_cast; linear_combination -h)
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · intro h
            exact hno a ha' i hi h
          · exact hG₀sep a ha' b hb' hab i hi
      have := hmax _ hsep'
      rw [Finset.card_insert_of_notMem hg0] at this
      omega
  choose! ρ hρmem iρ hiρ hρeq using hcover
  -- the number of blocks
  have hKn' : K ≤ n := by omega
  have hcard : (G₀.card : ℝ) ≤ 4 * C * K := by
    have h1 := card_mul_div_four_le_energy hp2 hK hKn' y G₀ hG₀sep
      (fun g hg => hcbig g (Finset.mem_filter.mp (hG₀G hg)).2)
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have : (K : ℝ) * G₀.card ≤ (4 * C * K) * K := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hK0
  -- exponents
  set e : ZMod n → ℕ := fun g => ((K : ℤ) - 1 - iρ g).toNat with he
  have he_int : ∀ g ∈ G, ((e g : ℕ) : ℤ) = (K : ℤ) - 1 - iρ g := by
    intro g hg
    have := (abs_le.mp (hiρ g hg)).2
    simp only [he]
    rw [Int.toNat_of_nonneg (by omega)]
  set b : ZMod n → ℤ := fun g₀ => ∑ g ∈ G.filter (fun g => ρ g = g₀), c g * (p : ℤ) ^ e g
    with hb
  set B : CyclicPoly n := ∑ g₀ ∈ G₀, monomial (-g₀ - (K : ZMod n)) (b g₀) with hB
  -- coefficients of `B`
  have hcoeff : ∀ a, B.coeff a = if -a - (K : ZMod n) ∈ G₀ then b (-a - K) else 0 := by
    intro a
    rw [hB, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_congr rfl fun g₀ _ => show (if -g₀ - (K : ZMod n) = a then b g₀ else 0) =
      (if -a - (K : ZMod n) = g₀ then b g₀ else 0) by
        congr 1
        apply propext
        constructor <;> intro h <;> linear_combination h]
    rw [Finset.sum_ite_eq]
  refine ⟨B, ?_, ?_, ?_⟩
  · -- the value
    have hval : evalAtP p n B = ∑ g ∈ G, (c g : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ (-1 - g).val := by
      rw [hB, evalAtP_sum]
      simp_rw [evalAtP_monomial]
      rw [← Finset.sum_fiberwise_of_maps_to hρmem]
      refine Finset.sum_congr rfl fun g₀ _ => ?_
      rw [hb]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg' := (Finset.mem_filter.mp hg)
      rw [mul_assoc, ← pow_add]
      congr 1
      refine pow_eq_pow_val_zmod (by omega) ?_
      have h1 := he_int g hg'.1
      have h2 := hρeq g hg'.1
      rw [hg'.2] at h2
      push_cast
      have : ((e g : ℕ) : ZMod n) = (((K : ℤ) - 1 - iρ g : ℤ) : ZMod n) := by
        rw [← h1]; push_cast; rfl
      rw [this, ZMod.natCast_val, ZMod.cast_id', id]
      push_cast
      linear_combination h2
    rw [hval, hcy]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : ZMod n => c g ≠ 0)]
    rw [← hG, Finset.sum_eq_zero (s := Finset.univ.filter (fun g : ZMod n => ¬ c g ≠ 0))
      (fun g hg => by
        have := (Finset.mem_filter.mp hg).2
        push Not at this
        simp [this]), add_zero]
  · -- the number of terms
    refine le_trans ?_ hcard
    have hsub : B.coeff.support ⊆ G₀.image (fun g₀ => -g₀ - (K : ZMod n)) := by
      intro a ha
      rw [Finsupp.mem_support_iff, hcoeff] at ha
      split_ifs at ha with h
      · exact Finset.mem_image.mpr ⟨_, h, by ring⟩
      · exact absurd rfl ha
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    exact_mod_cast this
  · -- the size of the coefficients
    intro a
    rw [hcoeff]
    split_ifs with h
    · set g₀ := -a - (K : ZMod n)
      set F := G.filter (fun g => ρ g = g₀)
      have hinj : Set.InjOn e F := by
        intro g hg g' hg' hee
        have hgF := Finset.mem_filter.mp hg
        have hg'F := Finset.mem_filter.mp hg'
        have h1 := he_int g hgF.1
        have h2 := he_int g' hg'F.1
        have hi : iρ g = iρ g' := by
          rw [hee] at h1
          linarith
        have e1 := hρeq g hgF.1
        have e2 := hρeq g' hg'F.1
        rw [hgF.2] at e1
        rw [hg'F.2, ← hi] at e2
        linear_combination e1 - e2
      have hrange : ∀ g ∈ F, e g < 2 * K - 1 := by
        intro g hg
        have := (abs_le.mp (hiρ g (Finset.mem_filter.mp hg).1)).1
        have h1 := he_int g (Finset.mem_filter.mp hg).1
        omega
      have hsum : ∑ g ∈ F, p ^ e g ≤ ∑ j ∈ Finset.range (2 * K - 1), p ^ j := by
        rw [← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro j hj
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (hrange g hg)
      have hgeom := add_one_mul_geom_sum_le hp (2 * K - 1)
      have hbnd : 2 * |b g₀| ≤ 2 * ((p : ℤ) ^ (2 * K - 1) - 1) := by
        calc 2 * |b g₀| ≤ 2 * ∑ g ∈ F, |c g * (p : ℤ) ^ e g| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ g ∈ F, 2 * |c g| * (p : ℤ) ^ e g := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
              ring
          _ ≤ ∑ g ∈ F, ((p : ℤ) + 1) * (p : ℤ) ^ e g :=
              Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hcb g) (by positivity)
          _ = (((p + 1) * ∑ g ∈ F, p ^ e g : ℕ) : ℤ) := by
              push_cast
              rw [Finset.mul_sum]
          _ ≤ (((p + 1) * ∑ j ∈ Finset.range (2 * K - 1), p ^ j : ℕ) : ℤ) := by
              exact_mod_cast Nat.mul_le_mul_left _ hsum
          _ ≤ ((2 * (p ^ (2 * K - 1) - 1) : ℕ) : ℤ) := by exact_mod_cast hgeom
          _ = 2 * ((p : ℤ) ^ (2 * K - 1) - 1) := by
              have : 1 ≤ p ^ (2 * K - 1) := Nat.one_le_pow _ _ (by omega)
              push_cast [Nat.cast_sub this]
              ring
      linarith
    · simp

/-- `‖B‖₁ ≤ (#terms) · max |B_a|`. -/
theorem l1Norm_le_numTerms_mul {B : CyclicPoly n} {M : ℕ} (h : ∀ a, |B.coeff a| ≤ M) :
    l1Norm B ≤ numTerms B * M := by
  unfold l1Norm numTerms Finsupp.sum
  calc ∑ a ∈ B.coeff.support, (B.coeff a).natAbs ≤ ∑ _a ∈ B.coeff.support, M :=
        Finset.sum_le_sum fun a _ => by
          have h1 := h a
          have h2 : ((B.coeff a).natAbs : ℤ) = |B.coeff a| := Int.natCast_natAbs _
          omega
    _ = B.coeff.support.card * M := by rw [Finset.sum_const, smul_eq_mul]

end DembowskiOstrom
