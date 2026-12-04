module

public import DembowskiOstrom.Localization.Residues
public import DembowskiOstrom.Configurations.Cyclic
public import DembowskiOstrom.Configurations.Heights

@[expose] public section

/-!
# Periodic digits, separation, digit sums by blocks

Write-up: `localization.tex`: `eq:periodicd` and `lem:separation` (Section "Rows and
collected forms", `sec:rows`) and `lem:blockvalues` (Section "The basic inequality",
`sec:basic`).

* `eq:periodicd` is proved in the write-up with the map `μ` of `lem:cyclic`(c), which is
  `DembowskiOstrom.inflate` (`Configurations/Cyclic`, with `inflate_add`,
  `inflate_reduceExponent_mul`).
* `lem:blockvalues` uses the second inequality of `eq:subadditive` (digits.tex), which is
  `DembowskiOstrom.digitSum_finset_sum_le` in `Configurations/Heights`.
* `s_p(x)` (sum of the base-`p` digits of a natural number `x`) is `(Nat.digits p x).sum`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### Auxiliary facts on `powSum` -/

/-- The element of `ℛ_m` with coefficient family `c`. -/
noncomputable def ofFun {m : ℕ} [NeZero m] (c : ZMod m → ℤ) : CyclicPoly m :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c)

/-- The coefficients of `ofFun c` are `c`. -/
theorem coeff_ofFun {m : ℕ} [NeZero m] (c : ZMod m → ℤ) (j : ZMod m) :
    (ofFun c).coeff j = c j := by
  simp [ofFun]

/-- `powSum p m c = (ofFun c)(p)`. -/
theorem powSum_eq_evalAtP_ofFun {m : ℕ} [NeZero m] (c : ZMod m → ℤ) :
    powSum p m c = evalAtP p m (ofFun c) := by
  rw [evalAtP_eq_powSum (NeZero.pos m)]
  simp only [coeff_ofFun]

/-- `powSum` is additive in the coefficient family. -/
theorem powSum_add {m : ℕ} (c c' : ZMod m → ℤ) :
    powSum p m (fun j ↦ c j + c' j) = powSum p m c + powSum p m c' := by
  unfold powSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- `p^{⟨t⟩} ∑_s c_s p^s = ∑_s c_{s - t} p^s` in `ℤ/N_mℤ`. -/
theorem pow_mul_powSum {m : ℕ} [NeZero m] (hp : 0 < p) (t : ZMod m) (c : ZMod m → ℤ) :
    (p : ZMod (p ^ m - 1)) ^ t.val * powSum p m c = powSum p m fun s ↦ c (s - t) := by
  rw [powSum_eq_evalAtP_ofFun, powSum_eq_evalAtP_ofFun, ← evalAtP_xPow,
    ← evalAtP_mul hp (NeZero.pos m)]
  congr 1
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ ?_)
  rw [coeff_xPow_mul, coeff_ofFun, coeff_ofFun]

/-- `N_n / N_{n₀} = ∑_{0 ≤ l < R} p^{l n₀}` (write-up: proof of `eq:periodicd`). -/
theorem geom_div_eq (hS : SubringSetup n n₀ R) (hp : 2 ≤ p) :
    (p ^ n - 1) / (p ^ n₀ - 1) = ∑ l ∈ Finset.range R, p ^ (n₀ * l) := by
  have h2 : 2 ≤ p ^ n₀ := Nat.one_lt_pow hS.n₀_pos.ne' (by omega)
  rw [hS.n_eq, pow_mul, ← Nat.geomSum_eq h2]
  exact Finset.sum_congr rfl fun l _ ↦ (pow_mul p n₀ l).symm

/-! ### Elements with periodic digits (`eq:periodicd`) -/

/-- `μ(p^s) = ∑_{j̄ = s} p^j` (write-up: step in the proof of `eq:periodicd`), where
`μ = inflate p n n₀` is the map of `lem:cyclic`(c) and `j` runs through the
representatives `0 ≤ j < n` with residue `s`. -/
theorem inflate_pow_eq_sum (hS : SubringSetup n n₀ R) (hp : 2 ≤ p) (s : ℕ) (hs : s < n₀) :
    inflate p n n₀ ((p : ZMod (p ^ n₀ - 1)) ^ s) =
      ∑ j ∈ (Finset.range n).filter (fun j => j % n₀ = s), (p : ZMod (p ^ n - 1)) ^ j := by
  have hn₀ := hS.n₀_pos
  have hset : (Finset.range n).filter (fun j => j % n₀ = s) =
      (Finset.range R).image fun l ↦ s + n₀ * l := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hjs⟩
      refine ⟨j / n₀, Nat.div_lt_of_lt_mul (hS.n_eq ▸ hj), ?_⟩
      rw [← hjs]
      exact Nat.mod_add_div j n₀
    · rintro ⟨l, hl, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hS.n_eq]
        calc s + n₀ * l < n₀ + n₀ * l := by omega
          _ = n₀ * (l + 1) := by ring
          _ ≤ n₀ * R := Nat.mul_le_mul_left _ hl
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  unfold inflate
  rw [← Nat.cast_pow, ZMod.val_natCast, cast_mod_mul_inflate (p := p) hS.dvd, geom_div_eq hS hp,
    hset, Finset.sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left hn₀ (by omega)]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `z_a = μ(∑_s a_s p^s)` (write-up: proof of `eq:periodicd`). -/
theorem periodicElt_eq_inflate (hS : SubringSetup n n₀ R) (hp : 2 ≤ p) (a : ZMod n₀ → ℤ) :
    periodicElt p n n₀ a = inflate p n n₀ (powSum p n₀ a) := by
  have := hS.neZero
  let μ : ZMod (p ^ n₀ - 1) →+ ZMod (p ^ n - 1) :=
    AddMonoidHom.mk' (inflate p n n₀) (inflate_add hp hS.dvd)
  have hμ : ∀ z, inflate p n n₀ z = μ z := fun _ ↦ rfl
  rw [hμ, powSum, map_sum]
  have hterm : ∀ s ∈ Finset.range n₀,
      μ ((a (s : ZMod n₀) : ZMod (p ^ n₀ - 1)) * (p : ZMod (p ^ n₀ - 1)) ^ s) =
        ∑ j ∈ (Finset.range n).filter (fun j => j % n₀ = s),
          (a (residue n₀ (j : ZMod n)) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ j := by
    intro s hs
    rw [← zsmul_eq_mul, map_zsmul, ← hμ, inflate_pow_eq_sum hS hp s (Finset.mem_range.mp hs),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [zsmul_eq_mul, residue, ZMod.val_cast_of_lt hj.1, ← ZMod.natCast_mod j n₀, hj.2]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_fiberwise_of_maps_to fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt j hS.n₀_pos)]
  rfl

/-- **Periodic digits and `d`** (write-up: `eq:periodicd`): under the standing
assumptions (image of `d` in `ℤ/N_{n₀}ℤ` equal to `1 + p^t`),
`d z_a = ∑_j (a_{j̄} + a_{j̄ - t}) p^j` for every family `a` of integers. -/
theorem mul_periodicElt {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) (a : ZMod n₀ → ℤ) :
    d * periodicElt p n n₀ a = periodicElt p n n₀ (fun s => a s + a (s - t)) := by
  have hS' := hS.toSubringSetup
  have := hS'.neZero
  have : NeZero n₀ := ⟨hS'.n₀_pos.ne'⟩
  have hp2 : 2 ≤ p := by have := hS.five_le_p; omega
  rw [periodicElt_eq_inflate hS' hp2, periodicElt_eq_inflate hS' hp2,
    ← inflate_reduceExponent_mul hp2 hS'.dvd, hS.image_eq, one_add_mul,
    pow_mul_powSum (by omega), powSum_add]

/-! ### A criterion for `E(p) ≠ 0` (`lem:separation`) -/

/-- **Separation criterion** (write-up: `lem:separation`).  Let `E ≠ 0` and `1 ≤ D ≤ n`
with `‖E‖₁ < p^{D-1}` and `|[j - j']_n| ≥ D` for any two different exponents `j`, `j'`
of `E`.  Then `E(p) ≠ 0`. -/
theorem evalAtP_ne_zero_of_separated (hp : 2 ≤ p) {E : CyclicPoly n} (hE : E ≠ 0) {D : ℕ}
    (hD1 : 1 ≤ D) (hDn : D ≤ n) (hnorm : l1Norm E < p ^ (D - 1))
    (hsep : ∀ j ∈ supp E, ∀ j' ∈ supp E, j ≠ j' → D ≤ cabs (j - j')) :
    evalAtP p n E ≠ 0 := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hp0 : 0 < p := by omega
  obtain ⟨j₀, hj₀⟩ : (supp E).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hE
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_zero]
    exact Finsupp.support_eq_empty.mp h
  -- the exponents `ι_j = ⟨j - j₀⟩`
  have hsepv : ∀ j ∈ supp E, j ≠ j₀ → D ≤ (j - j₀).val ∧ (j - j₀).val ≤ n - D := by
    intro j hj hne
    have hD := hsep j hj j₀ hj₀ hne
    set y := j - j₀
    have hy := ZMod.val_lt y
    have h1 : cabs y ≤ y.val := by
      have := cabs_intCast_le (m := n) (y.val : ℤ)
      rwa [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natAbs_natCast] at this
    have h2 : cabs y ≤ n - y.val := by
      have := cabs_intCast_le (m := n) ((y.val : ℤ) - n)
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero] at this
      omega
    omega
  -- the integer `x`
  set x : ℤ := ∑ j ∈ supp E, E.coeff j * (p : ℤ) ^ (j - j₀).val with hx
  have hval : evalAtP p n E = (p : ZMod (p ^ n - 1)) ^ j₀.val * (x : ZMod (p ^ n - 1)) := by
    rw [evalAtP, Finsupp.sum, hx]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j₀ + (j - j₀) = j := by ring
    rw [show (p : ZMod (p ^ n - 1)) ^ j.val =
      (p : ZMod (p ^ n - 1)) ^ j₀.val * (p : ZMod (p ^ n - 1)) ^ (j - j₀).val by
        rw [← p_pow_val_add hp0 hn, hj]]
    ring
  -- `|x| < N`
  have hNpos : (1 : ℕ) ≤ p ^ n := Nat.one_le_pow _ _ hp0
  have hxlt : x.natAbs < p ^ n - 1 := by
    have hle : |x| ≤ (l1Norm E : ℤ) * (p : ℤ) ^ (n - D) := by
      rw [hx]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [l1Norm, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_pow, Nat.abs_cast, Int.natCast_natAbs]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hp0) ?_)
        (abs_nonneg _)
      by_cases hj' : j = j₀
      · rw [hj', sub_self, ZMod.val_zero]
        exact Nat.zero_le _
      · exact (hsepv j hj hj').2
    have hlt : (l1Norm E : ℤ) * (p : ℤ) ^ (n - D) < (p : ℤ) ^ (n - 1) := by
      have h1 : (l1Norm E : ℤ) < (p : ℤ) ^ (D - 1) := by exact_mod_cast hnorm
      have h2 : (0 : ℤ) < (p : ℤ) ^ (n - D) := by positivity
      calc (l1Norm E : ℤ) * (p : ℤ) ^ (n - D) < (p : ℤ) ^ (D - 1) * (p : ℤ) ^ (n - D) :=
            mul_lt_mul_of_pos_right h1 h2
        _ = (p : ℤ) ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    have hpn : p ^ (n - 1) < p ^ n - 1 + 1 := by
      have h1 : p ^ n = p * p ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h2 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ hp0
      have h3 : 2 * p ^ (n - 1) ≤ p * p ^ (n - 1) := Nat.mul_le_mul_right _ hp
      omega
    have : (x.natAbs : ℤ) < (p : ℤ) ^ (n - 1) := by
      rw [Int.natCast_natAbs]
      exact hle.trans_lt hlt
    have : x.natAbs < p ^ (n - 1) := by exact_mod_cast this
    omega
  -- `x ≠ 0`
  have hx0 : x ≠ 0 := by
    intro h0
    have hsplit := Finset.add_sum_erase (supp E)
      (fun j ↦ E.coeff j * (p : ℤ) ^ (j - j₀).val) hj₀
    simp only [sub_self, ZMod.val_zero, pow_zero, mul_one] at hsplit
    have hdvd : (p : ℤ) ^ D ∣ ∑ j ∈ (supp E).erase j₀, E.coeff j * (p : ℤ) ^ (j - j₀).val := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (hsepv j hj.2 hj.1).1) _
    have hdvd0 : (p : ℤ) ^ D ∣ E.coeff j₀ := by
      have : E.coeff j₀ = -∑ j ∈ (supp E).erase j₀, E.coeff j * (p : ℤ) ^ (j - j₀).val := by
        rw [← hx, h0] at hsplit
        linarith
      rw [this]
      exact hdvd.neg_right
    have hne : E.coeff j₀ ≠ 0 := mem_supp_iff.mp hj₀
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd0)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
    have h1 := natAbs_coeff_le_l1Norm E j₀
    have h2 : p ^ (D - 1) ≤ p ^ D := Nat.pow_le_pow_right hp0 (by omega)
    omega
  -- conclusion
  intro h
  rw [hval] at h
  have hunit : (p : ZMod (p ^ n - 1)) ^ (-j₀).val * (p : ZMod (p ^ n - 1)) ^ j₀.val = 1 := by
    rw [← p_pow_val_add hp0 hn, neg_add_cancel, ZMod.val_zero, pow_zero]
  have hx' : (x : ZMod (p ^ n - 1)) = 0 := by
    rw [← one_mul (x : ZMod (p ^ n - 1)), ← hunit, mul_assoc, h, mul_zero]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx'
  apply hx0
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx' ?_
  rw [Int.natAbs_natCast]
  exact hxlt

/-! ### Digit sums by blocks (`lem:blockvalues`) -/

/-- `w(∑_{i ∈ s} z_i) ≤ ∑_{i ∈ s} w(z_i)` (iterated first inequality of
`eq:subadditive`). -/
theorem digitSum_finset_sum_le_sum (hp : 2 ≤ p) (hn : 0 < n) {ι : Type*} (s : Finset ι)
    (z : ι → ZMod (p ^ n - 1)) :
    digitSum p n (∑ i ∈ s, z i) ≤ ∑ i ∈ s, digitSum p n (z i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [digitSum]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (digitSum_add_le hp hn _ _).trans (Nat.add_le_add_left ih _)

/-- `w(⟨δ_0 δ_1 …⟩_p · p^e) ≤ ∑ δ_l` for every list of natural numbers `δ_l` (the base-`p`
expansion in the proof of `lem:blockvalues`). -/
theorem digitSum_ofDigits_mul_pow_le (hp : 3 ≤ p) (hn : 0 < n) (L : List ℕ) (e : ℕ) :
    digitSum p n (((Nat.ofDigits p L : ℕ) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ e) ≤
      L.sum := by
  induction L generalizing e with
  | nil => simp [Nat.ofDigits, digitSum]
  | cons a L ih =>
    have h : ((Nat.ofDigits p (a :: L) : ℕ) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ e =
        (a : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ e +
          ((Nat.ofDigits p L : ℕ) : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (e + 1) := by
      rw [Nat.ofDigits_cons]
      push_cast
      ring
    rw [h, List.sum_cons]
    refine (digitSum_add_le (by omega) hn _ _).trans (Nat.add_le_add ?_ (ih (e + 1)))
    have := digitSum_finset_sum_le (p := p) hp hn ({0} : Finset ℕ) (fun _ ↦ a) (fun _ ↦ e)
    simpa using this

/-- **Digit sums by blocks** (write-up: `lem:blockvalues`).  Let `c_j`, `j ∈ ℤ/nℤ`, be
integers, and let `ℤ/nℤ` be the disjoint union of the sets
`I_i = {j_i, j_i + 1, …, j_i + k_i - 1}` (`i ∈ I`, `k_i ≥ 1`), expressed by `hpart`:
every `x ∈ ℤ/nℤ` is `j_i + l` for exactly one pair `(i, l)` with `l < k_i`.  If the
integers `x_i = ∑_{l<k_i} c_{j_i+l} p^l` are nonnegative, then
`w(∑_j c_j p^j) ≤ ∑_i s_p(x_i)`. -/
theorem digitSum_powSum_le_sum_blocks (hp : 3 ≤ p) (hn : 0 < n) (c : ZMod n → ℤ)
    {ι : Type*} (I : Finset ι) (st : ι → ZMod n) (len : ι → ℕ)
    (_hlen : ∀ i ∈ I, 1 ≤ len i)
    (hpart : ∀ x : ZMod n, ∃! q : ι × ℕ, q.1 ∈ I ∧ q.2 < len q.1 ∧ st q.1 + (q.2 : ZMod n) = x)
    (hx : ∀ i ∈ I, 0 ≤ ∑ l ∈ Finset.range (len i), c (st i + (l : ZMod n)) * (p : ℤ) ^ l) :
    digitSum p n (powSum p n c) ≤
      ∑ i ∈ I, (Nat.digits p
        (∑ l ∈ Finset.range (len i), c (st i + (l : ZMod n)) * (p : ℤ) ^ l).toNat).sum := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hp0 : 0 < p := by omega
  set x : ι → ℤ := fun i ↦ ∑ l ∈ Finset.range (len i), c (st i + (l : ZMod n)) * (p : ℤ) ^ l
  -- `∑_j c_j p^j = ∑_i p^{j_i} x_i`
  have hdecomp : powSum p n c =
      ∑ i ∈ I, ((x i).toNat : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (st i).val := by
    have hinner : ∀ i ∈ I, ((x i).toNat : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (st i).val
        = ∑ l ∈ Finset.range (len i), (c (st i + (l : ZMod n)) : ZMod (p ^ n - 1)) *
          (p : ZMod (p ^ n - 1)) ^ (st i + (l : ZMod n)).val := by
      intro i hi
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hx i hi)]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [p_pow_val_add hp0 hn, ZMod.val_natCast, p_pow_mod_n hp0]
      ring
    rw [powSum_eq_evalAtP_ofFun, evalAtP, Finsupp.sum_fintype _ _ (by simp),
      Finset.sum_congr rfl hinner, Finset.sum_sigma']
    simp only [coeff_ofFun]
    symm
    refine Finset.sum_nbij (fun q ↦ st q.1 + (q.2 : ZMod n)) ?_ ?_ ?_ ?_
    · intro q _
      exact Finset.mem_univ _
    · intro q hq q' hq' h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hq hq'
      have := (hpart (st q.1 + (q.2 : ZMod n))).unique (y₁ := (q.1, q.2)) (y₂ := (q'.1, q'.2))
        ⟨hq.1, hq.2, rfl⟩ ⟨hq'.1, hq'.2, h.symm⟩
      simp only [Prod.mk.injEq] at this
      exact Sigma.ext this.1 (heq_of_eq this.2)
    · intro y _
      obtain ⟨q, hq, _⟩ := hpart y
      refine ⟨⟨q.1, q.2⟩, ?_, hq.2.2⟩
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range]
      exact ⟨hq.1, hq.2.1⟩
    · intro q _
      rfl
  rw [hdecomp]
  refine (digitSum_finset_sum_le_sum (by omega) hn I _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have := digitSum_ofDigits_mul_pow_le hp hn (Nat.digits p (x i).toNat) (st i).val
  rwa [Nat.ofDigits_digits] at this

end DembowskiOstrom.Localization
