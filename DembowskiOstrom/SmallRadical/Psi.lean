module

public import DembowskiOstrom.Configurations.Cyclic
public import DembowskiOstrom.Configurations.Heights
public import DembowskiOstrom.Overview.DigitSums
public import DembowskiOstrom.Strip.Configurations
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-!
# The configurations of period one: the map `ψ`

Write-up: `smallradical.tex`, Section "Configurations of period one" (`sec:periodone`):
the map `ψ`, the elements `s_k`, and `lem:periodoneiso`; also the averaging step at the end
of the proof of `prop:exact`.

* For a strip datum `S` with `gcd(γ, m) = 1`, `S.gammaInv = γ̄ ∈ ℤ/mℤ` is the inverse of
  `γ` (Mathlib's `ZMod` inverse, which is a true inverse for units).
* `S.psiConfig p z = ψ(z)`, `ψ(z)_{(u,v)} = x_m(z)_{γ̄ v}`, for `z ∈ ℤ/N_mℤ`.
* `scalarElt p m k = s_k`, the class of `k N_m/(p-1)` in `ℤ/N_mℤ`.
* `ht_m(s_k) = k/(p-1)` is stated as `w_m(s_k) = m k` (`digitSum_scalarElt`), the form in
  which it is used (heights are replaced by doubled digit sums in this chapter).
-/

namespace DembowskiOstrom

/-- `s_k`: the class of the integer `k N_m/(p-1)` in `ℤ/N_mℤ` (write-up: `sec:periodone`,
before `lem:periodoneiso`). -/
def scalarElt (p m : ℕ) (k : ℤ) : ZMod (p ^ m - 1) :=
  ((k * (((p ^ m - 1) / (p - 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ m - 1))

/-- The digits of `k (1 + p + ⋯ + p^{m-1})` are all `k` for `k < p` (write-up:
`lem:periodoneiso`(d)). -/
theorem digits_sum_mul_geomSum {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : k < p) (m : ℕ) :
    (Nat.digits p (k * ∑ i ∈ Finset.range m, p ^ i)).sum = m * k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∑ i ∈ Finset.range m, p ^ (i + 1) = p * ∑ i ∈ Finset.range m, p ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_range_succ', pow_zero, e,
      show k * (p * ∑ i ∈ Finset.range m, p ^ i + 1) = k + p * (k * ∑ i ∈ Finset.range m, p ^ i)
        by ring,
      digits_sum_add_mul_of_lt hp hk, ih]
    ring

/-- **Digit sum of `s_k`** (write-up: `lem:periodoneiso`(d), second assertion, in the
form `w_m(s_k) = m k`, equivalent to `ht_m(s_k) = k/(p-1)`): for `0 ≤ k ≤ p - 2` all digits of
`s_k = k (1 + p + ⋯ + p^{m-1})` equal `k`. -/
theorem digitSum_scalarElt {p m : ℕ} (hp : 3 ≤ p) (hm : 0 < m) {k : ℕ} (hk : k ≤ p - 2) :
    digitSum p m (scalarElt p m k) = m * k := by
  have hgeom := Nat.geomSum_eq (by omega : 2 ≤ p) m
  have hdvd : p - 1 ∣ p ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 m
  have hqN : (p ^ m - 1) / (p - 1) * (p - 1) = p ^ m - 1 := Nat.div_mul_cancel hdvd
  rw [← hgeom] at hqN
  have hq1 : 1 ≤ ∑ i ∈ Finset.range m, p ^ i := by
    calc 1 = p ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range m, p ^ i :=
        Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hm)
  have hlt : k * ∑ i ∈ Finset.range m, p ^ i < p ^ m - 1 := by
    rw [← hqN, mul_comm _ (p - 1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hval : (scalarElt p m k).val = k * ∑ i ∈ Finset.range m, p ^ i := by
    unfold scalarElt
    rw [← hgeom, show ((k : ℤ) * ((∑ i ∈ Finset.range m, p ^ i : ℕ) : ℤ)) =
      ((k * ∑ i ∈ Finset.range m, p ^ i : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
      ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold digitSum
  rw [hval, digits_sum_mul_geomSum (by omega) (by omega)]

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- `γ̄ ∈ ℤ/mℤ` with `γ γ̄ ≡ 1 (mod m)` when `gcd(γ, m) = 1` (write-up: `sec:periodone`). -/
def gammaInv : ZMod S.m := (S.γ : ZMod S.m)⁻¹

/-- `γ γ̄ = 1` in `ℤ/mℤ` if `gcd(γ, m) = 1`. -/
theorem gamma_mul_gammaInv (hγ : IsCoprime S.γ (S.m : ℤ)) :
    (S.γ : ZMod S.m) * S.gammaInv = 1 :=
  ZMod.mul_inv_of_unit _ ((ZMod.isUnit_intCast_iff_isCoprime _ _).mpr hγ.symm)

/-- **The map `ψ`** (write-up: `sec:periodone`, before `lem:periodoneiso`):
`ψ(z)_{(u,v)} = x_m(z)_{γ̄ v}` for `z ∈ ℤ/N_mℤ`. -/
noncomputable def psiConfig (p : ℕ) (z : ZMod (p ^ S.m - 1)) : Strip S.m → UnitAddCircle :=
  fun g => toConfig p S.m z (S.gammaInv * g.2)

variable {p : ℕ}

/-! ### `lem:periodoneiso`(a) -/

/-- **`ψ` is a homomorphism** (write-up: `lem:periodoneiso`(a)). -/
theorem psiConfig_add (hp : 2 ≤ p) (z z' : ZMod (p ^ S.m - 1)) :
    S.psiConfig p (z + z') = S.psiConfig p z + S.psiConfig p z' := by
  funext g
  simp [psiConfig, toConfig_add hp]

/-- `ψ(-z) = -ψ(z)` (write-up: `lem:periodoneiso`(a); used in the proof of
`prop:exact`, "`-y = ψ(-z')`"). -/
theorem psiConfig_neg (hp : 2 ≤ p) (z : ZMod (p ^ S.m - 1)) :
    S.psiConfig p (-z) = -S.psiConfig p z := by
  funext g
  simp [psiConfig, toConfig_neg hp]

/-- `ψ(z)_{(0, γ i)} = x_m(z)_i` (write-up: proof of `lem:periodoneiso`(a)). -/
theorem psiConfig_gamma_mul (hγ : IsCoprime S.γ (S.m : ℤ)) (z : ZMod (p ^ S.m - 1))
    (u : ℤ) (i : ZMod S.m) :
    S.psiConfig p z (u, (S.γ : ZMod S.m) * i) = toConfig p S.m z i := by
  simp only [psiConfig]
  rw [← mul_assoc, mul_comm S.gammaInv, S.gamma_mul_gammaInv hγ, one_mul]

/-- **`ψ` is injective** (write-up: `lem:periodoneiso`(a)). -/
theorem psiConfig_injective (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ)) :
    Function.Injective (S.psiConfig p) := by
  intro z z' h
  apply toConfig_injective (n := S.m) hp
  funext i
  have := congrFun h (0, (S.γ : ZMod S.m) * i)
  rwa [S.psiConfig_gamma_mul hγ, S.psiConfig_gamma_mul hγ] at this

/-- **`ψ` maps into `𝐇_1`** (write-up: `lem:periodoneiso`(a)). -/
theorem psiConfig_mem_periodicConfigs (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    (z : ZMod (p ^ S.m - 1)) : S.psiConfig p z ∈ S.periodicConfigs p 1 := by
  rw [S.mem_periodicConfigs_iff]
  refine ⟨fun g => ?_, ?_⟩
  · simp only [psiConfig, σ, Prod.snd_add]
    rw [mul_add, mul_comm S.gammaInv (S.γ : ZMod S.m), S.gamma_mul_gammaInv hγ]
    exact toConfig_mem_configurations hp z _
  · funext g
    simp [shift, psiConfig]

/-- **Configurations of period one only depend on the second coordinate** (write-up: before
`lem:periodoneiso`, "their coordinates `x_{(u,v)}` depend only on `v`"). -/
theorem apply_eq_apply_zero_of_mem_periodicConfigs_one {x : Strip S.m → UnitAddCircle}
    (hx : x ∈ S.periodicConfigs p 1) (u : ℤ) (v : ZMod S.m) : x (u, v) = x (0, v) := by
  have hs : ∀ g : Strip S.m, x (g + ((1 : ℤ), (0 : ZMod S.m))) = x g := fun g =>
    congrFun (S.mem_periodicConfigs_iff.mp hx).2 g
  induction u using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have := hs ((k : ℤ), v)
    simp only [Prod.mk_add_mk, add_zero] at this
    rw [this, ih]
  | pred k ih =>
    have := hs ((-(k : ℤ) - 1), v)
    simp only [Prod.mk_add_mk, add_zero, sub_add_cancel] at this
    rw [← this, ih]

/-- **`ψ` maps onto `𝐇_1`** (write-up: `lem:periodoneiso`(a)). -/
theorem exists_psiConfig_eq (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.periodicConfigs p 1) :
    ∃ z, S.psiConfig p z = x := by
  set x' : ZMod S.m → UnitAddCircle := fun i => x (0, (S.γ : ZMod S.m) * i) with hx'
  have hx'mem : x' ∈ configurations p (1 : ZMod S.m) := by
    intro i
    have h1 := (S.mem_periodicConfigs_iff.mp hx).1 ((0 : ℤ), (S.γ : ZMod S.m) * i)
    simp only [σ, Prod.mk_add_mk, zero_add] at h1
    simp only [hx']
    rw [h1, S.apply_eq_apply_zero_of_mem_periodicConfigs_one hx, mul_add, mul_one]
  obtain ⟨z, hz⟩ := toConfig_surjective hp hx'mem
  refine ⟨z, funext fun g => ?_⟩
  obtain ⟨u, v⟩ := g
  simp only [psiConfig]
  rw [hz, hx', S.apply_eq_apply_zero_of_mem_periodicConfigs_one hx u v]
  simp only
  rw [← mul_assoc, S.gamma_mul_gammaInv hγ, one_mul]

/-- **`|𝐇_1| = N_m`** (write-up: consequence of `lem:periodoneiso`(a), used for
`eq:Gcount`). -/
theorem card_periodicConfigs_one (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ)) :
    Nat.card (S.periodicConfigs p 1) = p ^ S.m - 1 := by
  have hN : 0 < p ^ S.m - 1 := pow_sub_one_pos_of_neZero (n := S.m) hp
  have : NeZero (p ^ S.m - 1) := ⟨hN.ne'⟩
  let f : ZMod (p ^ S.m - 1) → S.periodicConfigs p 1 := fun z =>
    ⟨S.psiConfig p z, S.psiConfig_mem_periodicConfigs hp hγ z⟩
  have hf : Function.Bijective f := by
    refine ⟨fun z z' h => S.psiConfig_injective hp hγ (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨z, hz⟩ := S.exists_psiConfig_eq hp hγ x.2
    exact ⟨z, Subtype.ext hz⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_zmod]

/-! ### `lem:periodoneiso`(b), (c), (d) -/

/-- **Shifts of `ψ(z)`** (write-up: `lem:periodoneiso`(b)):
`S^{(u,v)} ψ(z) = ψ(p^{γ̄ v} z)`. -/
theorem shift_psiConfig (hp : 2 ≤ p) (g : Strip S.m) (z : ZMod (p ^ S.m - 1)) :
    shift g (S.psiConfig p z) =
      S.psiConfig p ((p : ZMod (p ^ S.m - 1)) ^ (S.gammaInv * g.2).val * z) := by
  funext g'
  simp only [shift, psiConfig, Prod.snd_add]
  rw [toConfig_pow_mul hp, shift, mul_add]

/-- `γ̄` is a unit, so `v ↦ γ̄ v` is a bijection of `ℤ/mℤ` (write-up: proof of
`lem:periodoneiso`(a)). -/
theorem bijective_gammaInv_mul (hγ : IsCoprime S.γ (S.m : ℤ)) :
    Function.Bijective fun v : ZMod S.m => S.gammaInv * v := by
  refine ⟨fun a b h => ?_, fun w => ⟨(S.γ : ZMod S.m) * w, ?_⟩⟩
  · have := congrArg ((S.γ : ZMod S.m) * ·) h
    simpa only [← mul_assoc, S.gamma_mul_gammaInv hγ, one_mul] using this
  · simp only
    rw [← mul_assoc, mul_comm S.gammaInv, S.gamma_mul_gammaInv hγ, one_mul]

/-- `∑_v {ψ(z)_{(u, v)}} = w_m(z)/(p - 1)` (write-up: proof of `lem:periodoneiso`(c)). -/
theorem sum_frac_psiConfig_eq (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    (z : ZMod (p ^ S.m - 1)) (u : ℤ) :
    ∑ v : ZMod S.m, frac (S.psiConfig p z (u, v)) = (digitSum p S.m z : ℝ) / ((p : ℝ) - 1) := by
  rw [← sum_frac_toConfig hp z]
  exact Function.Bijective.sum_comp (S.bijective_gammaInv_mul hγ)
    (fun i => frac (toConfig p S.m z i))

/-- **Height of `ψ(z)` along a column** (write-up: `lem:periodoneiso`(c), first
assertion): `m⁻¹ ∑_{v ∈ ℤ/mℤ} {ψ(z)_{(0,v)}} = ht_m(z)`.  Uses `lem:heights`(d). -/
theorem sum_frac_psiConfig (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    (z : ZMod (p ^ S.m - 1)) :
    (∑ v : ZMod S.m, frac (S.psiConfig p z ((0 : ℤ), v))) / S.m = height p S.m z := by
  rw [S.sum_frac_psiConfig_eq hp hγ z 0, height]
  have hp1 : (1 : ℕ) ≤ p := by omega
  push_cast [Nat.cast_sub hp1]
  have hm : (S.m : ℝ) ≠ 0 := by exact_mod_cast S.m_pos.ne'
  have hp' : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  field_simp

/-- **Coordinates of `ψ(z)` are not small** (write-up: `lem:periodoneiso`(c), second
assertion): if `z ≠ 0`, then `{ψ(z)_g} ≥ 1/N_m` for all `g`. -/
theorem inv_le_frac_psiConfig (hp : 2 ≤ p) {z : ZMod (p ^ S.m - 1)} (hz : z ≠ 0)
    (g : Strip S.m) :
    1 / ((p ^ S.m - 1 : ℕ) : ℝ) ≤ frac (S.psiConfig p z g) := by
  have hN : 0 < p ^ S.m - 1 := pow_sub_one_pos_of_neZero (n := S.m) hp
  have : NeZero (p ^ S.m - 1) := ⟨hN.ne'⟩
  simp only [psiConfig]
  rw [frac_toConfig hp]
  have hne : (p : ZMod (p ^ S.m - 1)) ^ (S.gammaInv * g.2).val * z ≠ 0 := by
    intro h0
    apply hz
    have hu : IsUnit ((p : ZMod (p ^ S.m - 1)) ^ (S.gammaInv * g.2).val) := by
      apply IsUnit.pow
      have := pow_eq_one_zmod (p := p) (by omega) S.m
      exact IsUnit.of_mul_eq_one ((p : ZMod (p ^ S.m - 1)) ^ (S.m - 1))
        (by rw [← pow_succ', Nat.sub_add_cancel S.m_pos, this])
    exact (hu.mul_right_eq_zero).mp h0
  have h1 : 1 ≤ ((p : ZMod (p ^ S.m - 1)) ^ (S.gammaInv * g.2).val * z).val :=
    Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr hne)
  have hN' : (0 : ℝ) < ((p ^ S.m - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hN'.le

/-- **`ψ(s_k)` is constant** (write-up: `lem:periodoneiso`(d), first assertion): every
coordinate of `ψ(s_k)` is the class of `k/(p-1)`. -/
theorem psiConfig_scalarElt (hp : 2 ≤ p) (k : ℤ) (g : Strip S.m) :
    S.psiConfig p (scalarElt p S.m k) g = (((k : ℝ) / ((p : ℝ) - 1) : ℝ) : UnitAddCircle) := by
  have hN : 0 < p ^ S.m - 1 := pow_sub_one_pos_of_neZero (n := S.m) hp
  set q := (p ^ S.m - 1) / (p - 1) with hq
  have hdvd : p - 1 ∣ p ^ S.m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 S.m
  have hqN : q * (p - 1) = p ^ S.m - 1 := Nat.div_mul_cancel hdvd
  set j := (S.gammaInv * g.2).val
  simp only [psiConfig]
  rw [toConfig_apply_of_cast_eq hp (scalarElt p S.m k) (S.gammaInv * g.2) (k := j) (t := k * (q : ℤ))
    (ZMod.natCast_zmod_val _) rfl]
  have hdvdj : p - 1 ∣ p ^ j - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 j
  obtain ⟨D, hD⟩ := hdvdj
  apply coe_eq_coe_of_sub_eq_intCast (k := k * (D : ℤ))
  have hqj : (D : ℝ) * ((p : ℝ) - 1) = (p : ℝ) ^ j - 1 := by
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have := congrArg (Nat.cast (R := ℝ)) hD
    push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ p)] at this
    linarith
  have hqN' : (q : ℝ) * ((p : ℝ) - 1) = ((p ^ S.m - 1 : ℕ) : ℝ) := by
    rw [← hqN]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hq0 : (q : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hqN'
    have : (0 : ℝ) < ((p ^ S.m - 1 : ℕ) : ℝ) := by exact_mod_cast hN
    linarith
  rw [← hqN']
  push_cast
  field_simp
  linear_combination (-(k : ℝ)) * hqj

/-! ### Averaging over the translates `(0, v)` -/

/-- `ψ(z)_{(u, v)} = ψ(z)_{(0, v)}` (write-up: proof of `lem:periodoneiso`(a)). -/
theorem psiConfig_apply_fst (z : ZMod (p ^ S.m - 1)) (g : Strip S.m) :
    S.psiConfig p z g = S.psiConfig p z ((0 : ℤ), g.2) := rfl

/-- **Mean over the translates `(0, v)`** (write-up: step in the proof of `prop:exact`,
"the mean value of the sum in `eq:exactsum` over these `g` is `n (ht_m(z) + ht_m(-z'))`"): when
`v` runs through `ℤ/mℤ` and `i` is fixed, the second coordinate of `κ(i) + (0, v)` runs
through `ℤ/mℤ`, and the coordinates of `ψ(z)` only depend on it, so by
`lem:periodoneiso`(c), `∑_v ∑_i {ψ(z)_{κ(i)+(0,v)}} = m n ht_m(z)`. -/
theorem sum_sum_frac_psiConfig_chart [NeZero n] (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    (z : ZMod (p ^ S.m - 1)) :
    ∑ v : ZMod S.m, ∑ i : ZMod n, frac (S.psiConfig p z (S.chart i + ((0 : ℤ), v))) =
      (S.m : ℝ) * n * height p S.m z := by
  rw [Finset.sum_comm]
  have hrow : ∀ i : ZMod n, ∑ v : ZMod S.m, frac (S.psiConfig p z (S.chart i + ((0 : ℤ), v))) =
      (S.m : ℝ) * height p S.m z := by
    intro i
    rw [← S.sum_frac_psiConfig hp hγ z]
    have hm : (S.m : ℝ) ≠ 0 := by exact_mod_cast S.m_pos.ne'
    rw [mul_div_cancel₀ _ hm]
    simp only [S.psiConfig_apply_fst z (S.chart i + _), Prod.snd_add]
    exact Fintype.sum_equiv (Equiv.addLeft (S.chart i).2) _ _ (fun v => rfl)
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  ring

end StripDatum

end DembowskiOstrom
