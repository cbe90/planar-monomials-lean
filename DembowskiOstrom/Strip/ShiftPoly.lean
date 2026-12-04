module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import DembowskiOstrom.Basic.CyclicPoly
public import DembowskiOstrom.Basic.CyclicPolyAPI
public import DembowskiOstrom.Strip.Configurations
public import DembowskiOstrom.Configurations.Cyclic

@[expose] public section

/-!
# Shift polynomials

Write-up: `strip.tex`, Section "Shift polynomials" (`sec:shiftpol`): `def:shiftpol`,
equation `eq:liftvalue`, `lem:shiftpol`.

* A shift polynomial `F = ∑ F_g S^g` is an element of the group ring
  `ShiftPoly m = ℤ[Σ] = AddMonoidAlgebra ℤ (ℤ × ZMod m)`; it acts on families
  `x : Σ → M` by `ShiftPoly.act F x = ∑ F_g S^g x`.  Ring multiplication is composition
  (`act_mul`).
* `ShiftPoly.l1Norm F = ‖F‖₁`; the support of `F` is `F.coeff.support`.
* `S.shiftValue p F = F(p) = ∑ F_g p^{ρ(g)} ∈ ℤ/N_nℤ`.
* `S.liftPoly A = A^* = ∑ A_a S^{a^*}` is the lift of `A ∈ ℛ_n`.
* `ShiftPoly.NonnegSupport F`: the support of `F` lies in `Σ⁺` (first coordinate `≥ 0`,
  write-up: before `def:regular`).
-/

namespace DembowskiOstrom

open CyclicPoly

/-- **Shift polynomials** on the strip `Σ = ℤ × ℤ/mℤ` (write-up: `def:shiftpol`): the group
ring `ℤ[Σ]`.  The element `single g c` is `c S^g`. -/
abbrev ShiftPoly (m : ℕ) : Type := AddMonoidAlgebra ℤ (Strip m)

namespace ShiftPoly

variable {m : ℕ}

/-- The shift `S^g` as a shift polynomial. -/
noncomputable abbrev ofShift (g : Strip m) : ShiftPoly m := AddMonoidAlgebra.single g 1

/-- The action of a shift polynomial on families: `F x = ∑_g F_g S^g x`
(write-up: `def:shiftpol`). -/
noncomputable def act {M : Type*} [AddCommGroup M] (F : ShiftPoly m) (x : Strip m → M) :
    Strip m → M :=
  F.coeff.sum fun g c => c • shift g x

/-- `‖F‖₁ = ∑_g |F_g|` (write-up: `def:shiftpol`). -/
noncomputable def l1Norm (F : ShiftPoly m) : ℕ :=
  F.coeff.sum fun _ c => c.natAbs

/-- The support of `F` lies in `Σ⁺ = {(u, v) : u ≥ 0}` (write-up: before `def:regular`). -/
def NonnegSupport (F : ShiftPoly m) : Prop :=
  ∀ g ∈ F.coeff.support, 0 ≤ g.1

/-! ### Basic properties of the action (write-up: after `def:shiftpol`) -/

/-- `(c S^g) x = c S^g x`. -/
theorem act_single {M : Type*} [AddCommGroup M] (g : Strip m) (c : ℤ) (x : Strip m → M) :
    act (AddMonoidAlgebra.single g c) x = c • shift g x := by
  simp [act, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- The action is additive in the shift polynomial. -/
theorem act_add {M : Type*} [AddCommGroup M] (F G : ShiftPoly m) (x : Strip m → M) :
    act (F + G) x = act F x + act G x := by
  unfold act
  rw [AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (h := fun g c => c • shift g x) (by simp) (fun _ _ _ => add_smul _ _ _)]

/-- `0` acts as `0`. -/
theorem act_zero {M : Type*} [AddCommGroup M] (x : Strip m → M) : act (0 : ShiftPoly m) x = 0 := by
  simp [act]

/-- The action is `ℤ`-linear in the shift polynomial. -/
theorem act_zsmul {M : Type*} [AddCommGroup M] (k : ℤ) (F : ShiftPoly m) (x : Strip m → M) :
    act (k • F) x = k • act F x := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, act_zero, smul_zero]
  | add F G hF hG => rw [smul_add, act_add, act_add, hF, hG, smul_add]
  | single g c =>
    rw [AddMonoidAlgebra.smul_single, act_single, act_single, smul_eq_mul, mul_smul]

/-- `1` acts as the identity. -/
theorem act_one {M : Type*} [AddCommGroup M] (x : Strip m → M) : act (1 : ShiftPoly m) x = x := by
  rw [AddMonoidAlgebra.one_def, act_single, one_smul, shift_zero]

/-- The product of shift polynomials acts as the composition
(write-up: after `def:shiftpol`). -/
theorem act_mul {M : Type*} [AddCommGroup M] (F G : ShiftPoly m) (x : Strip m → M) :
    act (F * G) x = act F (act G x) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, act_zero, act_zero]
  | add F F' hF hF' => rw [add_mul, act_add, act_add, hF, hF']
  | single g c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [mul_zero, act_zero, act_single]
      exact (smul_zero c).symm
    | add G G' hG hG' =>
      rw [mul_add, act_add, act_add, hG, hG', act_single, act_single, act_single, shift_add,
        smul_add]
    | single g' c' =>
      rw [AddMonoidAlgebra.single_mul_single, act_single, act_single, act_single, shift_zsmul,
        shift_shift, smul_smul]

/-- Each shift polynomial acts additively on families. -/
theorem act_add_right {M : Type*} [AddCommGroup M] (F : ShiftPoly m) (x y : Strip m → M) :
    act F (x + y) = act F x + act F y := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [act_zero, act_zero, act_zero, add_zero]
  | add F G hF hG => rw [act_add, act_add, act_add, hF, hG]; abel
  | single g c => rw [act_single, act_single, act_single, shift_add, smul_add]

/-- Each shift polynomial acts `ℤ`-linearly on families. -/
theorem act_zsmul_right {M : Type*} [AddCommGroup M] (F : ShiftPoly m) (k : ℤ)
    (x : Strip m → M) : act F (k • x) = k • act F x := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [act_zero, act_zero, smul_zero]
  | add F G hF hG => rw [act_add, act_add, hF, hG, smul_add]
  | single g c => rw [act_single, act_single, shift_zsmul, smul_comm]

/-- Each shift polynomial maps `0` to `0`. -/
theorem act_zero_right {M : Type*} [AddCommGroup M] (F : ShiftPoly m) :
    act F (0 : Strip m → M) = 0 := by
  have := act_zsmul_right F 0 (0 : Strip m → M)
  rwa [zero_smul, zero_smul] at this

/-- Each shift polynomial commutes with negation of families. -/
theorem act_neg_right {M : Type*} [AddCommGroup M] (F : ShiftPoly m) (x : Strip m → M) :
    act F (-x) = -act F x := by
  have := act_zsmul_right F (-1) x
  rwa [neg_one_zsmul, neg_one_zsmul] at this

/-- Shift polynomials commute with the shifts (write-up: after
`def:shiftpol`). -/
theorem act_shift {M : Type*} [AddCommGroup M] (F : ShiftPoly m) (g : Strip m)
    (x : Strip m → M) : act F (shift g x) = shift g (act F x) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [act_zero, act_zero]; rfl
  | add F G hF hG => rw [act_add, act_add, hF, hG, shift_add]
  | single g' c => rw [act_single, act_single, shift_zsmul, shift_shift, shift_shift, add_comm]

/-- Shift polynomials map configurations into configurations (write-up: after
`def:shiftpol`; uses `lem:Hgroup`(a)). -/
theorem act_mem_configurations (F : ShiftPoly m) {p : ℕ} {σ : Strip m}
    {x : Strip m → UnitAddCircle} (hx : x ∈ configurations p σ) :
    act F x ∈ configurations p σ := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [act_zero]; exact AddSubgroup.zero_mem _
  | add F G hF hG => rw [act_add]; exact AddSubgroup.add_mem _ hF hG
  | single g c =>
    rw [act_single]
    exact AddSubgroup.zsmul_mem _ (shift_mem_configurations hx g) c

/-- The support of a product of shift polynomials with support in `Σ⁺` lies in `Σ⁺`
(write-up: before `def:regular`, "form a ring"). -/
theorem NonnegSupport.mul {F G : ShiftPoly m} (hF : NonnegSupport F) (hG : NonnegSupport G) :
    NonnegSupport (F * G) := by
  classical
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset F G hg)
  exact add_nonneg (hF a ha) (hG b hb)

/-- Sums of shift polynomials with support in `Σ⁺` have support in `Σ⁺`. -/
theorem NonnegSupport.add {F G : ShiftPoly m} (hF : NonnegSupport F) (hG : NonnegSupport G) :
    NonnegSupport (F + G) := by
  classical
  intro g hg
  rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
  · exact hF g h
  · exact hG g h

/-- Integer multiples of shift polynomials with support in `Σ⁺` have support in `Σ⁺`. -/
theorem NonnegSupport.zsmul {F : ShiftPoly m} (hF : NonnegSupport F) (k : ℤ) :
    NonnegSupport (k • F) := by
  intro g hg
  exact hF g (Finsupp.support_smul hg)

/-- `1 = S^0` has support in `Σ⁺`. -/
theorem nonnegSupport_one : NonnegSupport (1 : ShiftPoly m) := by
  intro g hg
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hg
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]
  rfl

end ShiftPoly

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- **The value `F(p) = ∑_g F_g p^{ρ(g)} ∈ ℤ/N_nℤ`** of a shift polynomial
(write-up: `def:shiftpol`). -/
noncomputable def shiftValue (p : ℕ) (F : ShiftPoly S.m) : ZMod (p ^ n - 1) :=
  F.coeff.sum fun g c => (c : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (S.ρ g).val

/-- **The lift `A^* = ∑_a A_a S^{a^*}`** of `A ∈ ℛ_n` (write-up: `def:shiftpol`). -/
noncomputable def liftPoly (A : CyclicPoly n) : ShiftPoly S.m :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain S.centredLift A.coeff)

/-- `(c S^g)(p) = c p^{ρ(g)}` (write-up: `def:shiftpol`). -/
theorem shiftValue_single (p : ℕ) (g : Strip S.m) (c : ℤ) :
    S.shiftValue p (AddMonoidAlgebra.single g c) =
      (c : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (S.ρ g).val := by
  simp [shiftValue, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- `0(p) = 0`. -/
theorem shiftValue_zero (p : ℕ) : S.shiftValue p 0 = 0 := by
  simp [shiftValue]

/-- `F ↦ F(p)` is additive (write-up: after `def:shiftpol`). -/
theorem shiftValue_add (p : ℕ) (F G : ShiftPoly S.m) :
    S.shiftValue p (F + G) = S.shiftValue p F + S.shiftValue p G := by
  unfold shiftValue
  rw [AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]

/-- `F ↦ F(p)` is multiplicative (write-up: after `def:shiftpol`; it uses
`p^n ≡ 1 (mod N_n)` and that `ρ` is a homomorphism). -/
theorem shiftValue_mul {p : ℕ} (hp : p.Prime) (F G : ShiftPoly S.m) :
    S.shiftValue p (F * G) = S.shiftValue p F * S.shiftValue p G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, S.shiftValue_zero, zero_mul]
  | add F F' hF hF' => rw [add_mul, shiftValue_add, shiftValue_add, hF, hF', add_mul]
  | single g c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, S.shiftValue_zero, mul_zero]
    | add G G' hG hG' => rw [mul_add, shiftValue_add, shiftValue_add, hG, hG', mul_add]
    | single g' c' =>
      rw [AddMonoidAlgebra.single_mul_single, shiftValue_single, shiftValue_single,
        shiftValue_single, map_add, CyclicPoly.p_pow_val_add hp.pos S.n_pos]
      push_cast
      ring

/-- `1(p) = 1` (write-up: after `def:shiftpol`). -/
theorem shiftValue_one {p : ℕ} (_hp : p.Prime) : S.shiftValue p 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, shiftValue_single, map_zero, ZMod.val_zero, pow_zero,
    Int.cast_one, one_mul]

/-- `F ↦ F(p)` is `ℤ`-linear. -/
theorem shiftValue_zsmul (p : ℕ) (k : ℤ) (F : ShiftPoly S.m) :
    S.shiftValue p (k • F) = (k : ZMod (p ^ n - 1)) * S.shiftValue p F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, shiftValue_zero, mul_zero]
  | add F G hF hG => rw [smul_add, shiftValue_add, shiftValue_add, hF, hG, mul_add]
  | single g c =>
    rw [AddMonoidAlgebra.smul_single, shiftValue_single, shiftValue_single, smul_eq_mul]
    push_cast
    ring

/-- The lift is additive (write-up: after `eq:liftvalue`). -/
theorem liftPoly_add (A A' : CyclicPoly n) :
    S.liftPoly (A + A') = S.liftPoly A + S.liftPoly A' := by
  rw [liftPoly, liftPoly, liftPoly, AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add,
    AddMonoidAlgebra.ofCoeff_add]

/-- The lift of a monomial: `(c X^a)^* = c S^{a^*}`. -/
theorem liftPoly_monomial (a : ZMod n) (c : ℤ) :
    S.liftPoly (CyclicPoly.monomial a c) = AddMonoidAlgebra.single (S.centredLift a) c := by
  rw [liftPoly, CyclicPoly.monomial, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
    AddMonoidAlgebra.ofCoeff_single]

/-- The centred lift is injective (it has the left inverse `ρ`). -/
theorem centredLift_injective : Function.Injective S.centredLift :=
  Function.LeftInverse.injective S.rho_centredLift

/-- The support of `A^*` is `{a^* : a ∈ supp A}`; in particular the first
coordinates of its elements are the integers `[e a]_h`, `a ∈ supp A`
(write-up: after `def:shiftpol`). -/
theorem support_liftPoly (A : CyclicPoly n) :
    (S.liftPoly A).coeff.support = (supp A).image S.centredLift := by
  classical
  rw [liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapDomain_support_of_injective S.centredLift_injective, supp]

/-- **`A^*(p) = A(p)`** (write-up: `eq:liftvalue`). -/
theorem shiftValue_liftPoly (p : ℕ) (A : CyclicPoly n) :
    S.shiftValue p (S.liftPoly A) = evalAtP p n A := by
  rw [shiftValue, liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index_inj S.centredLift_injective, evalAtP]
  simp only [rho_centredLift]

/-- **`‖A^*‖₁ = ‖A‖₁`** (write-up: `eq:liftvalue`). -/
theorem l1Norm_liftPoly (A : CyclicPoly n) :
    ShiftPoly.l1Norm (S.liftPoly A) = l1Norm A := by
  rw [ShiftPoly.l1Norm, liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index_inj S.centredLift_injective, l1Norm]

/-! ### `lem:shiftpol` -/

/-- **Shift polynomials and the cycle** (write-up: `lem:shiftpol`(a)):
`F ρ^* x(z) = ρ^* x(F(p) z)` for all `z ∈ ℤ/N_nℤ`.  Uses `lem:Hstrip`(a) and
`lem:cyclic`(b). -/
theorem act_pullback_rho_toConfig {p : ℕ} (hp : p.Prime) (F : ShiftPoly S.m)
    (z : ZMod (p ^ n - 1)) :
    ShiftPoly.act F (pullback S.ρ (toConfig p n z)) =
      pullback S.ρ (toConfig p n (S.shiftValue p F * z)) := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  let tc : ZMod (p ^ n - 1) →+ (ZMod n → UnitAddCircle) :=
    AddMonoidHom.mk' (toConfig p n) (toConfig_add hp.two_le)
  induction F using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [ShiftPoly.act_zero, shiftValue_zero, zero_mul, toConfig_zero]
    rfl
  | add F G hF hG =>
    rw [ShiftPoly.act_add, hF, hG, shiftValue_add, add_mul, toConfig_add hp.two_le]
    rfl
  | single g c =>
    rw [ShiftPoly.act_single, shiftValue_single, shift_pullback_rho, ← toConfig_pow_mul hp.two_le,
      mul_assoc]
    have h := map_zsmul tc c ((p : ZMod (p ^ n - 1)) ^ (S.ρ g).val * z)
    simp only [tc, AddMonoidHom.mk'_apply, zsmul_eq_mul] at h
    rw [h]
    rfl

/-- **Shift polynomials vanishing on `𝐇`** (write-up: `lem:shiftpol`(b)): if `F x = 0` for all
`x ∈ 𝐇`, then `F(p) = 0`.  Uses `lem:Hstrip`(a) and `lem:cyclic`(a). -/
theorem shiftValue_eq_zero_of_act_eq_zero {p : ℕ} (hp : p.Prime) {F : ShiftPoly S.m}
    (hF : ∀ x ∈ S.configs p, ShiftPoly.act F x = 0) : S.shiftValue p F = 0 := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hx := S.pullback_rho_mem_configs p (toConfig_mem_configurations hp.two_le (1 : ZMod (p ^ n - 1)))
  have h := hF _ hx
  rw [S.act_pullback_rho_toConfig hp, mul_one] at h
  have h0 : pullback S.ρ (toConfig p n (S.shiftValue p F)) = pullback S.ρ (toConfig p n 0) := by
    rw [h, toConfig_zero]
    rfl
  exact toConfig_injective hp.two_le (S.pullback_rho_injective h0)

end StripDatum

end DembowskiOstrom
