module

public import Mathlib.Data.Nat.Factorization.Basic
public import DembowskiOstrom.Basic.Configurations
public import DembowskiOstrom.Strip.Datum
public import DembowskiOstrom.Configurations.Groups

@[expose] public section

/-!
# Configurations on the strip

Write-up: `strip.tex`, Section "The strip" (`sec:strip`), paragraph "Configurations on the
strip" and `lem:Hstrip`.

* `S.configs p` is `𝐇 = H_{Σ,σ}`; `S.periodicConfigs p T` is `𝐇_T` (period `T` in the first
  coordinate); `S.torsionConfigs p M` is `𝐇[M] = {x ∈ 𝐇 : M x = 0}`.
* `S.πT T : Σ →+ G_T = ℤ/Tℤ × ℤ/mℤ` reduces the first coordinate modulo `T`, and
  `S.σT T = π_T(σ)`.
* `H_n = H_{ℤ/nℤ, 1}` is `configurations p (1 : ZMod n)`, and `ρ^*` is `pullback S.ρ`.

Proofs use `lem:pullback`, `lem:Hgroup` (digits.tex).
-/

namespace DembowskiOstrom

namespace Strip

/-- The subgroup of families `x ∈ (ℝ/ℤ)^G` with `S^a x = x`. -/
def shiftInvariant {G : Type*} [AddCommGroup G] (a : G) : AddSubgroup (G → UnitAddCircle) where
  carrier := {x | shift a x = x}
  add_mem' {x y} hx hy := by
    have hx' : shift a x = x := hx
    have hy' : shift a y = y := hy
    show shift a (x + y) = x + y
    rw [show shift a (x + y) = shift a x + shift a y from rfl, hx', hy']
  zero_mem' := rfl
  neg_mem' {x} hx := by
    have hx' : shift a x = x := hx
    show shift a (-x) = -x
    rw [show shift a (-x) = -shift a x from rfl, hx']

/-- The subgroup of families `x ∈ (ℝ/ℤ)^G` with `M x = 0`. -/
def torsion {G : Type*} (M : ℕ) : AddSubgroup (G → UnitAddCircle) where
  carrier := {x | M • x = 0}
  add_mem' {x y} hx hy := by
    have hx' : M • x = 0 := hx
    have hy' : M • y = 0 := hy
    show M • (x + y) = 0
    rw [smul_add, hx', hy', add_zero]
  zero_mem' := smul_zero M
  neg_mem' {x} hx := by
    have hx' : M • x = 0 := hx
    show M • (-x) = 0
    rw [smul_neg, hx', neg_zero]

/-- The pullback `π^*` as an additive homomorphism `(ℝ/ℤ)^{G'} → (ℝ/ℤ)^G`
(write-up: `lem:pullback`(a)). -/
def pullbackHom {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (π : G →+ G') :
    (G' → UnitAddCircle) →+ (G → UnitAddCircle) where
  toFun := pullback π
  map_zero' := rfl
  map_add' _ _ := rfl

/-- If `S^t x = x`, then `x_{g + k t} = x_g` for all integers `k` (write-up: used in the
proof of `lem:Hstrip`(b), (c)). -/
theorem apply_add_zsmul_of_shift_eq {G α : Type*} [AddCommGroup G] {t : G} {x : G → α}
    (hx : shift t x = x) (g : G) (k : ℤ) : x (g + k • t) = x g := by
  have h1 : ∀ y, x (y + t) = x y := fun y => congrFun hx y
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_zsmul, one_zsmul, ← add_assoc, h1, ih]
  | pred k ih =>
    have h2 : g + (-(k : ℤ) - 1) • t + t = g + (-(k : ℤ)) • t := by
      rw [sub_zsmul, one_zsmul]; abel
    rw [← h1, h2, ih]

/-- A shift `S^a` kills only `0` (it is a bijection of `(ℝ/ℤ)^G`). -/
theorem shift_eq_zero_iff {G : Type*} [AddCommGroup G] (a : G) (x : G → UnitAddCircle) :
    shift a x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext g
    have := congrFun h (g - a)
    simpa [shift] using this
  · rintro rfl
    rfl

end Strip

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- `𝐇 = H_{Σ,σ}`, the group of `p`-configurations on the strip (write-up: `sec:strip`). -/
abbrev configs (p : ℕ) : AddSubgroup (Strip S.m → UnitAddCircle) := configurations p S.σ

/-- `𝐇_T = {x ∈ 𝐇 : S^{(T,0)} x = x}`, the configurations of period `T`
(write-up: `sec:strip`). -/
def periodicConfigs (p T : ℕ) : AddSubgroup (Strip S.m → UnitAddCircle) :=
  S.configs p ⊓ Strip.shiftInvariant (((T : ℤ), (0 : ZMod S.m)) : Strip S.m)

/-- `𝐇[M] = {x ∈ 𝐇 : M x = 0}` (write-up: `sec:strip`). -/
def torsionConfigs (p M : ℕ) : AddSubgroup (Strip S.m → UnitAddCircle) :=
  S.configs p ⊓ Strip.torsion M

/-- `π_T : Σ → G_T = ℤ/Tℤ × ℤ/mℤ`, reduction of the first coordinate modulo `T`
(write-up: `sec:strip`). -/
def πT (T : ℕ) : Strip S.m →+ ZMod T × ZMod S.m :=
  (Int.castAddHom (ZMod T)).prodMap (AddMonoidHom.id (ZMod S.m))

/-- `σ_T = π_T(σ)` (write-up: `sec:strip`). -/
def σT (T : ℕ) : ZMod T × ZMod S.m := S.πT T S.σ

theorem mem_periodicConfigs_iff {p T : ℕ} {x : Strip S.m → UnitAddCircle} :
    x ∈ S.periodicConfigs p T ↔
      x ∈ S.configs p ∧ shift (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) x = x :=
  Iff.rfl

theorem mem_torsionConfigs_iff {p M : ℕ} {x : Strip S.m → UnitAddCircle} :
    x ∈ S.torsionConfigs p M ↔ x ∈ S.configs p ∧ M • x = 0 :=
  Iff.rfl

/-- `π_T` is surjective (write-up: `lem:Hstrip`(b)). -/
theorem πT_surjective (T : ℕ) : Function.Surjective (S.πT T) := by
  rintro ⟨a, b⟩
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨(u, b), rfl⟩

/-! ### `lem:Hstrip` -/

/-- **`ρ^*` maps `H_n` into `𝐇`** (write-up: `lem:Hstrip`(a)). -/
theorem pullback_rho_mem_configs (p : ℕ) {x : ZMod n → UnitAddCircle}
    (hx : x ∈ configurations p (1 : ZMod n)) : pullback S.ρ x ∈ S.configs p :=
  pullback_mem_configurations S.ρ (by rw [S.rho_sigma]; exact hx)

/-- **`ρ^*` is injective** (write-up: `lem:Hstrip`(a)). -/
theorem pullback_rho_injective :
    Function.Injective (pullback S.ρ : (ZMod n → UnitAddCircle) → Strip S.m → UnitAddCircle) :=
  pullback_injective S.rho_surjective

/-- **`S^g ρ^* = ρ^* S^{ρ(g)}`** (write-up: `lem:Hstrip`(a)). -/
theorem shift_pullback_rho (g : Strip S.m) (x : ZMod n → UnitAddCircle) :
    shift g (pullback S.ρ x) = pullback S.ρ (shift (S.ρ g) x) := by
  funext g'
  simp [shift, pullback, map_add]

/-- **`π_T^*` maps `H_{G_T,σ_T}` into `𝐇_T`** (write-up: `lem:Hstrip`(b)). -/
theorem pullback_piT_mem_periodicConfigs (p T : ℕ) {x : ZMod T × ZMod S.m → UnitAddCircle}
    (hx : x ∈ configurations p (S.σT T)) : pullback (S.πT T) x ∈ S.periodicConfigs p T := by
  refine (S.mem_periodicConfigs_iff).2 ⟨pullback_mem_configurations (S.πT T) hx, ?_⟩
  rw [shift_pullback]
  have : S.πT T (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) = 0 := by
    simp [πT]
  rw [this, shift_zero]

/-- **`π_T^*` is injective** (write-up: `lem:Hstrip`(b)). -/
theorem pullback_piT_injective (T : ℕ) :
    Function.Injective
      (pullback (S.πT T) : (ZMod T × ZMod S.m → UnitAddCircle) → Strip S.m → UnitAddCircle) :=
  pullback_injective (S.πT_surjective T)

/-- **`π_T^*` maps `H_{G_T,σ_T}` onto `𝐇_T`** (write-up: `lem:Hstrip`(b)). -/
theorem exists_pullback_piT_eq (p T : ℕ) {x : Strip S.m → UnitAddCircle}
    (hx : x ∈ S.periodicConfigs p T) :
    ∃ x' ∈ configurations p (S.σT T), pullback (S.πT T) x' = x := by
  obtain ⟨hx1, hx2⟩ := (S.mem_periodicConfigs_iff).1 hx
  refine exists_pullback_eq_of_mem_configurations (S.πT_surjective T) hx1 ?_
  intro g b hb
  have h1 : ((b.1 : ZMod T)) = 0 ∧ b.2 = 0 := by
    simpa [πT, Prod.ext_iff] using hb
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b.1 T).1 h1.1
  have hb' : b = k • (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) := by
    ext
    · simp [hk, mul_comm]
    · simp [h1.2]
  rw [hb']
  exact Strip.apply_add_zsmul_of_shift_eq hx2 g k

/-- **`S^g π_T^* = π_T^* S^{π_T(g)}`** (write-up: `lem:Hstrip`(b)). -/
theorem shift_pullback_piT (T : ℕ) (g : Strip S.m) (x : ZMod T × ZMod S.m → UnitAddCircle) :
    shift g (pullback (S.πT T) x) = pullback (S.πT T) (shift (S.πT T g) x) := by
  funext g'
  simp [shift, pullback, map_add]

/-- **`𝐇_T` is finite** (write-up: `lem:Hstrip`(b), via `lem:Hgroup`(b)). -/
theorem finite_periodicConfigs {p : ℕ} (hp : p.Prime) {T : ℕ} (hT : 1 ≤ T) :
    Finite (S.periodicConfigs p T) := by
  have : NeZero T := ⟨by omega⟩
  have := finite_configurations (G := ZMod T × ZMod S.m) hp.two_le (S.σT T)
  let f : configurations p (S.σT T) → S.periodicConfigs p T := fun x =>
    ⟨pullback (S.πT T) x.1, S.pullback_piT_mem_periodicConfigs p T x.2⟩
  refine Finite.of_surjective f ?_
  rintro ⟨x, hx⟩
  obtain ⟨x', hx', rfl⟩ := S.exists_pullback_piT_eq p T hx
  exact ⟨⟨x', hx'⟩, rfl⟩

/-- **`|H_{G_T,σ_T}| = |𝐇_T|`** (write-up: consequence of `lem:Hstrip`(b)). -/
theorem card_configurations_σT (p T : ℕ) :
    Nat.card (configurations p (S.σT T)) = Nat.card (S.periodicConfigs p T) := by
  let f : configurations p (S.σT T) → S.periodicConfigs p T := fun x =>
    ⟨pullback (S.πT T) x.1, S.pullback_piT_mem_periodicConfigs p T x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact S.pullback_piT_injective T (congrArg Subtype.val hxy)
    · rintro ⟨x, hx⟩
      obtain ⟨x', hx', rfl⟩ := S.exists_pullback_piT_eq p T hx
      exact ⟨⟨x', hx'⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

/-- **`S^{(em,0)} x = p^m x`** on `𝐇` (write-up: `lem:Hstrip`(c)). -/
theorem shift_em_eq_pow_smul (p : ℕ) {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p) :
    shift ((((S.e * S.m : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m) x = (p ^ S.m) • x := by
  have hσ : ((((S.e * S.m : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m) = S.m • S.σ := by
    ext
    · simp [σ, mul_comm]
    · simp [σ]
  rw [hσ]
  funext g
  exact (pow_nsmul_apply_of_mem_configurations hx g S.m).symm

/-- **`𝐇_T ⊆ 𝐇[p^{mT} - 1]`** (write-up: `lem:Hstrip`(c)). -/
theorem periodicConfigs_le_torsionConfigs (p T : ℕ) :
    S.periodicConfigs p T ≤ S.torsionConfigs p (p ^ (S.m * T) - 1) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := (S.mem_periodicConfigs_iff).1 hx
  refine (S.mem_torsionConfigs_iff).2 ⟨hx1, ?_⟩
  have hfix : p ^ (S.m * T) • x = x := by
    funext g
    rw [Pi.smul_apply, pow_nsmul_apply_of_mem_configurations hx1 g (S.m * T)]
    have : (S.m * T) • S.σ =
        ((S.e * S.m : ℕ) : ℤ) • (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) := by
      ext
      · simp [σ]
        ring
      · simp [σ]
    rw [this]
    exact Strip.apply_add_zsmul_of_shift_eq hx2 g _
  rcases Nat.eq_zero_or_pos (p ^ (S.m * T)) with h0 | h0
  · rw [h0]
    simp
  · have : (p ^ (S.m * T) - 1) • x + x = x := by
      rw [← succ_nsmul, Nat.sub_add_cancel h0, hfix]
    exact add_eq_right.mp this

/-- **`𝐇[M] ≅ (ℤ/Mℤ)^{em}`** for `M ≥ 1` prime to `p` (write-up: `lem:Hstrip`(d)).  The
isomorphism is `x ↦ (x_ϱ)_{ϱ ∈ R}`, where `R = S.Rep` has `e m` elements; in particular
`𝐇[M]` is finite. -/
theorem nonempty_torsionConfigs_addEquiv {p : ℕ} (_hp : p.Prime) {M : ℕ} (hM : 1 ≤ M)
    (hMp : Nat.Coprime M p) :
    Nonempty (S.torsionConfigs p M ≃+ (S.Rep → ZMod M)) := by
  have : NeZero M := ⟨by omega⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime p hMp.symm
  have hu : ((u : ZMod M)) = (p : ZMod M) := ZMod.coe_unitOfCoprime p hMp.symm
  -- families in `ZMod M` satisfying the configuration relation: `y_{g + kσ} = p^k y_g`
  have key : ∀ y : Strip S.m → ZMod M, (∀ g, y (g + S.σ) = (p : ZMod M) * y g) →
      ∀ g (k : ℤ), y (g + k • S.σ) = ((u ^ k : (ZMod M)ˣ) : ZMod M) * y g := by
    intro y hy g k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_zsmul, one_zsmul, ← add_assoc, hy, ih, zpow_add_one, Units.val_mul, hu]
      ring
    | pred k ih =>
      have h1 : g + (-(k : ℤ) - 1) • S.σ + S.σ = g + (-(k : ℤ)) • S.σ := by
        rw [sub_zsmul, one_zsmul]; abel
      have h2 := hy (g + (-(k : ℤ) - 1) • S.σ)
      rw [h1, ih, ← hu] at h2
      have h3 : y (g + (-(k : ℤ) - 1) • S.σ) =
          ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u ^ (-(k : ℤ))) : (ZMod M)ˣ) * y g) := by
        rw [h2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [h3, ← mul_assoc, ← Units.val_mul, zpow_sub_one, mul_comm u⁻¹]
  -- the inverse isomorphism `f ↦ (toAddCircle (p^q f_ϱ))_{ϱ + qσ}`
  let Ψ : (S.Rep → ZMod M) →+ (Strip S.m → UnitAddCircle) :=
    { toFun := fun f g => ZMod.toAddCircle (((u ^ S.quot g : (ZMod M)ˣ) : ZMod M) * f (S.rep g))
      map_zero' := by funext g; simp
      map_add' := fun f f' => by funext g; simp [mul_add] }
  have hΨ : ∀ f g, Ψ f g =
      ZMod.toAddCircle (((u ^ S.quot g : (ZMod M)ˣ) : ZMod M) * f (S.rep g)) := fun _ _ => rfl
  have hrepσ : ∀ g, S.rep (g + S.σ) = S.rep g ∧ S.quot (g + S.σ) = S.quot g + 1 := fun g =>
    S.rep_eq_and_quot_eq (by rw [add_zsmul, one_zsmul, ← add_assoc, S.repEmb_rep_add_quot_smul])
  have hrep0 : ∀ ϱ, S.rep (S.repEmb ϱ) = ϱ ∧ S.quot (S.repEmb ϱ) = 0 := fun ϱ =>
    S.rep_eq_and_quot_eq (by simp)
  have hmem : ∀ f, Ψ f ∈ S.torsionConfigs p M := by
    intro f
    refine (S.mem_torsionConfigs_iff).2 ⟨fun g => ?_, ?_⟩
    · rw [hΨ, hΨ, (hrepσ g).1, (hrepσ g).2, ← map_nsmul, nsmul_eq_mul, zpow_add_one,
        Units.val_mul, hu]
      congr 1
      ring
    · funext g
      rw [Pi.smul_apply, hΨ, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
      rfl
  let Ψ' : (S.Rep → ZMod M) →+ S.torsionConfigs p M := Ψ.codRestrict _ hmem
  have hinj : Function.Injective Ψ' := by
    intro f f' hff'
    have h := congrArg Subtype.val hff'
    funext ϱ
    have := congrFun h (S.repEmb ϱ)
    change Ψ f (S.repEmb ϱ) = Ψ f' (S.repEmb ϱ) at this
    rw [hΨ, hΨ, (hrep0 ϱ).1, (hrep0 ϱ).2, zpow_zero, Units.val_one, one_mul, one_mul] at this
    exact ZMod.toAddCircle_injective M this
  have hsurj : Function.Surjective Ψ' := by
    rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := (S.mem_torsionConfigs_iff).1 hx
    have hy : ∀ g, ∃ j : ZMod M, ZMod.toAddCircle j = x g := by
      intro g
      have hg : M • x g = 0 := congrFun hx2 g
      obtain ⟨k, -, hk⟩ := (AddCircle.nsmul_eq_zero_iff (by omega : 0 < M)).1 hg
      refine ⟨(k : ZMod M), ?_⟩
      rw [ZMod.toAddCircle_natCast, ← hk, mul_one]
    choose y hy using hy
    have hyσ : ∀ g, y (g + S.σ) = (p : ZMod M) * y g := by
      intro g
      apply ZMod.toAddCircle_injective M
      rw [hy, ← hx1 g, ← hy g, ← map_nsmul, nsmul_eq_mul]
    refine ⟨fun ϱ => y (S.repEmb ϱ), ?_⟩
    apply Subtype.ext
    funext g
    show ZMod.toAddCircle (((u ^ S.quot g : (ZMod M)ˣ) : ZMod M) * y (S.repEmb (S.rep g))) = x g
    rw [← key y hyσ, S.repEmb_rep_add_quot_smul, hy]
  exact ⟨(AddEquiv.ofBijective Ψ' ⟨hinj, hsurj⟩).symm⟩

/-- **`𝐇[M]` is shift invariant** (write-up: `lem:Hstrip`(d)). -/
theorem shift_mem_torsionConfigs {p M : ℕ} {x : Strip S.m → UnitAddCircle}
    (hx : x ∈ S.torsionConfigs p M) (g : Strip S.m) : shift g x ∈ S.torsionConfigs p M := by
  obtain ⟨hx1, hx2⟩ := (S.mem_torsionConfigs_iff).1 hx
  refine (S.mem_torsionConfigs_iff).2 ⟨shift_mem_configurations hx1 g, ?_⟩
  funext g'
  exact congrFun hx2 (g' + g)

/-- **`{x ∈ 𝐇 : c x = 0} = 𝐇[c']`** (write-up: `lem:Hstrip`(e)), where
`c' = |c| / p^{v_p(c)}` is the largest positive divisor of `c` prime to `p`. -/
theorem zsmul_eq_zero_iff {p : ℕ} (_hp : p.Prime) {c : ℤ} (_hc : c ≠ 0)
    {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p) :
    c • x = 0 ↔ (c.natAbs / p ^ c.natAbs.factorization p) • x = 0 := by
  have hN : p ^ c.natAbs.factorization p * (c.natAbs / p ^ c.natAbs.factorization p) =
      c.natAbs := Nat.ordProj_mul_ordCompl_eq_self c.natAbs p
  have hc' : c • x = 0 ↔ c.natAbs • x = 0 := by
    rcases Int.natAbs_eq c with h | h
    · conv_lhs => rw [h]
      rw [natCast_zsmul]
    · conv_lhs => rw [h]
      rw [neg_zsmul, natCast_zsmul, neg_eq_zero]
  have hy : (c.natAbs / p ^ c.natAbs.factorization p) • x ∈ S.configs p :=
    AddSubgroup.nsmul_mem _ hx _
  have hshift : p ^ c.natAbs.factorization p • ((c.natAbs / p ^ c.natAbs.factorization p) • x) =
      shift (c.natAbs.factorization p • S.σ) ((c.natAbs / p ^ c.natAbs.factorization p) • x) := by
    funext g
    exact pow_nsmul_apply_of_mem_configurations hy g _
  rw [hc']
  conv_lhs => rw [← hN]
  rw [mul_smul, hshift, Strip.shift_eq_zero_iff]

end StripDatum

end DembowskiOstrom
