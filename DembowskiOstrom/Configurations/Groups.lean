module

public import DembowskiOstrom.Basic.Configurations
public import DembowskiOstrom.Configurations.FracBasic
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section

/-!
# Groups of configurations, shifts and pullbacks

Write-up: `digits.tex`, Section "Configurations" (`sec:configurations`):
the remarks after `def:configuration` (shifts), `lem:Hgroup`, `lem:pullback`.
The definitions `configurations p σ` (`H_{G,σ}`), `shift a` (`S^a`) and
`pullback π` (`π^*`) are in `Basic/Configurations`.

Throughout, `G` is an arbitrary (possibly infinite) abelian group: the strip
chapter applies these results to `Σ = ℤ × ℤ/mℤ`.  The write-up's standing
assumption "`p` is an odd prime" is replaced by the hypotheses that the
individual proofs need (often none).
-/

namespace DembowskiOstrom

section Shift

variable {G : Type*} [AddCommGroup G]

/-- **Composition of shifts** (write-up: remark after `def:configuration`,
digits.tex): `S^a S^b = S^{a+b}`. -/
theorem shift_shift {α : Type*} (a b : G) (x : G → α) :
    shift a (shift b x) = shift (a + b) x := by
  funext g
  simp [shift, add_assoc]

/-- `S^0` is the identity. -/
theorem shift_zero {α : Type*} (x : G → α) : shift (0 : G) x = x := by
  funext g
  simp [shift]

/-- Shifts are additive on `M^G` (`M` any additive group). -/
theorem shift_add {M : Type*} [AddCommGroup M] (a : G) (x y : G → M) :
    shift a (x + y) = shift a x + shift a y :=
  rfl

/-- Shifts commute with negation on `M^G`. -/
theorem shift_neg {M : Type*} [AddCommGroup M] (a : G) (x : G → M) :
    shift a (-x) = -shift a x :=
  rfl

/-- Shifts commute with integer multiples on `M^G`. -/
theorem shift_zsmul {M : Type*} [AddCommGroup M] (a : G) (c : ℤ) (x : G → M) :
    shift a (c • x) = c • shift a x :=
  rfl

/-- The circulant `∑_a c_a S^a` is the sum of the shifted families
(write-up: notation `∑ c_a S^a`, overview.tex / lifting.tex). -/
theorem circulant_eq_sum_shift [Fintype G] {M : Type*} [AddCommGroup M] (c : G → ℤ)
    (x : G → M) : circulant c x = ∑ a, c a • shift a x := by
  funext g
  simp [circulant, shift, Finset.sum_apply]

end Shift

section Hgroup

variable {G : Type*} [AddCommGroup G]

/-- Membership in `H_{G,σ}` (write-up: `def:configuration`, digits.tex). -/
theorem mem_configurations_iff {p : ℕ} {σ : G} {x : G → UnitAddCircle} :
    x ∈ configurations p σ ↔ ∀ g, p • x g = x (g + σ) :=
  Iff.rfl

/-- **Iterating the configuration relation** (write-up: proof of `lem:Hgroup`(b),
digits.tex): `p^k x_g = x_{g + kσ}`. -/
theorem pow_nsmul_apply_of_mem_configurations {p : ℕ} {σ : G} {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) (g : G) (k : ℕ) : p ^ k • x g = x (g + k • σ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_smul, ih, hx (g + k • σ), succ_nsmul, add_assoc]

/-- **`H_{G,σ}` is closed** (write-up: `lem:Hgroup`(a), digits.tex).
`H_{G,σ}` is a closed subgroup of the compact group `(ℝ/ℤ)^G` (product topology);
the subgroup structure is built into `configurations`.  Used in strip.tex. -/
theorem isClosed_configurations (p : ℕ) (σ : G) :
    IsClosed (configurations p σ : Set (G → UnitAddCircle)) := by
  have : (configurations p σ : Set (G → UnitAddCircle)) =
      ⋂ g : G, {x | p • x g = x (g + σ)} := by
    ext x
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun g ↦
    isClosed_eq ((continuous_apply g).nsmul p) (continuous_apply (g + σ))

/-- **Shifts preserve configurations** (write-up: `lem:Hgroup`(a),
digits.tex): `S^a H_{G,σ} ⊆ H_{G,σ}`.  Used in lifting.tex and strip.tex. -/
theorem shift_mem_configurations {p : ℕ} {σ : G} {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) (a : G) : shift a x ∈ configurations p σ := by
  intro g
  show p • x (g + a) = x (g + σ + a)
  rw [hx (g + a), add_right_comm]

/-- **`S^σ x = p x` on configurations** (write-up: `lem:Hgroup`(a),
digits.tex).  Used in lifting.tex and strip.tex. -/
theorem shift_eq_nsmul_of_mem_configurations {p : ℕ} {σ : G} {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) : shift σ x = p • x := by
  funext g
  exact (hx g).symm

/-- **Integral circulants preserve configurations** (write-up: consequence of
`lem:Hgroup`(a) stated in lifting.tex, Section "The general form of the lifting
theorem"): `∑_a c_a S^a` maps `H_{G,σ}` into itself. -/
theorem circulant_mem_configurations [Fintype G] {p : ℕ} {σ : G} (c : G → ℤ)
    {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) :
    circulant c x ∈ configurations p σ := by
  rw [circulant_eq_sum_shift]
  exact AddSubgroup.sum_mem _ fun a _ =>
    AddSubgroup.zsmul_mem _ (shift_mem_configurations hx a) _

/-- **Torsion of configurations** (write-up: `lem:Hgroup`(b), first assertion,
digits.tex).  If `r σ = 0` (e.g. `r` is the order of `σ`), then `(p^r - 1) x = 0` for
every configuration `x`.  (The write-up takes `r` to be the order of `σ`; any `r` with
`r σ = 0` works.  The subtraction is in `ℕ`; for `p = 0` both sides are trivial.) -/
theorem nsmul_eq_zero_of_mem_configurations {p r : ℕ} {σ : G} (hr : r • σ = 0)
    {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) : (p ^ r - 1) • x = 0 := by
  funext g
  simp only [Pi.smul_apply, Pi.zero_apply]
  have h1 : p ^ r • x g = x g := by
    rw [pow_nsmul_apply_of_mem_configurations hx, hr, add_zero]
  rcases Nat.eq_zero_or_pos (p ^ r) with h0 | h0
  · rw [h0]
    simp
  · have h2 : (p ^ r - 1) • x g + x g = p ^ r • x g := by
      rw [← succ_nsmul, Nat.sub_add_cancel h0]
    rw [h1] at h2
    exact add_eq_right.mp h2

/-- **Torsion of `ℝ/ℤ`** (write-up: step in proof of `lem:Hgroup`(b): "`ℝ/ℤ` contains
exactly `m` elements `ξ` with `m ξ = 0`", applied with `m = p^r - 1`). -/
theorem card_torsion_unitAddCircle {m : ℕ} (hm : 0 < m) :
    Nat.card {ξ : UnitAddCircle // m • ξ = 0} = m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let f : Fin m → {ξ : UnitAddCircle // m • ξ = 0} := fun k ↦
    ⟨((((k : ℕ) : ℝ) / (m : ℝ) * 1 : ℝ) : UnitAddCircle),
      (AddCircle.nsmul_eq_zero_iff hm).mpr ⟨k, k.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg (fun ξ : {ξ : UnitAddCircle // m • ξ = 0} ↦ frac ξ.1) hab
      have ha : ((a : ℕ) : ℝ) / m * 1 < 1 := by
        rw [mul_one, div_lt_one hm']
        exact_mod_cast a.2
      have hb : ((b : ℕ) : ℝ) / m * 1 < 1 := by
        rw [mul_one, div_lt_one hm']
        exact_mod_cast b.2
      simp only [f] at h
      rw [frac_coe, frac_coe, Int.fract_eq_self.mpr ⟨by positivity, ha⟩,
        Int.fract_eq_self.mpr ⟨by positivity, hb⟩, mul_one, mul_one,
        div_left_inj₀ hm'.ne'] at h
      exact Fin.ext (by exact_mod_cast h)
    · rintro ⟨ξ, hξ⟩
      obtain ⟨k, hk, rfl⟩ := (AddCircle.nsmul_eq_zero_iff hm).mp hξ
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Natural representatives in a coset of `⟨σ⟩`** (write-up: proof of `lem:Hgroup`(b):
"every element of `G` has an expression `ρ + kσ` with `ρ ∈ R`, `0 ≤ k`"), with the
representative `ρ = out(g + ⟨σ⟩)`. -/
theorem exists_nat_eq_out_add [Finite G] (σ : G) (g : G) :
    ∃ k : ℕ, g = (QuotientAddGroup.mk g : G ⧸ AddSubgroup.zmultiples σ).out + k • σ := by
  have h : -(QuotientAddGroup.mk g : G ⧸ AddSubgroup.zmultiples σ).out + g ∈
      AddSubgroup.zmultiples σ :=
    QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' _)
  rw [← (isOfFinAddOrder_of_finite σ).mem_multiples_iff_mem_zmultiples,
    AddSubmonoid.mem_multiples_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk]; abel⟩

/-- **`p^k ξ` depends only on `kσ`** (write-up: proof of `lem:Hgroup`(b), "for `k = r - 1`
it reads `p^r ξ = ξ`"): if `(p^r - 1) ξ = 0` for the order `r` of `σ` and `k₁σ = k₂σ`,
then `p^{k₁} ξ = p^{k₂} ξ`. -/
theorem pow_nsmul_eq_of_nsmul_eq {p : ℕ} (hp : 1 ≤ p) {σ : G} {ξ : UnitAddCircle}
    (hξ : (p ^ addOrderOf σ - 1) • ξ = 0) {k₁ k₂ : ℕ} (h : k₁ • σ = k₂ • σ) :
    p ^ k₁ • ξ = p ^ k₂ • ξ := by
  have hr : p ^ addOrderOf σ • ξ = ξ := by
    have h1 : 1 ≤ p ^ addOrderOf σ := Nat.one_le_pow _ _ hp
    have h2 : (p ^ addOrderOf σ - 1) • ξ + ξ = p ^ addOrderOf σ • ξ := by
      rw [← succ_nsmul, Nat.sub_add_cancel h1]
    rw [hξ, zero_add] at h2
    exact h2.symm
  have hrj : ∀ j : ℕ, (p ^ addOrderOf σ) ^ j • ξ = ξ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, ih, hr]
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this h.symm (le_of_not_ge hle)).symm
  have hd : (k₂ - k₁) • σ = 0 := by
    have : k₂ • σ = k₁ • σ + (k₂ - k₁) • σ := by rw [← add_nsmul, Nat.add_sub_cancel' hle]
    rw [h] at this
    exact (add_eq_left.mp this.symm)
  obtain ⟨j, hj⟩ := addOrderOf_dvd_of_nsmul_eq_zero hd
  have hk₂ : k₂ = k₁ + addOrderOf σ * j := by omega
  rw [hk₂, pow_add, pow_mul, mul_smul, hrj]

/-- **Configurations are determined on coset representatives** (write-up: step in proof
of `lem:Hgroup`(b)).  For finite `G`, a configuration is determined by its values on a
set of representatives of `G / ⟨σ⟩`, and these values are arbitrary elements killed by
`p^r - 1`, `r` the order of `σ`; hence `|H_{G,σ}| = (p^r - 1)^{|G/⟨σ⟩|}`. -/
theorem card_configurations_eq_pow_card_quotient [Fintype G] {p : ℕ} (hp : 2 ≤ p)
    (σ : G) :
    Nat.card (configurations p σ) =
      (p ^ addOrderOf σ - 1) ^ Nat.card (G ⧸ AddSubgroup.zmultiples σ) := by
  classical
  set r := addOrderOf σ with hr
  have hp1 : 1 ≤ p := by omega
  have hrpos : 0 < r := addOrderOf_pos σ
  have hT : 0 < p ^ r - 1 := by
    have : 2 ≤ p ^ r := le_trans hp (Nat.le_self_pow hrpos.ne' p)
    omega
  have htors : ∀ x : configurations p σ, (p ^ r - 1) • (x : G → UnitAddCircle) = 0 :=
    fun x ↦ nsmul_eq_zero_of_mem_configurations (addOrderOf_nsmul_eq_zero σ) x.2
  let Q := G ⧸ AddSubgroup.zmultiples σ
  let T := {ξ : UnitAddCircle // (p ^ r - 1) • ξ = 0}
  let Φ : configurations p σ → Q → T := fun x q ↦
    ⟨(x : G → UnitAddCircle) q.out, by
      have := congrFun (htors x) q.out
      simpa using this⟩
  choose k hk using exists_nat_eq_out_add σ
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      funext g
      have h := congrArg Subtype.val (congrFun hxy (QuotientAddGroup.mk g))
      simp only [Φ] at h
      rw [hk g, ← pow_nsmul_apply_of_mem_configurations x.2,
        ← pow_nsmul_apply_of_mem_configurations y.2, h]
    · intro F
      let x : G → UnitAddCircle := fun g ↦ p ^ k g • (F (QuotientAddGroup.mk g)).1
      have hmk : ∀ g, (QuotientAddGroup.mk (g + σ) : Q) = QuotientAddGroup.mk g := by
        intro g
        apply QuotientAddGroup.eq.mpr
        simp
      have hx : x ∈ configurations p σ := by
        intro g
        show p • (p ^ k g • (F (QuotientAddGroup.mk g)).1) =
          p ^ k (g + σ) • (F (QuotientAddGroup.mk (g + σ))).1
        have h1 : k (g + σ) • σ = (k g + 1) • σ := by
          have e1 := hk (g + σ)
          have e2 := hk g
          rw [hmk g] at e1
          have : (QuotientAddGroup.mk g : Q).out + k (g + σ) • σ =
              (QuotientAddGroup.mk g : Q).out + (k g + 1) • σ := by
            rw [← e1, succ_nsmul, ← add_assoc, ← e2]
          exact add_left_cancel this
        rw [hmk g, pow_nsmul_eq_of_nsmul_eq hp1 (F _).2 h1, pow_succ', mul_smul]
      refine ⟨⟨x, hx⟩, ?_⟩
      funext q
      apply Subtype.ext
      simp only [Φ, x, QuotientAddGroup.out_eq']
      have h0 : k q.out • σ = 0 • σ := by
        have e := hk q.out
        rw [QuotientAddGroup.out_eq'] at e
        rw [zero_smul]
        exact (add_eq_left.mp e.symm)
      rw [pow_nsmul_eq_of_nsmul_eq hp1 (F q).2 h0, pow_zero, one_nsmul]
  rw [Nat.card_eq_of_bijective Φ hΦ, Nat.card_fun, card_torsion_unitAddCircle hT]

/-- **Number of configurations** (write-up: `lem:Hgroup`(b), digits.tex).
If `G` is finite and `σ` has order `r`, then `|H_{G,σ}| = (p^r - 1)^{|G|/r}`. -/
theorem card_configurations [Fintype G] {p : ℕ} (hp : 2 ≤ p) (σ : G) :
    Nat.card (configurations p σ) =
      (p ^ addOrderOf σ - 1) ^ (Fintype.card G / addOrderOf σ) := by
  rw [card_configurations_eq_pow_card_quotient hp σ]
  congr 1
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples σ)
  rw [Nat.card_zmultiples, Nat.card_eq_fintype_card] at h
  rw [h, Nat.mul_div_cancel _ (addOrderOf_pos σ)]

/-- **`H_{G,σ}` is finite for finite `G`** (write-up: `lem:Hgroup`(b),
digits.tex).  Used in strip.tex (finiteness of `H_{G_T,σ_T}`). -/
theorem finite_configurations [Finite G] {p : ℕ} (hp : 2 ≤ p) (σ : G) :
    Finite (configurations p σ) := by
  have : Fintype G := Fintype.ofFinite G
  apply Nat.finite_of_card_ne_zero
  rw [card_configurations hp σ]
  apply pow_ne_zero
  have hrpos : 0 < addOrderOf σ := addOrderOf_pos σ
  have : 2 ≤ p ^ addOrderOf σ := le_trans hp (Nat.le_self_pow hrpos.ne' p)
  omega

end Hgroup

section Pullback

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- `π^*` as an additive homomorphism `M^{G'} → M^G` (write-up: `lem:pullback`(a),
digits.tex: "the map `π^*` is a homomorphism of groups"). -/
def pullbackHom {M : Type*} [AddCommGroup M] (π : G →+ G') : (G' → M) →+ (G → M) where
  toFun := pullback π
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `pullbackHom π` is `π^*`. -/
@[simp] theorem pullbackHom_apply {M : Type*} [AddCommGroup M] (π : G →+ G')
    (x : G' → M) : pullbackHom π x = pullback π x :=
  rfl

/-- `π^*` is additive (write-up: `lem:pullback`(a)). -/
theorem pullback_add {M : Type*} [AddCommGroup M] (π : G →+ G') (x y : G' → M) :
    pullback π (x + y) = pullback π x + pullback π y :=
  rfl

/-- **Pullbacks of configurations** (write-up: `lem:pullback`(a),
digits.tex): `π^*` maps `H_{G',π(σ)}` into `H_{G,σ}`.  Used in lifting.tex and
strip.tex. -/
theorem pullback_mem_configurations {p : ℕ} (π : G →+ G') {σ : G}
    {x' : G' → UnitAddCircle} (hx' : x' ∈ configurations p (π σ)) :
    pullback π x' ∈ configurations p σ := by
  intro g
  show p • x' (π g) = x' (π (g + σ))
  rw [hx' (π g), map_add]

/-- **Shifts and pullbacks** (write-up: `lem:pullback`(a), digits.tex):
`S^a π^* = π^* S^{π(a)}`.  Used in lifting.tex and strip.tex. -/
theorem shift_pullback {α : Type*} (π : G →+ G') (a : G) (x' : G' → α) :
    shift a (pullback π x') = pullback π (shift (π a) x') := by
  funext g
  simp [shift, pullback, map_add]

/-- **`π^*` is injective for surjective `π`** (write-up: `lem:pullback`(b),
digits.tex).  Used in strip.tex. -/
theorem pullback_injective {α : Type*} {π : G →+ G'} (hπ : Function.Surjective π) :
    Function.Injective (pullback π : (G' → α) → G → α) := by
  intro x y hxy
  funext g'
  obtain ⟨g, rfl⟩ := hπ g'
  exact congrFun hxy g

/-- **Image of `π^*`** (write-up: `lem:pullback`(b), digits.tex).  For
surjective `π`, `π^*(H_{G',π(σ)})` consists of the configurations `x ∈ H_{G,σ}` that
are constant on the cosets of `ker π`, i.e. `x_{g+b} = x_g` whenever `π b = 0`. -/
theorem image_pullback_configurations (p : ℕ) {π : G →+ G'} (hπ : Function.Surjective π)
    (σ : G) :
    pullback π '' (configurations p (π σ) : Set (G' → UnitAddCircle)) =
      {x | x ∈ configurations p σ ∧ ∀ g b : G, π b = 0 → x (g + b) = x g} := by
  ext x
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨pullback_mem_configurations π hx', fun g b hb ↦ ?_⟩
    simp [pullback, map_add, hb]
  · rintro ⟨hx, hc⟩
    let s := Function.surjInv hπ
    have hs : ∀ g', π (s g') = g' := Function.surjInv_eq hπ
    -- `x` is constant on fibres of `π`
    have hfib : ∀ g₁ g₂ : G, π g₁ = π g₂ → x g₁ = x g₂ := by
      intro g₁ g₂ h
      have := hc g₂ (g₁ - g₂) (by rw [map_sub, h, sub_self])
      rwa [add_sub_cancel] at this
    refine ⟨fun g' ↦ x (s g'), ?_, ?_⟩
    · intro g'
      show p • x (s g') = x (s (g' + π σ))
      rw [hx (s g')]
      apply hfib
      rw [map_add, hs, hs]
    · funext g
      exact hfib _ _ (hs (π g))

/-- **Configurations constant on cosets are pullbacks** (write-up:
`lem:pullback`(b), digits.tex, the direction used in lifting.tex and strip.tex). -/
theorem exists_pullback_eq_of_mem_configurations {p : ℕ} {π : G →+ G'}
    (hπ : Function.Surjective π) {σ : G} {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) (hc : ∀ g b : G, π b = 0 → x (g + b) = x g) :
    ∃ x' ∈ configurations p (π σ), pullback π x' = x := by
  have hmem : x ∈ pullback π '' (configurations p (π σ) : Set (G' → UnitAddCircle)) := by
    rw [image_pullback_configurations p hπ σ]
    exact ⟨hx, hc⟩
  obtain ⟨x', hx', rfl⟩ := hmem
  exact ⟨x', hx', rfl⟩

end Pullback

end DembowskiOstrom
