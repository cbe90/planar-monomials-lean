module

public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Strip.ShiftPoly

@[expose] public section

/-!
# DO triples and the group associated with a relation

Write-up: `strip.tex`, Section "The group associated with a relation" (`sec:groupU`):
`def:DOtriple`, `lem:DOtriples`, `def:groupU`, equations `eq:Uelement`, `eq:Uinvariant`.

Formalisation notes.

* A DO triple `(n', w, Q)` with `Q = X^b + X^{b'}` is stored as the data
  `⟨n', w, b, b'⟩ : DOTriple m n`; `τ.Q` is `X^b + X^{b'}`.  The properties (T1), (T2) and
  `0 < n' ∣ n` are the `Prop`-structure `S.IsDOTriple p d τ`.  Condition (T1) is stated as
  `d ↦ p^b + p^{b'}` in `ℤ/N_{n'}ℤ`, which is equivalent because `N_{n'} ∣ N_n`.
* A finite set of DO triples is a `Finset (DOTriple S.m n)` together with the hypothesis
  `∀ τ ∈ 𝒯, S.IsDOTriple p d τ`.
* `S.groupU p A B 𝒯` is `𝐔` (an additive subgroup of pairs of families, as in
  `IsLiftingDatum`); it does not use the properties (T1), (T2).
* The radius `S.radius A B 𝒯` is the exact maximum of the write-up.  The results of the
  following sections take an arbitrary `W` with `S.radius A B 𝒯 ≤ W`; they are monotone in
  `W`, so this is equivalent and more convenient (`thm:criterion` gives only an upper bound,
  and so does smallradical.tex).
-/

namespace DembowskiOstrom

open CyclicPoly

/-- The data `(n', w, b, b')` of a DO triple `(n', w, X^b + X^{b'})`
(write-up: `def:DOtriple`). -/
structure DOTriple (m n : ℕ) where
  /-- The divisor `n'` of `n`. -/
  n' : ℕ
  /-- The element `w` of the strip. -/
  w : Strip m
  /-- The first exponent `b` of `Q = X^b + X^{b'}`. -/
  b : ZMod n
  /-- The second exponent `b'` of `Q = X^b + X^{b'}`. -/
  b' : ZMod n
deriving DecidableEq

/-- The element `Q = X^b + X^{b'}` of `ℛ_n` of a DO triple (write-up: `def:DOtriple`). -/
noncomputable def DOTriple.Q {m n : ℕ} (τ : DOTriple m n) : CyclicPoly n :=
  CyclicPoly.monomial τ.b 1 + CyclicPoly.monomial τ.b' 1

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- **DO triple** for `d` (write-up: `def:DOtriple`): `n'` is a positive divisor of `n`,
(T1) the images of `d` and `p^b + p^{b'}` in `ℤ/N_{n'}ℤ` agree, and
(T2) `κ(i + n') - κ(i) ∈ ℤ w` for all `i ∈ ℤ/nℤ`. -/
structure IsDOTriple (p : ℕ) (d : ZMod (p ^ n - 1)) (τ : DOTriple S.m n) : Prop where
  pos : 0 < τ.n'
  dvd : τ.n' ∣ n
  /-- (T1) -/
  T1 : reduceExponent p n τ.n' d =
    (p : ZMod (p ^ τ.n' - 1)) ^ τ.b.val + (p : ZMod (p ^ τ.n' - 1)) ^ τ.b'.val
  /-- (T2) -/
  T2 : ∀ i : ZMod n, ∃ k : ℤ, S.chart (i + (τ.n' : ZMod n)) - S.chart i = k • τ.w

/-- The element `v̂ = h γ v ∈ ℤ/nℤ` for `v ∈ ℤ/mℤ` (write-up: `lem:DOtriples`(b)). -/
def hatEmb (v : ZMod S.m) : ZMod n := (((S.h : ℤ) * S.γ * (v.val : ℤ) : ℤ) : ZMod n)

/-- **DO triples from divisors of `m`** (write-up: `lem:DOtriples`(a)).  If
`ℓ ∣ m` and the images of `d` and `p^b + p^{b'}` in `ℤ/N_{n/ℓ}ℤ` agree, then
`(n/ℓ, (0, m/ℓ), X^b + X^{b'})` is a DO triple for `d`.  (Used in smallradical.tex,
`prop:twisted`.) -/
theorem isDOTriple_of_dvd_m {p : ℕ} {d : ZMod (p ^ n - 1)} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hℓm : ℓ ∣ S.m) {b b' : ZMod n}
    (hd : reduceExponent p n (n / ℓ) d =
      (p : ZMod (p ^ (n / ℓ) - 1)) ^ b.val + (p : ZMod (p ^ (n / ℓ) - 1)) ^ b'.val) :
    S.IsDOTriple p d ⟨n / ℓ, ((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m)), b, b'⟩ := by
  have hn : n = S.h * S.m := S.n_eq
  have hℓn : ℓ ∣ n := hn ▸ Dvd.dvd.mul_left hℓm S.h
  refine ⟨Nat.div_pos (Nat.le_of_dvd S.n_pos hℓn) hℓ, Nat.div_dvd_of_dvd hℓn, hd, ?_⟩
  intro i
  refine ⟨1, ?_⟩
  rw [one_smul]
  have hκ : S.chart (i + ((n / ℓ : ℕ) : ZMod n)) =
      S.chart i + (((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m)) : Strip S.m) := by
    symm
    refine S.eq_chart_of_rho_eq ?_ ?_ ?_
    · rw [map_add, rho_chart, rho_apply]
      have h1 : ((S.m / ℓ : ℕ) : ZMod S.m) = (((S.m / ℓ : ℕ) : ℤ) : ZMod S.m) :=
        (Int.cast_natCast _).symm
      have h2 : S.h * (S.m / ℓ) = n / ℓ := by rw [← Nat.mul_div_assoc _ hℓm, ← hn]
      rw [h1, h_mul_val_intCast]
      simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_natCast]
      rw [← Nat.cast_mul, h2]
    · simpa [chart_fst] using S.r_nonneg i
    · simpa [chart_fst] using S.r_lt i
  exact (sub_eq_of_eq_add' hκ)

/-- **DO triple from the image in `ℤ/N_mℤ`** (write-up: `lem:DOtriples`(b)).  If
`α ≡ 0 (mod m)` and the image of `d` in `ℤ/N_mℤ` is `p^b + p^{b'}` with `b, b' ∈ ℤ/mℤ`,
then `(m, (1, 0), X^{b̂} + X^{b̂'})` is a DO triple for `d`. -/
theorem isDOTriple_of_dvd_alpha (hα : (S.m : ℤ) ∣ S.α) {p : ℕ} {d : ZMod (p ^ n - 1)}
    {b b' : ZMod S.m}
    (hd : reduceExponent p n S.m d =
      (p : ZMod (p ^ S.m - 1)) ^ b.val + (p : ZMod (p ^ S.m - 1)) ^ b'.val) :
    S.IsDOTriple p d ⟨S.m, ((1 : ℤ), (0 : ZMod S.m)), S.hatEmb b, S.hatEmb b'⟩ := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hmn : S.m ∣ n := ⟨S.h, S.n_eq.trans (mul_comm _ _)⟩
  -- the residue of `v̂` modulo `m` is `v`
  have hcast : ∀ v : ZMod S.m, (((S.hatEmb v).val : ℕ) : ZMod S.m) = v := by
    intro v
    rw [ZMod.natCast_val, hatEmb, ZMod.cast_intCast hmn]
    push_cast
    rw [S.h_mul_gamma_eq_one_of_dvd_alpha hα, one_mul, ZMod.natCast_zmod_val]
  have hval : ∀ v : ZMod S.m, (S.hatEmb v).val % S.m = v.val := by
    intro v
    rw [← ZMod.val_natCast, hcast]
  have hzero : ∀ v : ZMod S.m, (S.hatEmb v).val = 0 ↔ v.val = 0 := by
    intro v
    constructor
    · intro h
      rw [← hval, h, Nat.zero_mod]
    · intro h
      rw [ZMod.val_eq_zero] at h ⊢
      rw [hatEmb, h, ZMod.val_zero]
      simp
  have hpow : ∀ v : ZMod S.m,
      (p : ZMod (p ^ S.m - 1)) ^ (S.hatEmb v).val = (p : ZMod (p ^ S.m - 1)) ^ v.val := by
    intro v
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0
      rcases Nat.eq_zero_or_pos v.val with hv | hv
      · rw [hv, (hzero v).2 hv]
      · rw [Nat.cast_zero, zero_pow hv.ne', zero_pow (fun h => hv.ne' ((hzero v).1 h))]
    · rw [← pow_mod_eq_pow_zmod hp0 S.m (S.hatEmb v).val, hval]
  refine ⟨S.m_pos, hmn, ?_, ?_⟩
  · show reduceExponent p n S.m d =
      (p : ZMod (p ^ S.m - 1)) ^ (S.hatEmb b).val + (p : ZMod (p ^ S.m - 1)) ^ (S.hatEmb b').val
    rw [hd, hpow, hpow]
  · intro i
    show ∃ k : ℤ, S.chart (i + (S.m : ZMod n)) - S.chart i = k • (((1 : ℤ), (0 : ZMod S.m)) : Strip S.m)
    rw [S.chart_eq_of_dvd_alpha hα, S.chart_eq_of_dvd_alpha hα]
    refine ⟨S.r (i + S.m) - S.r i, ?_⟩
    ext
    · simp
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_zero]
      rw [sub_eq_zero]
      push_cast
      rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hmn, ZMod.cast_natCast hmn,
        ZMod.natCast_self, add_zero]

/-- **The centred lift of `v̂`** (write-up: `lem:DOtriples`(b)): if `α ≡ 0 (mod m)`, then
`v̂^* = (0, γ v)`; hence the lift of `X^{b̂} + X^{b̂'}` is `S^{(0,γb)} + S^{(0,γb')}`. -/
theorem centredLift_hatEmb (_hα : (S.m : ℤ) ∣ S.α) (v : ZMod S.m) :
    S.centredLift (S.hatEmb v) = ((0 : ℤ), (S.γ : ZMod S.m) * v) := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  symm
  refine S.eq_centredLift_of_rho_eq ?_ ?_
  · rw [rho_apply]
    have h1 : (S.γ : ZMod S.m) * v = ((S.γ * (v.val : ℤ) : ℤ) : ZMod S.m) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h_mul_val_intCast, hatEmb]
    push_cast
    ring
  · have hdvd : (S.h : ℤ) ∣ (S.e : ℤ) * ((S.hatEmb v).val : ℤ) := by
      apply Dvd.dvd.mul_left
      rw [hatEmb, ZMod.val_intCast, Int.emod_def]
      refine Int.dvd_sub ⟨S.γ * (v.val : ℤ), by ring⟩ (Dvd.dvd.mul_right ⟨(S.m : ℤ), ?_⟩ _)
      exact_mod_cast S.n_eq
    show (0 : ℤ) = centredResidue S.h ((S.e : ℤ) * ((S.hatEmb v).val : ℤ))
    unfold centredResidue
    rw [Int.emod_eq_zero_of_dvd hdvd]
    simp

/-- **The group `𝐔` associated with `(A, B)` and `𝒯`** (write-up: `def:groupU`): the subgroup
of `𝐇 × 𝐇` generated by the pairs `(A^* x, B^* x)`, `x ∈ 𝐇`, and the pairs `(x, Q^* x)`,
`(n', w, Q) ∈ 𝒯`, `x ∈ 𝐇` with `S^w x = x`. -/
def groupU (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) :
    AddSubgroup (FamilyPair (Strip S.m)) :=
  AddSubgroup.closure
    ({xy | ∃ x ∈ S.configs p,
        xy = (ShiftPoly.act (S.liftPoly A) x, ShiftPoly.act (S.liftPoly B) x)} ∪
      {xy | ∃ τ ∈ 𝒯, ∃ x ∈ S.configs p, shift τ.w x = x ∧
        xy = (x, ShiftPoly.act (S.liftPoly τ.Q) x)})

/-- `𝐔_T = 𝐔 ∩ (𝐇_T × 𝐇_T)` (write-up: `def:groupU`). -/
def UT (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) (T : ℕ) :
    AddSubgroup (FamilyPair (Strip S.m)) :=
  S.groupU p A B 𝒯 ⊓ (S.periodicConfigs p T).prod (S.periodicConfigs p T)

/-- The exponents entering the radius: those of `A`, of `B` and of the `Q_τ`, `τ ∈ 𝒯`
(write-up: `def:groupU`). -/
noncomputable def exponents (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) :
    Finset (ZMod n) :=
  supp A ∪ supp B ∪ 𝒯.biUnion fun τ => {τ.b, τ.b'}

/-- **The radius** `W = max |[e b]_h|` over the exponents `b` of `A`, `B` and the `Q_τ`
(`0` if there is none) (write-up: `def:groupU`). -/
noncomputable def radius (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) : ℕ :=
  (S.exponents A B 𝒯).sup fun b => (centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))).natAbs

/-- Every exponent `b` entering the radius satisfies `|[e b]_h| ≤ W` (write-up: after
`def:groupU`). -/
theorem abs_centredResidue_le_of_mem_exponents {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W) {b : ZMod n}
    (hb : b ∈ S.exponents A B 𝒯) :
    |centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))| ≤ W := by
  have h1 : (centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))).natAbs ≤ S.radius A B 𝒯 :=
    Finset.le_sup (f := fun b : ZMod n => (centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))).natAbs) hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans hW

/-- The generators `(A^* x, B^* x)`, `x ∈ 𝐇`, belong to `𝐔`
(write-up: `def:groupU`). -/
theorem relPair_mem_groupU {p : ℕ} (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n))
    {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p) :
    (ShiftPoly.act (S.liftPoly A) x, ShiftPoly.act (S.liftPoly B) x) ∈ S.groupU p A B 𝒯 :=
  AddSubgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)

/-- The generators `(x, Q_τ^* x)`, `τ ∈ 𝒯`, `x ∈ 𝐇`, `S^{w_τ} x = x`,
belong to `𝐔` (write-up: `def:groupU`; used in smallradical.tex, `prop:periodone`). -/
theorem triplePair_mem_groupU {p : ℕ} (A B : CyclicPoly n) {𝒯 : Finset (DOTriple S.m n)}
    {τ : DOTriple S.m n} (hτ : τ ∈ 𝒯) {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p)
    (hw : shift τ.w x = x) :
    (x, ShiftPoly.act (S.liftPoly τ.Q) x) ∈ S.groupU p A B 𝒯 :=
  AddSubgroup.subset_closure (Or.inr ⟨τ, hτ, x, hx, hw, rfl⟩)

/-- `Q_τ^* x = S^{b^*} x + S^{b'^*} x` for `Q_τ = X^b + X^{b'}`. -/
theorem act_liftPoly_Q {M : Type*} [AddCommGroup M] (τ : DOTriple S.m n) (x : Strip S.m → M) :
    ShiftPoly.act (S.liftPoly τ.Q) x = shift (S.centredLift τ.b) x + shift (S.centredLift τ.b') x := by
  rw [DOTriple.Q, liftPoly_add, liftPoly_monomial, liftPoly_monomial, ShiftPoly.act_add,
    ShiftPoly.act_single, ShiftPoly.act_single, one_smul, one_smul]

/-- `𝐔 ⊆ 𝐇 × 𝐇` (write-up: `def:groupU`). -/
theorem groupU_le_prod (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) :
    S.groupU p A B 𝒯 ≤ (S.configs p).prod (S.configs p) := by
  rw [groupU, AddSubgroup.closure_le]
  rintro xy (⟨x, hx, rfl⟩ | ⟨τ, hτ, x, hx, hw, rfl⟩)
  · exact AddSubgroup.mem_prod.2
      ⟨ShiftPoly.act_mem_configurations _ hx, ShiftPoly.act_mem_configurations _ hx⟩
  · exact AddSubgroup.mem_prod.2 ⟨hx, ShiftPoly.act_mem_configurations _ hx⟩

/-- **Normal form of the elements of `𝐔`** (write-up: `eq:Uelement`): every `(x, y) ∈ 𝐔` is
`(A^* x₀, B^* x₀) + ∑_{τ ∈ 𝒯} (x_τ, Q_τ^* x_τ)` with `x₀ ∈ 𝐇` and `x_τ ∈ 𝐇`,
`S^{w_τ} x_τ = x_τ`. -/
theorem exists_eq_of_mem_groupU {p : ℕ} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
    {xy : FamilyPair (Strip S.m)} (hxy : xy ∈ S.groupU p A B 𝒯) :
    ∃ x₀ ∈ S.configs p, ∃ xτ : DOTriple S.m n → Strip S.m → UnitAddCircle,
      (∀ τ ∈ 𝒯, xτ τ ∈ S.configs p ∧ shift τ.w (xτ τ) = xτ τ) ∧
      xy = (ShiftPoly.act (S.liftPoly A) x₀, ShiftPoly.act (S.liftPoly B) x₀) +
        ∑ τ ∈ 𝒯, (xτ τ, ShiftPoly.act (S.liftPoly τ.Q) (xτ τ)) := by
  classical
  induction hxy using AddSubgroup.closure_induction with
  | mem xy hmem =>
    rcases hmem with ⟨x, hx, rfl⟩ | ⟨τ, hτ, x, hx, hw, rfl⟩
    · refine ⟨x, hx, fun _ => 0, fun τ _ => ⟨AddSubgroup.zero_mem _, rfl⟩, ?_⟩
      simp [ShiftPoly.act_zero_right]
    · refine ⟨0, AddSubgroup.zero_mem _, fun τ' => if τ' = τ then x else 0, ?_, ?_⟩
      · intro τ' _
        dsimp only
        split_ifs with h
        · subst h
          exact ⟨hx, hw⟩
        · exact ⟨AddSubgroup.zero_mem _, rfl⟩
      · rw [ShiftPoly.act_zero_right, ShiftPoly.act_zero_right, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ hne
          simp [hne, ShiftPoly.act_zero_right]
        · intro h
          exact absurd hτ h
  | zero =>
    refine ⟨0, AddSubgroup.zero_mem _, fun _ => 0, fun τ _ => ⟨AddSubgroup.zero_mem _, rfl⟩, ?_⟩
    simp [ShiftPoly.act_zero_right]
    rfl
  | add xy xy' _ _ ih ih' =>
    obtain ⟨x₀, hx₀, xτ, hxτ, rfl⟩ := ih
    obtain ⟨x₀', hx₀', xτ', hxτ', rfl⟩ := ih'
    refine ⟨x₀ + x₀', AddSubgroup.add_mem _ hx₀ hx₀', xτ + xτ', fun τ hτ =>
      ⟨AddSubgroup.add_mem _ (hxτ τ hτ).1 (hxτ' τ hτ).1, ?_⟩, ?_⟩
    · simp only [Pi.add_apply]
      rw [shift_add, (hxτ τ hτ).2, (hxτ' τ hτ).2]
    · simp only [Pi.add_apply, ShiftPoly.act_add_right, ← Prod.mk_add_mk, Finset.sum_add_distrib]
      abel
  | neg xy _ ih =>
    obtain ⟨x₀, hx₀, xτ, hxτ, rfl⟩ := ih
    refine ⟨-x₀, AddSubgroup.neg_mem _ hx₀, -xτ, fun τ hτ =>
      ⟨AddSubgroup.neg_mem _ (hxτ τ hτ).1, ?_⟩, ?_⟩
    · simp only [Pi.neg_apply]
      rw [shift_neg, (hxτ τ hτ).2]
    · simp only [Pi.neg_apply, ShiftPoly.act_neg_right, ← Prod.neg_mk, Finset.sum_neg_distrib,
        neg_add]

/-- **`𝐔` is invariant under the diagonal shifts** (write-up: `eq:Uinvariant`). -/
theorem shift_mem_groupU {p : ℕ} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
    {x y : Strip S.m → UnitAddCircle} (hxy : (x, y) ∈ S.groupU p A B 𝒯) (g : Strip S.m) :
    (shift g x, shift g y) ∈ S.groupU p A B 𝒯 := by
  have key : ∀ xy ∈ S.groupU p A B 𝒯, (shift g xy.1, shift g xy.2) ∈ S.groupU p A B 𝒯 := by
    intro xy hxy
    induction hxy using AddSubgroup.closure_induction with
    | mem xy hmem =>
      rcases hmem with ⟨x, hx, rfl⟩ | ⟨τ, hτ, x, hx, hw, rfl⟩
      · rw [← ShiftPoly.act_shift, ← ShiftPoly.act_shift]
        exact S.relPair_mem_groupU A B 𝒯 (shift_mem_configurations hx g)
      · rw [← ShiftPoly.act_shift]
        refine S.triplePair_mem_groupU A B hτ (shift_mem_configurations hx g) ?_
        rw [shift_shift, add_comm, ← shift_shift, hw]
    | zero => exact AddSubgroup.zero_mem _
    | add xy xy' _ _ ih ih' => exact AddSubgroup.add_mem _ ih ih'
    | neg xy _ ih => exact AddSubgroup.neg_mem _ ih
  exact key (x, y) hxy

end StripDatum

end DembowskiOstrom
