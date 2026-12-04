module

public import DembowskiOstrom.Strip.GroupU
public import DembowskiOstrom.Strip.Regular

@[expose] public section

/-!
# Counting: `|𝐔_T| ≥ |𝐇_T|`

Write-up: `strip.tex`, Section "Counting" (`sec:counting`): the shift polynomials `Θ_ℓ`,
`Φ`, `Ψ` (`eq:PhiPsi`), the integer `c`, and `prop:count`.

* `S.HasPrimeTriples 𝒯 τℓ`: for every prime `ℓ ∣ m` the triple `τℓ ℓ` belongs to `𝒯`, with
  `n' = n/ℓ` and `w = (0, m/ℓ)`; then `Q_ℓ = (τℓ ℓ).Q`.  (Hypothesis of `prop:count` and part of
  (H2) of criterion.tex.)  The choice function `τℓ` makes `Ψ` a definition.
* `S.LiftNonvanishing p A`: `A^*` does not vanish at any primitive pair (hypothesis of
  `prop:count`, (H3) of criterion.tex).
* `S.Phi A W`, `S.Psi A B τℓ W` are `Φ`, `Ψ` of `eq:PhiPsi` (with `μ = 1 + ‖A‖₁`), and
  `S.countConst p A W = det 𝖥` for `F = Φ`; it equals `c = ∏_Ω χ(Φ)` (`countConst_eq_prod`).
  Here `W` is any integer with `S.radius A B 𝒯 ≤ W` (the write-up takes the radius itself).
-/

namespace DembowskiOstrom

open CyclicPoly

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- For every prime `ℓ ∣ m`, the DO triple `(n/ℓ, (0, m/ℓ), Q_ℓ)` is `τℓ ℓ ∈ 𝒯`
(write-up: hypothesis of `prop:count`; (H2) of criterion.tex). -/
def HasPrimeTriples (𝒯 : Finset (DOTriple S.m n)) (τℓ : ℕ → DOTriple S.m n) : Prop :=
  ∀ ℓ ∈ S.m.primeFactors, τℓ ℓ ∈ 𝒯 ∧ (τℓ ℓ).n' = n / ℓ ∧
    (τℓ ℓ).w = ((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m))

/-- `A^*` does not vanish at any primitive pair (write-up: hypothesis of `prop:count`;
(H3) of criterion.tex). -/
def LiftNonvanishing (p : ℕ) (A : CyclicPoly n) : Prop :=
  ∀ ω ∈ S.pairs p, IsPrimitiveRoot ω.2 S.m → ShiftPoly.chi ω (S.liftPoly A) ≠ 0

/-- `Θ_ℓ = ∑_{j=0}^{ℓ-1} S^{(0, j m/ℓ)}` (write-up: before `prop:count`). -/
noncomputable def Theta (ℓ : ℕ) : ShiftPoly S.m :=
  ∑ j ∈ Finset.range ℓ, ShiftPoly.ofShift ((0 : ℤ), ((j * (S.m / ℓ) : ℕ) : ZMod S.m))

/-- `Φ = S^{(W,0)} A^* + μ S^{(2W,0)} ∑_ℓ Θ_ℓ` with `μ = 1 + ‖A‖₁`, the sum over the primes
`ℓ ∣ m` (write-up: `eq:PhiPsi`). -/
noncomputable def Phi (A : CyclicPoly n) (W : ℕ) : ShiftPoly S.m :=
  ShiftPoly.ofShift ((W : ℤ), 0) * S.liftPoly A +
    ((1 + l1Norm A : ℕ) : ℤ) • (ShiftPoly.ofShift (((2 * W : ℕ) : ℤ), 0) *
      ∑ ℓ ∈ S.m.primeFactors, S.Theta ℓ)

/-- `Ψ = S^{(W,0)} B^* + μ S^{(2W,0)} ∑_ℓ Q_ℓ^* Θ_ℓ` with `μ = 1 + ‖A‖₁` and
`Q_ℓ = (τℓ ℓ).Q` (write-up: `eq:PhiPsi`). -/
noncomputable def Psi (A B : CyclicPoly n) (τℓ : ℕ → DOTriple S.m n) (W : ℕ) : ShiftPoly S.m :=
  ShiftPoly.ofShift ((W : ℤ), 0) * S.liftPoly B +
    ((1 + l1Norm A : ℕ) : ℤ) • (ShiftPoly.ofShift (((2 * W : ℕ) : ℤ), 0) *
      ∑ ℓ ∈ S.m.primeFactors, S.liftPoly (τℓ ℓ).Q * S.Theta ℓ)

/-- The integer `c = ∏_{(ϑ,ζ) ∈ Ω} χ_{ϑ,ζ}(Φ)` of `prop:count`, defined as `det 𝖥` for
`F = Φ` (equal by `lem:eigenvectors`, see `countConst_eq_prod`). -/
noncomputable def countConst (p : ℕ) (A : CyclicPoly n) (W : ℕ) : ℤ :=
  (S.regularMatrix p (S.Phi A W)).det

/-! ### Ring homomorphisms -/

/-- `F ↦ F(p)` as a ring homomorphism (write-up: after `def:shiftpol`). -/
noncomputable def shiftValueHom {p : ℕ} (hp : p.Prime) : ShiftPoly S.m →+* ZMod (p ^ n - 1) where
  toFun := S.shiftValue p
  map_one' := S.shiftValue_one hp
  map_mul' := S.shiftValue_mul hp
  map_zero' := S.shiftValue_zero p
  map_add' := S.shiftValue_add p

/-- `χ_{ϑ,ζ}` as a ring homomorphism for `(ϑ, ζ) ∈ Ω` (write-up: after `def:pairs`). -/
noncomputable def chiHom {p : ℕ} (hp : p.Prime) {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) :
    ShiftPoly S.m →+* ℂ where
  toFun := ShiftPoly.chi ω
  map_one' := ShiftPoly.chi_one ω
  map_mul' := ShiftPoly.chi_mul ((S.mem_pairs p ω).1 hω).1
    (S.fst_ne_zero_of_mem_pairs hp hω)
  map_zero' := ShiftPoly.chi_zero ω
  map_add' := ShiftPoly.chi_add ω

/-- The action on a fixed family is additive in the shift polynomial; finite sums. -/
theorem act_sum {ι : Type*} (s : Finset ι) (F : ι → ShiftPoly S.m)
    (x : Strip S.m → UnitAddCircle) :
    ShiftPoly.act (∑ i ∈ s, F i) x = ∑ i ∈ s, ShiftPoly.act (F i) x :=
  map_sum (AddMonoidHom.mk' (fun F : ShiftPoly S.m => ShiftPoly.act F x)
    (fun F G => ShiftPoly.act_add F G x)) F s

/-- `χ_{ϑ,ζ}` of a finite sum. -/
theorem chi_finset_sum {ι : Type*} (ω : ℂ × ℂ) (s : Finset ι) (F : ι → ShiftPoly S.m) :
    ShiftPoly.chi ω (∑ i ∈ s, F i) = ∑ i ∈ s, ShiftPoly.chi ω (F i) :=
  map_sum (AddMonoidHom.mk' (ShiftPoly.chi ω) (ShiftPoly.chi_add ω)) F s

/-- `S^{(0, m/ℓ)} Θ_ℓ = Θ_ℓ` for a prime `ℓ ∣ m` (write-up: proof of `prop:count`(a)). -/
theorem ofShift_mul_Theta {ℓ : ℕ} (hℓ : ℓ ∈ S.m.primeFactors) :
    ShiftPoly.ofShift (((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m)) : Strip S.m) * S.Theta ℓ =
      S.Theta ℓ := by
  have hℓm := Nat.dvd_of_mem_primeFactors hℓ
  set f : ℕ → ShiftPoly S.m :=
    fun j => ShiftPoly.ofShift ((0 : ℤ), ((j * (S.m / ℓ) : ℕ) : ZMod S.m)) with hfdef
  have hf : ∀ j, ShiftPoly.ofShift (((0 : ℤ), ((S.m / ℓ : ℕ) : ZMod S.m)) : Strip S.m) * f j =
      f (j + 1) := by
    intro j
    simp only [hfdef, ShiftPoly.ofShift, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext
    · simp
    · simp only [Prod.snd_add]
      push_cast
      ring
  have hfℓ : f ℓ = f 0 := by
    simp only [hfdef]
    rw [Nat.mul_div_cancel' hℓm, ZMod.natCast_self, zero_mul, Nat.cast_zero]
  have hΘ : S.Theta ℓ = ∑ j ∈ Finset.range ℓ, f j := rfl
  rw [hΘ, Finset.mul_sum]
  simp_rw [hf]
  have h := Finset.sum_range_succ' f ℓ
  rw [Finset.sum_range_succ, hfℓ] at h
  exact (add_right_cancel h).symm

/-! ### `prop:count`(a) -/

/-- **`(Φ x, Ψ x) ∈ 𝐔`** for `x ∈ 𝐇` (write-up: `prop:count`(a)). -/
theorem act_Phi_Psi_mem_groupU {p : ℕ} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
    {τℓ : ℕ → DOTriple S.m n} (hτ : S.HasPrimeTriples 𝒯 τℓ) (W : ℕ)
    {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.configs p) :
    (ShiftPoly.act (S.Phi A W) x, ShiftPoly.act (S.Psi A B τℓ W) x) ∈ S.groupU p A B 𝒯 := by
  classical
  set μ : ℤ := ((1 + l1Norm A : ℕ) : ℤ) with hμ
  set a2 : ShiftPoly S.m := ShiftPoly.ofShift (((2 * W : ℕ) : ℤ), 0) with ha2
  set x' := shift (((W : ℤ), (0 : ZMod S.m)) : Strip S.m) x with hx'def
  have hx' : x' ∈ S.configs p := shift_mem_configurations hx _
  set xℓ : ℕ → Strip S.m → UnitAddCircle :=
    fun ℓ => ShiftPoly.act (μ • (a2 * S.Theta ℓ)) x with hxℓ
  have hact_shift : ∀ (g : Strip S.m) (F : ShiftPoly S.m),
      ShiftPoly.act (ShiftPoly.ofShift g * F) x = ShiftPoly.act F (shift g x) := by
    intro g F
    rw [mul_comm, ShiftPoly.act_mul, ShiftPoly.ofShift, ShiftPoly.act_single, one_smul]
  have hmemℓ : ∀ ℓ ∈ S.m.primeFactors,
      (xℓ ℓ, ShiftPoly.act (S.liftPoly (τℓ ℓ).Q) (xℓ ℓ)) ∈ S.groupU p A B 𝒯 := by
    intro ℓ hℓ
    obtain ⟨hτmem, -, hw⟩ := hτ ℓ hℓ
    refine S.triplePair_mem_groupU A B hτmem (ShiftPoly.act_mem_configurations _ hx) ?_
    rw [hw, hxℓ]
    simp only
    rw [← ShiftPoly.act_shift, ← hact_shift, mul_smul_comm, mul_left_comm, S.ofShift_mul_Theta hℓ]
  have hpair : (ShiftPoly.act (S.Phi A W) x, ShiftPoly.act (S.Psi A B τℓ W) x) =
      (ShiftPoly.act (S.liftPoly A) x', ShiftPoly.act (S.liftPoly B) x') +
        ∑ ℓ ∈ S.m.primeFactors, (xℓ ℓ, ShiftPoly.act (S.liftPoly (τℓ ℓ).Q) (xℓ ℓ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum]
      rw [Phi, ShiftPoly.act_add, hact_shift, ← ha2, ← hμ, Finset.mul_sum, Finset.smul_sum,
        S.act_sum]
    · simp only [Prod.snd_add, Prod.snd_sum]
      rw [Psi, ShiftPoly.act_add, hact_shift, ← ha2, ← hμ, Finset.mul_sum, Finset.smul_sum,
        S.act_sum]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hxℓ]
      simp only
      rw [← ShiftPoly.act_mul, mul_smul_comm, mul_left_comm]
  rw [hpair]
  exact AddSubgroup.add_mem _ (S.relPair_mem_groupU A B 𝒯 hx')
    (AddSubgroup.sum_mem _ hmemℓ)

/-- **`Ψ(p) = d Φ(p)`** in `ℤ/N_nℤ` (write-up: `prop:count`(a); uses (T1) for the triples
`τℓ ℓ`, `Θ_ℓ(p) = N/N_{n/ℓ}` and `eq:liftvalue`). -/
theorem shiftValue_Psi {p : ℕ} (hp : p.Prime) {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n}
    (hrel : IsRelation p n d A B) {𝒯 : Finset (DOTriple S.m n)}
    (h𝒯 : ∀ τ ∈ 𝒯, S.IsDOTriple p d τ) {τℓ : ℕ → DOTriple S.m n}
    (hτ : S.HasPrimeTriples 𝒯 τℓ) (W : ℕ) :
    S.shiftValue p (S.Psi A B τℓ W) = d * S.shiftValue p (S.Phi A W) := by
  classical
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hN : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos_of_neZero hp.two_le).ne'⟩
  set sv := S.shiftValueHom hp with hsvdef
  have hsv : ∀ F, S.shiftValue p F = sv F := fun _ => rfl
  have hB : sv (S.liftPoly B) = d * sv (S.liftPoly A) := by
    rw [← hsv, ← hsv, shiftValue_liftPoly, shiftValue_liftPoly]
    exact hrel.symm
  have hQ : ∀ ℓ ∈ S.m.primeFactors,
      sv (S.liftPoly (τℓ ℓ).Q) * sv (S.Theta ℓ) = d * sv (S.Theta ℓ) := by
    intro ℓ hℓ
    obtain ⟨hτmem, hn', -⟩ := hτ ℓ hℓ
    have hτD := h𝒯 _ hτmem
    have hℓm := Nat.dvd_of_mem_primeFactors hℓ
    have hℓn : ℓ ∣ n := hℓm.trans ⟨S.h, S.n_eq.trans (mul_comm _ _)⟩
    have hn'n : n / ℓ * ℓ = n := Nat.div_mul_cancel hℓn
    -- `Θ_ℓ(p) = ∑_j p^{j n/ℓ}`, hence `Θ_ℓ(p) (p^{n/ℓ} - 1) = 0`
    have hΘ : sv (S.Theta ℓ) = ∑ j ∈ Finset.range ℓ, ((p : ZMod (p ^ n - 1)) ^ (n / ℓ)) ^ j := by
      rw [Theta, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hsv, ShiftPoly.ofShift, shiftValue_single, Int.cast_one, one_mul, ← pow_mul]
      symm
      apply pow_eq_pow_val_zmod hp.one_lt.le
      have hhm : S.h * (S.m / ℓ) = n / ℓ := by
        rw [← Nat.mul_div_assoc _ hℓm, ← S.n_eq]
      rw [rho_apply, show ((j * (S.m / ℓ) : ℕ) : ZMod S.m) =
        (((j * (S.m / ℓ) : ℕ) : ℤ) : ZMod S.m) from (Int.cast_natCast _).symm, h_mul_val_intCast,
        ← hhm]
      simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_zero, zero_add]
      ring
    have hΘmul : sv (S.Theta ℓ) * ((p : ZMod (p ^ n - 1)) ^ (n / ℓ) - 1) = 0 := by
      rw [hΘ, geom_sum_mul, ← pow_mul, hn'n, CyclicPoly.p_pow_n_eq_one hp.pos, sub_self]
    -- (T1): `Q_ℓ(p) - d` is a multiple of `p^{n/ℓ} - 1`
    have hT1 := hτD.T1
    rw [reduceExponent] at hT1
    have hT1' : (((d.val : ℕ) : ZMod (p ^ (τℓ ℓ).n' - 1))) =
        (((p ^ (τℓ ℓ).b.val + p ^ (τℓ ℓ).b'.val : ℕ) : ZMod (p ^ (τℓ ℓ).n' - 1))) := by
      rw [hT1]
      push_cast
      rfl
    rw [ZMod.natCast_eq_natCast_iff'] at hT1'
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 hT1'
    have hpk : 1 ≤ p ^ (τℓ ℓ).n' := Nat.one_le_pow _ _ hp.pos
    have hQp : sv (S.liftPoly (τℓ ℓ).Q) =
        (p : ZMod (p ^ n - 1)) ^ (τℓ ℓ).b.val + (p : ZMod (p ^ n - 1)) ^ (τℓ ℓ).b'.val := by
      rw [← hsv, shiftValue_liftPoly, DOTriple.Q, evalAtP_add, evalAtP_monomial,
        evalAtP_monomial, Int.cast_one, one_mul, one_mul]
    have hdiff : sv (S.liftPoly (τℓ ℓ).Q) - d =
        ((p : ZMod (p ^ n - 1)) ^ (n / ℓ) - 1) * (t : ZMod (p ^ n - 1)) := by
      have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ n - 1))) ht
      push_cast [Nat.cast_sub hpk] at hc
      rw [hQp, ← hn', ← hc, ZMod.natCast_zmod_val]
    have : sv (S.liftPoly (τℓ ℓ).Q) * sv (S.Theta ℓ) - d * sv (S.Theta ℓ) = 0 := by
      rw [← sub_mul, hdiff, mul_comm, ← mul_assoc, hΘmul, zero_mul]
    exact sub_eq_zero.1 this
  rw [hsv, hsv, Psi, Phi]
  simp only [map_add, map_mul, map_zsmul, map_sum]
  rw [Finset.sum_congr rfl hQ, ← Finset.mul_sum, hB]
  simp only [zsmul_eq_mul]
  ring

/-! ### `prop:count`(b) -/

/-- **The sum of the distinct prime factors of `m ≥ 1` is at most `m`** (write-up: proof of
`prop:count`(b)). -/
theorem sum_primeFactors_le {m : ℕ} (hm : 0 < m) : ∑ ℓ ∈ m.primeFactors, ℓ ≤ m := by
  have key : ∀ s : Finset ℕ, (∀ x ∈ s, 2 ≤ x) → ∑ x ∈ s, x ≤ ∏ x ∈ s, x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h2
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h2a := h2 a (Finset.mem_insert_self a s)
      have ih' := ih fun x hx => h2 x (Finset.mem_insert_of_mem hx)
      rcases s.eq_empty_or_nonempty with hs | ⟨b, hb⟩
      · subst hs
        simp
      · have hP : 2 ≤ ∏ x ∈ s, x := le_trans (h2 b (Finset.mem_insert_of_mem hb))
          (Finset.single_le_prod (f := fun x => x)
            (fun x hx => by linarith [h2 x (Finset.mem_insert_of_mem hx)]) hb)
        nlinarith
  calc ∑ ℓ ∈ m.primeFactors, ℓ ≤ ∏ ℓ ∈ m.primeFactors, ℓ :=
        key _ fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- `Φ` has support in `Σ⁺` (write-up: step in proof of `prop:count`(b): the first
coordinates of its support lie in `[0, 2W]`). -/
theorem nonnegSupport_Phi {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)} {W : ℕ}
    (hW : S.radius A B 𝒯 ≤ W) : ShiftPoly.NonnegSupport (S.Phi A W) := by
  classical
  have hsingle : ∀ g : Strip S.m, 0 ≤ g.1 → ShiftPoly.NonnegSupport (ShiftPoly.ofShift g) := by
    intro g hg g' hg'
    rw [ShiftPoly.ofShift, AddMonoidAlgebra.coeff_single] at hg'
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]
    exact hg
  refine ShiftPoly.NonnegSupport.add ?_ (ShiftPoly.NonnegSupport.zsmul
    (ShiftPoly.NonnegSupport.mul (hsingle _ (by positivity)) ?_) _)
  · intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ hg)
    rw [ShiftPoly.ofShift, AddMonoidAlgebra.coeff_single] at ha
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    rw [S.support_liftPoly, Finset.mem_image] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    have := abs_le.1 (S.abs_centredResidue_le_of_mem_exponents hW
      (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
    simp only [Prod.fst_add, centredLift_fst]
    linarith [this.1]
  · refine Finset.sum_induction _ ShiftPoly.NonnegSupport (fun a b ha hb => ha.add hb)
      (fun g hg => by simp at hg) fun ℓ _ => ?_
    unfold Theta
    exact Finset.sum_induction _ ShiftPoly.NonnegSupport (fun a b ha hb => ha.add hb)
      (fun g hg => by simp at hg) fun j _ => hsingle _ le_rfl

/-- `χ(Θ_ℓ) = ℓ` if `ζ^{m/ℓ} = 1` and `0` otherwise, for a prime `ℓ ∣ m` and `ζ^m = 1`
(write-up: step in proof of `prop:count`(b)). -/
theorem chi_Theta {ω : ℂ × ℂ} (hζ : ω.2 ^ S.m = 1) {ℓ : ℕ} (hℓ : ℓ ∈ S.m.primeFactors) :
    ShiftPoly.chi ω (S.Theta ℓ) = if ω.2 ^ (S.m / ℓ) = 1 then (ℓ : ℂ) else 0 := by
  have hℓm := Nat.dvd_of_mem_primeFactors hℓ
  have hsum : ShiftPoly.chi ω (S.Theta ℓ) = ∑ j ∈ Finset.range ℓ, (ω.2 ^ (S.m / ℓ)) ^ j := by
    rw [Theta, chi_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ShiftPoly.ofShift, ShiftPoly.chi_single, Int.cast_one, one_mul, zpow_zero, one_mul,
      ZMod.val_natCast, ← pow_eq_pow_mod _ hζ, ← pow_mul, mul_comm]
  rw [hsum]
  by_cases hu : ω.2 ^ (S.m / ℓ) = 1
  · rw [hu]
    simp
  · rw [geom_sum_eq hu, ← pow_mul, Nat.div_mul_cancel hℓm, hζ, sub_self, zero_div]
    simp [hu]

/-- `|χ(S^{(W,0)} A^*)| ≤ ‖A‖₁ p^{2W/e}` on `Ω` (write-up: `eq:firstsummand`). -/
theorem norm_chi_shift_liftPoly_le {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W) {ω : ℂ × ℂ}
    (hω : ω ∈ S.pairs p) :
    ‖ShiftPoly.chi ω (ShiftPoly.ofShift ((W : ℤ), 0) * S.liftPoly A)‖ ≤
      (l1Norm A : ℝ) * (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by
  classical
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  have hϑ0 := S.fst_ne_zero_of_mem_pairs hp hω
  have hnorm := S.norm_fst_of_mem_pairs hω
  have hζn : ‖ω.2‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ S.m_pos.ne'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hr1 : 1 ≤ ‖ω.1‖ := by
    rw [hnorm]
    exact Real.one_le_rpow hp1 (by positivity)
  have hexp : ShiftPoly.chi ω (ShiftPoly.ofShift ((W : ℤ), 0) * S.liftPoly A) =
      ∑ a ∈ supp A, (A.coeff a : ℂ) * ω.1 ^ ((W : ℤ) + (S.centredLift a).1) *
        ω.2 ^ (S.centredLift a).2.val := by
    rw [ShiftPoly.chi_mul hζ hϑ0, ShiftPoly.ofShift, ShiftPoly.chi_single,
      ShiftPoly.chi, liftPoly, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index_inj S.centredLift_injective, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zpow_add₀ hϑ0]
    simp only [Int.cast_one, one_mul, ZMod.val_zero, pow_zero, mul_one]
    ring
  rw [hexp]
  calc ‖∑ a ∈ supp A, (A.coeff a : ℂ) * ω.1 ^ ((W : ℤ) + (S.centredLift a).1) *
        ω.2 ^ (S.centredLift a).2.val‖
      ≤ ∑ a ∈ supp A, ‖(A.coeff a : ℂ) * ω.1 ^ ((W : ℤ) + (S.centredLift a).1) *
        ω.2 ^ (S.centredLift a).2.val‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ supp A, ((A.coeff a).natAbs : ℝ) * (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, norm_mul, norm_pow, hζn, one_pow, mul_one, norm_zpow, Complex.norm_intCast,
        Nat.cast_natAbs, Int.cast_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hc := abs_le.1 (S.abs_centredResidue_le_of_mem_exponents hW
        (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
      calc ‖ω.1‖ ^ ((W : ℤ) + (S.centredLift a).1) ≤ ‖ω.1‖ ^ ((2 * W : ℕ) : ℤ) := by
            apply zpow_le_zpow_right₀ hr1
            rw [centredLift_fst]
            push_cast
            linarith [hc.2]
        _ = (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by
            rw [zpow_natCast, hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1
            push_cast
            ring
    _ = (l1Norm A : ℝ) * (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by
      rw [← Finset.sum_mul, l1Norm, Finsupp.sum, Nat.cast_sum]
      rfl

/-- `χ(Φ) = χ(S^{(W,0)} A^*) + μ χ(S^{(2W,0)}) ∑_ℓ χ(Θ_ℓ)` on `Ω` (write-up: proof of
`prop:count`(b)). -/
theorem chi_Phi_eq {p : ℕ} (hp : p.Prime) {A : CyclicPoly n} {W : ℕ} {ω : ℂ × ℂ}
    (hω : ω ∈ S.pairs p) :
    ShiftPoly.chi ω (S.Phi A W) =
      ShiftPoly.chi ω (ShiftPoly.ofShift ((W : ℤ), 0) * S.liftPoly A) +
        ((1 + l1Norm A : ℕ) : ℂ) * (ShiftPoly.chi ω
          (ShiftPoly.ofShift ((((2 * W : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m)) *
          ∑ ℓ ∈ S.m.primeFactors, ShiftPoly.chi ω (S.Theta ℓ)) := by
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  have hϑ0 := S.fst_ne_zero_of_mem_pairs hp hω
  rw [Phi, ShiftPoly.chi_add, ShiftPoly.chi_zsmul, ShiftPoly.chi_mul hζ hϑ0
    (ShiftPoly.ofShift ((((2 * W : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m))
    (∑ ℓ ∈ S.m.primeFactors, S.Theta ℓ), S.chi_finset_sum, Int.cast_natCast]

/-- `‖χ(S^{(2W,0)})‖ = p^{2W/e}` on `Ω`. -/
theorem norm_chi_ofShift_two_mul {p : ℕ} {W : ℕ} {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) :
    ‖ShiftPoly.chi ω (ShiftPoly.ofShift (((2 * W : ℕ) : ℤ), (0 : ZMod S.m)))‖ =
      (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by
  rw [ShiftPoly.ofShift, ShiftPoly.chi_single, Int.cast_one, one_mul, ZMod.val_zero, pow_zero,
    mul_one, norm_zpow, zpow_natCast, S.norm_fst_of_mem_pairs hω, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

/-- **`χ(Φ) ≠ 0` on `Ω`** (write-up: step in proof of `prop:count`(b); uses (H3) at the
primitive pairs and `Θ_ℓ` at the others). -/
theorem chi_Phi_ne_zero {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W)
    (hA : S.LiftNonvanishing p A) {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) :
    ShiftPoly.chi ω (S.Phi A W) ≠ 0 := by
  classical
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  have hϑ0 := S.fst_ne_zero_of_mem_pairs hp hω
  by_cases hprim : IsPrimitiveRoot ω.2 S.m
  · have hΘ0 : ∀ ℓ ∈ S.m.primeFactors, ShiftPoly.chi ω (S.Theta ℓ) = 0 := by
      intro ℓ hℓ
      rw [S.chi_Theta hζ hℓ]
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hℓm := Nat.dvd_of_mem_primeFactors hℓ
      have hne := hprim.pow_ne_one_of_pos_of_lt
        (Nat.div_pos (Nat.le_of_dvd S.m_pos hℓm) hℓp.pos).ne' (Nat.div_lt_self S.m_pos hℓp.one_lt)
      simp [hne]
    rw [S.chi_Phi_eq hp hω, Finset.sum_eq_zero hΘ0, mul_zero, mul_zero, add_zero,
      ShiftPoly.chi_mul hζ hϑ0]
    exact mul_ne_zero (S.chi_ofShift_ne_zero hp hω _) (hA ω hω hprim)
  · -- some prime `ℓ ∣ m` with `ζ^{m/ℓ} = 1`
    obtain ⟨ℓ, hℓ, hℓ1⟩ : ∃ ℓ ∈ S.m.primeFactors, ω.2 ^ (S.m / ℓ) = 1 := by
      have hk : orderOf ω.2 ∣ S.m := orderOf_dvd_of_pow_eq_one hζ
      obtain ⟨q, hq⟩ := hk
      have hq1 : q ≠ 1 := by
        rintro rfl
        rw [mul_one] at hq
        exact hprim (hq ▸ IsPrimitiveRoot.orderOf ω.2)
      have hq0 : q ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hq
        exact S.m_pos.ne' hq
      obtain ⟨ℓ, hℓp, hℓq⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ q := ⟨q.minFac, Nat.minFac_prime hq1, Nat.minFac_dvd q⟩
      refine ⟨ℓ, Nat.mem_primeFactors.2 ⟨hℓp, ?_, S.m_pos.ne'⟩, ?_⟩
      · rw [hq]
        exact Dvd.dvd.mul_left hℓq _
      · obtain ⟨q', hq'⟩ := hℓq
        have : S.m / ℓ = orderOf ω.2 * q' := by
          rw [hq, hq', show orderOf ω.2 * (ℓ * q') = ℓ * (orderOf ω.2 * q') by ring,
            Nat.mul_div_cancel_left _ hℓp.pos]
        rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
    -- `s = ∑_ℓ χ(Θ_ℓ)` is a natural number `≥ 2`
    set s : ℕ := ∑ ℓ' ∈ S.m.primeFactors, if ω.2 ^ (S.m / ℓ') = 1 then ℓ' else 0 with hs
    have hsum : ∑ ℓ' ∈ S.m.primeFactors, ShiftPoly.chi ω (S.Theta ℓ') = (s : ℂ) := by
      rw [hs, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ℓ' hℓ' => ?_
      rw [S.chi_Theta hζ hℓ']
      split_ifs <;> simp
    have hs2 : 2 ≤ s := by
      have := Finset.single_le_sum (f := fun ℓ' => if ω.2 ^ (S.m / ℓ') = 1 then ℓ' else 0)
        (fun _ _ => Nat.zero_le _) hℓ
      simp only [hℓ1, ite_true] at this
      exact le_trans (Nat.prime_of_mem_primeFactors hℓ).two_le this
    intro h0
    rw [S.chi_Phi_eq hp hω, hsum] at h0
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, norm_mul, S.norm_chi_ofShift_two_mul hω, Complex.norm_natCast,
      Complex.norm_natCast] at h1
    have h2 := S.norm_chi_shift_liftPoly_le hp hW hω
    have hP : 0 < (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    have hs2' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    push_cast at h1
    have hA0 : (0 : ℝ) ≤ l1Norm A := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left hs2'
      (by positivity : (0 : ℝ) ≤ (1 + (l1Norm A : ℝ)) * (p : ℝ) ^ ((2 * W : ℝ) / S.e))
    nlinarith [mul_nonneg hA0 hP.le]

/-- **`|χ(Φ)| ≤ p^{2W/e} (1 + ‖A‖₁)(1 + m)`** on `Ω` (write-up: step in proof of
`prop:count`(b)). -/
theorem norm_chi_Phi_le {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W) {ω : ℂ × ℂ}
    (hω : ω ∈ S.pairs p) :
    ‖ShiftPoly.chi ω (S.Phi A W)‖ ≤
      (p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m) := by
  classical
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  have hΘ : ‖∑ ℓ ∈ S.m.primeFactors, ShiftPoly.chi ω (S.Theta ℓ)‖ ≤ S.m := by
    calc ‖∑ ℓ ∈ S.m.primeFactors, ShiftPoly.chi ω (S.Theta ℓ)‖
        ≤ ∑ ℓ ∈ S.m.primeFactors, ‖ShiftPoly.chi ω (S.Theta ℓ)‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ S.m.primeFactors, (ℓ : ℝ) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          rw [S.chi_Theta hζ hℓ]
          split_ifs <;> simp
      _ ≤ S.m := by
          rw [← Nat.cast_sum]
          exact_mod_cast sum_primeFactors_le S.m_pos
  have h2 := S.norm_chi_shift_liftPoly_le hp hW hω
  have hP : 0 ≤ (p : ℝ) ^ ((2 * W : ℝ) / S.e) := by positivity
  rw [S.chi_Phi_eq hp hω]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, S.norm_chi_ofShift_two_mul hω, Complex.norm_natCast]
  push_cast
  have hA0 : (0 : ℝ) ≤ l1Norm A := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ S.m := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hΘ (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l1Norm A) hP)]

/-- `c = ∏_Ω χ(Φ)` (write-up: `prop:count`, definition of `c`; from `lem:eigenvectors`). -/
theorem countConst_eq_prod {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W) :
    (S.countConst p A W : ℂ) = ∏ ω ∈ S.pairs p, ShiftPoly.chi ω (S.Phi A W) :=
  S.det_regularMatrix hp (S.nonnegSupport_Phi hW)

/-- **`c ≠ 0`** (write-up: `prop:count`(b)). -/
theorem countConst_ne_zero {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W)
    (hA : S.LiftNonvanishing p A) : S.countConst p A W ≠ 0 := by
  intro h0
  have h := S.countConst_eq_prod hp hW
  rw [h0, Int.cast_zero, eq_comm, Finset.prod_eq_zero_iff] at h
  obtain ⟨ω, hω, hχ⟩ := h
  exact S.chi_Phi_ne_zero hp hW hA hω hχ

/-- **`|c| ≤ (p^{2W/e} (1 + ‖A‖₁)(1 + m))^{em}`** (write-up: `prop:count`(b)). -/
theorem abs_countConst_le {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W) :
    |(S.countConst p A W : ℝ)| ≤
      ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m)) ^ (S.e * S.m) := by
  have h := S.countConst_eq_prod hp hW
  rw [← Complex.norm_intCast, h, norm_prod]
  calc ∏ ω ∈ S.pairs p, ‖ShiftPoly.chi ω (S.Phi A W)‖
      ≤ ∏ ω ∈ S.pairs p, ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω hω => S.norm_chi_Phi_le hp hW hω
    _ = ((p : ℝ) ^ ((2 * W : ℝ) / S.e) * (1 + l1Norm A) * (1 + S.m)) ^ (S.e * S.m) := by
        rw [Finset.prod_const, S.card_pairs hp]

/-- **An inverse of `Φ` up to `c`** (write-up: `prop:count`(b), from `lem:norm`): there is
`Φ'` with `Φ' Φ x = c x` for `x ∈ 𝐇` and `Φ'(p) Φ(p) = c` in `ℤ/N_nℤ`. -/
theorem exists_Phi_inverse {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {W : ℕ} (hW : S.radius A B 𝒯 ≤ W) :
    ∃ Φ' : ShiftPoly S.m,
      (∀ x ∈ S.configs p, ShiftPoly.act (Φ' * S.Phi A W) x = S.countConst p A W • x) ∧
      S.shiftValue p Φ' * S.shiftValue p (S.Phi A W) =
        ((S.countConst p A W : ℤ) : ZMod (p ^ n - 1)) := by
  obtain ⟨F', -, h1, h2⟩ := S.exists_mul_eq_det hp (S.nonnegSupport_Phi hW)
  exact ⟨F', h1, h2⟩

/-! ### `prop:count`(c) -/

/-- **The surjectivity claim** in the proof of `prop:count`(c): if `c' ≥ 1` is prime to `p`,
`T ≥ 1` and `y ∈ 𝐇[c']`, then `y = (S^{(T,0)} - 1) x` for some `x ∈ 𝐇[c' (p^{mT} - 1)]`.
Uses `lem:Hstrip`(c)(d). -/
theorem exists_shift_sub_eq {p : ℕ} (hp : p.Prime) {c' : ℕ} (hc' : 1 ≤ c')
    (hc'p : Nat.Coprime c' p) {T : ℕ} (hT : 1 ≤ T) {y : Strip S.m → UnitAddCircle}
    (hy : y ∈ S.torsionConfigs p c') :
    ∃ x ∈ S.torsionConfigs p (c' * (p ^ (S.m * T) - 1)),
      shift (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) x - x = y := by
  classical
  set K := p ^ (S.m * T) - 1 with hK
  set M := c' * K with hM
  have hmT : S.m * T ≠ 0 := Nat.mul_ne_zero S.m_pos.ne' (by omega)
  have hpK : 2 ≤ p ^ (S.m * T) := le_trans hp.two_le (Nat.le_self_pow hmT p)
  have hK1 : 1 ≤ K := by omega
  have hKsucc : K + 1 = p ^ (S.m * T) := by omega
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hKp : Nat.Coprime K p := by
    have h1 : Nat.Coprime K (1 + K) := Nat.coprime_add_self_right.2 (Nat.coprime_one_right K)
    rw [add_comm, hKsucc] at h1
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self p hmT) h1
  have hMp : Nat.Coprime M p := Nat.Coprime.mul_left hc'p hKp
  obtain ⟨e⟩ := S.nonempty_torsionConfigs_addEquiv hp hM1 hMp
  have : NeZero M := ⟨by omega⟩
  obtain ⟨hy1, hy2⟩ := (S.mem_torsionConfigs_iff).1 hy
  have hyM : y ∈ S.torsionConfigs p M :=
    (S.mem_torsionConfigs_iff).2 ⟨hy1, by rw [hM, mul_comm, mul_smul, hy2, smul_zero]⟩
  set f := e ⟨y, hyM⟩ with hf
  -- `c' f = 0`, hence `f = K f'`
  have hcf : ∀ ϱ, K ∣ (f ϱ).val := by
    intro ϱ
    have h1 : c' • f = 0 := by
      rw [hf, ← map_nsmul]
      have : c' • (⟨y, hyM⟩ : S.torsionConfigs p M) = 0 := Subtype.ext hy2
      rw [this, map_zero]
    have h2 := congrFun h1 ϱ
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ← ZMod.natCast_zmod_val (f ϱ), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
    have h3 : c' * K ∣ c' * (f ϱ).val := by
      rw [← hM]
      exact h2
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h3
  set f' : S.Rep → ZMod M := fun ϱ => (((f ϱ).val / K : ℕ) : ZMod M) with hf'
  have hKf' : K • f' = f := by
    funext ϱ
    rw [Pi.smul_apply, hf', nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (hcf ϱ),
      ZMod.natCast_zmod_val]
  set x' := ((e.symm f' : S.torsionConfigs p M) : Strip S.m → UnitAddCircle) with hx'
  have hx'mem : x' ∈ S.torsionConfigs p M := (e.symm f').2
  have hx'conf : x' ∈ S.configs p := ((S.mem_torsionConfigs_iff).1 hx'mem).1
  have hKx' : K • x' = y := by
    have := congrArg (fun z : S.torsionConfigs p M => (z : Strip S.m → UnitAddCircle))
      (map_nsmul e.symm K f')
    rw [hKf', hf, AddEquiv.symm_apply_apply] at this
    rw [hx', ← AddSubgroup.coe_nsmul, ← this]
  -- `x = ∑_{i < em} S^{(iT, 0)} x'`
  refine ⟨∑ i ∈ Finset.range (S.e * S.m),
    shift (((((i * T : ℕ) : ℤ), (0 : ZMod S.m))) : Strip S.m) x', ?_, ?_⟩
  · exact AddSubgroup.sum_mem _ fun i _ => S.shift_mem_torsionConfigs hx'mem _
  · have hsh : ∀ (a : Strip S.m) (s : Finset ℕ) (F : ℕ → Strip S.m → UnitAddCircle),
        shift a (∑ i ∈ s, F i) = ∑ i ∈ s, shift a (F i) := by
      intro a s F
      funext g
      simp only [shift, Finset.sum_apply]
    rw [hsh, ← Finset.sum_sub_distrib]
    have hstep : ∀ i, shift (((T : ℤ), (0 : ZMod S.m)) : Strip S.m)
        (shift (((((i * T : ℕ) : ℤ), (0 : ZMod S.m))) : Strip S.m) x') =
        shift (((((i + 1) * T : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m) x' := by
      intro i
      rw [shift_shift]
      congr 1
      ext
      · simp only [Prod.fst_add]
        push_cast
        ring
      · simp
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun i => shift (((((i * T : ℕ) : ℤ), (0 : ZMod S.m))) : Strip S.m) x')]
    simp only [zero_mul, Nat.cast_zero]
    rw [Prod.mk_zero_zero, shift_zero]
    -- `S^{(emT, 0)} x' = p^{mT} x'`
    have hσ : ((((S.e * S.m * T : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m) = (S.m * T) • S.σ := by
      ext
      · simp [σ]
        ring
      · simp [σ]
    have hpow : shift ((((S.e * S.m * T : ℕ) : ℤ), (0 : ZMod S.m)) : Strip S.m) x' =
        p ^ (S.m * T) • x' := by
      rw [hσ]
      funext g
      exact (pow_nsmul_apply_of_mem_configurations hx'conf g _).symm
    rw [hpow, ← hKsucc, succ_nsmul, add_sub_cancel_right, hKx']

/-- **Counting** (write-up: `prop:count`(c)): `|𝐔_T| ≥ |𝐇_T|` for every `T ≥ 1`.
(Used in criterion.tex, `lem:tripling` (L2), and in smallradical.tex, `prop:periodone`.) -/
theorem card_periodicConfigs_le_card_UT {p : ℕ} (hp : p.Prime) {A B : CyclicPoly n}
    {𝒯 : Finset (DOTriple S.m n)} {τℓ : ℕ → DOTriple S.m n} (hτ : S.HasPrimeTriples 𝒯 τℓ)
    (hA : S.LiftNonvanishing p A) {T : ℕ} (hT : 1 ≤ T) :
    Nat.card (S.periodicConfigs p T) ≤ Nat.card (S.UT p A B 𝒯 T) := by
  classical
  set W := S.radius A B 𝒯 with hWdef
  have hW : S.radius A B 𝒯 ≤ W := le_rfl
  set Φ := S.Phi A W with hΦdef
  set Ψ := S.Psi A B τℓ W with hΨdef
  set c := S.countConst p A W with hcdef
  have hc0 : c ≠ 0 := S.countConst_ne_zero hp hW hA
  obtain ⟨Φ', hΦ', -⟩ := S.exists_Phi_inverse hp hW
  set c' := c.natAbs / p ^ c.natAbs.factorization p with hc'def
  have hcabs : c.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc0
  have hc'1 : 1 ≤ c' := Nat.ordCompl_pos p hcabs
  have hc'p : Nat.Coprime c' p := (Nat.coprime_ordCompl hp hcabs).symm
  let actH : ShiftPoly S.m → (Strip S.m → UnitAddCircle) →+ (Strip S.m → UnitAddCircle) :=
    fun F => AddMonoidHom.mk' (ShiftPoly.act F) (ShiftPoly.act_add_right F)
  have hactH : ∀ F x, actH F x = ShiftPoly.act F x := fun _ _ => rfl
  let D : (Strip S.m → UnitAddCircle) →+ (Strip S.m → UnitAddCircle) :=
    AddMonoidHom.mk' (fun x => shift (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) x - x)
      (fun x y => by
        rw [shift_add]
        abel)
  have hD : ∀ x, D x = shift (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) x - x := fun _ => rfl
  -- `𝒦 = {x ∈ 𝐇 : Φ x = 0, Ψ x = 0} ⊆ 𝐇[c']`
  let 𝒦 : AddSubgroup (Strip S.m → UnitAddCircle) :=
    S.configs p ⊓ (actH Φ).ker ⊓ (actH Ψ).ker
  have hmem𝒦 : ∀ x, x ∈ 𝒦 ↔ (x ∈ S.configs p ∧ ShiftPoly.act Φ x = 0) ∧
      ShiftPoly.act Ψ x = 0 := fun x => by
    simp only [𝒦, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, hactH]
  have h𝒦 : 𝒦 ≤ S.torsionConfigs p c' := by
    intro x hx
    obtain ⟨⟨hx1, hx2⟩, -⟩ := (hmem𝒦 x).1 hx
    refine (S.mem_torsionConfigs_iff).2 ⟨hx1, ?_⟩
    have hcx : c • x = 0 := by
      rw [← hΦ' x hx1, ShiftPoly.act_mul, hx2, ShiftPoly.act_zero_right]
    exact (S.zsmul_eq_zero_iff hp hc0 hx1).1 hcx
  have : NeZero c' := ⟨by omega⟩
  have hfin𝒦 : Finite 𝒦 := by
    obtain ⟨e⟩ := S.nonempty_torsionConfigs_addEquiv hp hc'1 hc'p
    have : Finite (S.torsionConfigs p c') := Finite.of_equiv _ e.toEquiv.symm
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective h𝒦)
  -- `Pg = {x ∈ 𝐇[M] : (S^{(T,0)} - 1) x ∈ 𝒦}`
  set M := c' * (p ^ (S.m * T) - 1) with hM
  let Pg : AddSubgroup (Strip S.m → UnitAddCircle) := S.torsionConfigs p M ⊓ 𝒦.comap D
  have hmemPg : ∀ x, x ∈ Pg ↔ x ∈ S.torsionConfigs p M ∧ D x ∈ 𝒦 := fun x => by
    simp only [Pg, AddSubgroup.mem_inf, AddSubgroup.mem_comap]
  -- `Pg → 𝒦`, `x ↦ (S^{(T,0)} - 1) x`, is onto with kernel `𝐇_T`
  let DP : Pg →+ (Strip S.m → UnitAddCircle) := D.comp Pg.subtype
  have hrangeD : DP.range = 𝒦 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ((hmemPg x).1 x.2).2
    · intro hy
      obtain ⟨x, hx, hxy⟩ := S.exists_shift_sub_eq hp hc'1 hc'p hT (h𝒦 hy)
      refine ⟨⟨x, (hmemPg x).2 ⟨hx, ?_⟩⟩, ?_⟩
      · rw [hD, hxy]
        exact hy
      · show D x = y
        rw [hD, hxy]
  have hkerD : Nat.card DP.ker = Nat.card (S.periodicConfigs p T) := by
    have hHT : ∀ x ∈ S.periodicConfigs p T, x ∈ S.torsionConfigs p M := by
      intro x hx
      have h1 := S.periodicConfigs_le_torsionConfigs p T hx
      obtain ⟨hx1, hx2⟩ := (S.mem_torsionConfigs_iff).1 h1
      refine (S.mem_torsionConfigs_iff).2 ⟨hx1, ?_⟩
      rw [hM, mul_smul, hx2, smul_zero]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, (hmemPg y.1).2 ⟨hHT y.1 y.2, ?_⟩⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    · have hx := x.2
      rw [AddMonoidHom.mem_ker] at hx
      have hDx : D x.1.1 = 0 := hx
      rw [hD, sub_eq_zero] at hDx
      exact (S.mem_periodicConfigs_iff).2
        ⟨((S.mem_torsionConfigs_iff).1 ((hmemPg x.1.1).1 x.1.2).1).1, hDx⟩
    · have hy := (S.mem_periodicConfigs_iff).1 y.2
      rw [hD, hy.2, sub_self]
      exact AddSubgroup.zero_mem _
    · rw [AddMonoidHom.mem_ker]
      have hy := (S.mem_periodicConfigs_iff).1 y.2
      show D y.1 = 0
      rw [hD, hy.2, sub_self]
  have hcardP : Nat.card DP.ker * Nat.card 𝒦 = Nat.card Pg := by
    rw [← AddSubgroup.card_ker_mul_card_range DP, hrangeD]
  -- `Pg → 𝐔_T`, `x ↦ (Φ x, Ψ x)`
  let E : Pg →+ FamilyPair (Strip S.m) := ((actH Φ).prod (actH Ψ)).comp Pg.subtype
  have hE : ∀ x : Pg, E x = (ShiftPoly.act Φ x.1, ShiftPoly.act Ψ x.1) := fun _ => rfl
  have hrangeE : E.range ≤ S.UT p A B 𝒯 T := by
    rintro _ ⟨x, rfl⟩
    rw [hE]
    obtain ⟨hxM, hDx⟩ := (hmemPg x.1).1 x.2
    have hxconf := ((S.mem_torsionConfigs_iff).1 hxM).1
    obtain ⟨⟨-, hΦD⟩, hΨD⟩ := (hmem𝒦 _).1 hDx
    have hper : ∀ F : ShiftPoly S.m, ShiftPoly.act F (D x.1) = 0 →
        ShiftPoly.act F x.1 ∈ S.periodicConfigs p T := by
      intro F hF
      refine (S.mem_periodicConfigs_iff).2 ⟨ShiftPoly.act_mem_configurations F hxconf, ?_⟩
      rw [← ShiftPoly.act_shift, show shift (((T : ℤ), (0 : ZMod S.m)) : Strip S.m) x.1 =
        x.1 + D x.1 by rw [hD]; abel, ShiftPoly.act_add_right, hF, add_zero]
    exact AddSubgroup.mem_inf.2 ⟨S.act_Phi_Psi_mem_groupU hτ W hxconf,
      AddSubgroup.mem_prod.2 ⟨hper Φ hΦD, hper Ψ hΨD⟩⟩
  have hkerE : Nat.card E.ker ≤ Nat.card 𝒦 := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1.1, ?_⟩) ?_
    · have hx := x.2
      rw [AddMonoidHom.mem_ker, hE, Prod.mk_eq_zero] at hx
      obtain ⟨hxM, -⟩ := (hmemPg x.1.1).1 x.1.2
      exact (hmem𝒦 _).2 ⟨⟨((S.mem_torsionConfigs_iff).1 hxM).1, hx.1⟩, hx.2⟩
    · intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
  have hfinUT : Finite (S.UT p A B 𝒯 T) := by
    have := S.finite_periodicConfigs hp hT
    refine Finite.of_injective (fun xy : S.UT p A B 𝒯 T =>
      ((⟨xy.1.1, (AddSubgroup.mem_prod.1 (AddSubgroup.mem_inf.1 xy.2).2).1⟩ :
        S.periodicConfigs p T),
      (⟨xy.1.2, (AddSubgroup.mem_prod.1 (AddSubgroup.mem_inf.1 xy.2).2).2⟩ :
        S.periodicConfigs p T))) ?_
    intro a b hab
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
    exact Subtype.ext (Prod.ext hab.1 hab.2)
  have hrangeE' : Nat.card E.range ≤ Nat.card (S.UT p A B 𝒯 T) :=
    AddSubgroup.card_le_of_le hrangeE
  have hcardE := AddSubgroup.card_ker_mul_card_range E
  have hpos : 0 < Nat.card 𝒦 := Nat.card_pos
  rw [← hkerD]
  have h1 : Nat.card DP.ker * Nat.card 𝒦 ≤ Nat.card 𝒦 * Nat.card (S.UT p A B 𝒯 T) := by
    rw [hcardP, ← hcardE]
    exact Nat.mul_le_mul hkerE hrangeE'
  rw [mul_comm (Nat.card 𝒦)] at h1
  exact Nat.le_of_mul_le_mul_right h1 hpos

end StripDatum

end DembowskiOstrom
