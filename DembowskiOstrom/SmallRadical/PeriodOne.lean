module

public import DembowskiOstrom.SmallRadical.Exact

@[expose] public section

/-!
# The group `𝐔_1` is the graph of an admissible exponent (`prop:periodone`)

Write-up: `smallradical.tex`, Section "Configurations of period one" (`sec:periodone`):
`lem:doubling` and `prop:periodone`.

* `S.psiPairs p A B 𝒯` is the set `𝒢 = {(z, z') : (ψ(z), ψ(z')) ∈ 𝐔}` of the proof (a subgroup
  of `(ℤ/N_mℤ)²` by `lem:periodoneiso`(a); it is defined as a set, so that no property of `ψ`
  is needed in the definition).
* `w_m(z) = m(p-1)/2` is written `2 w_m(z) = m (p-1)`.

Proof structure of `prop:periodone`: `PeriodOneHyp.le_ncard_psiPairs` (`eq:Gcount`),
`PeriodOneHyp.scalarElt_mem_psiPairs` (`eq:scalarpairs`),
`PeriodOneHyp.eq_zero_of_zero_mem_psiPairs` (the elements `(0, z')`),
`PeriodOneHyp.exists_psiPairs_eq_graph` (the element `d_m`),
`PeriodOneHyp.isAdmissible_of_psiPairs_eq_graph` ((A1)–(A3) for `d_m`); the two assertions
are `PeriodOneHyp.exists_UT_one_eq_psiGraph` and `mem_groupU_of_UT_one_eq_psiGraph`.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- `{ξ + ξ} = 2{ξ} - ⌊2{ξ}⌋` (write-up: proof of `lem:doubling`). -/
theorem frac_add_self (ξ : UnitAddCircle) : frac (ξ + ξ) = 2 * frac ξ - ⌊2 * frac ξ⌋ := by
  conv_lhs => rw [← coe_frac ξ]
  rw [← AddCircle.coe_add, frac_coe, Int.fract]
  ring_nf

/-- **Doubling** (write-up: `lem:doubling`).  Let `m ≥ 1` be odd and `z ∈ ℤ/N_mℤ`.  Then
`w_m(z)` and `w_m(2z)` are not both equal to `m(p-1)/2`.  (Proof: by `eq:height`,
`w_m(2z)/(p-1) = 2 w_m(z)/(p-1) - k` with `k` the number of `i` with `{p^i ⟨z⟩/N_m} ≥ 1/2`.) -/
theorem not_two_mul_digitSum_eq_and_eq {p m : ℕ} (hp : 2 ≤ p) (hm : Odd m)
    (z : ZMod (p ^ m - 1)) :
    ¬ (2 * digitSum p m z = m * (p - 1) ∧ 2 * digitSum p m (2 * z) = m * (p - 1)) := by
  rintro ⟨h1, h2⟩
  have : NeZero m := ⟨by obtain ⟨k, hk⟩ := hm; omega⟩
  have hs1 := sum_frac_toConfig hp z
  have hs2 := sum_frac_toConfig hp (2 * z)
  have hx : toConfig p m (2 * z) = toConfig p m z + toConfig p m z := by
    rw [two_mul, toConfig_add hp]
  rw [hx] at hs2
  simp only [Pi.add_apply, frac_add_self] at hs2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs1] at hs2
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hc : ∀ w : ℕ, 2 * w = m * (p - 1) → (w : ℝ) / ((p : ℝ) - 1) = m / 2 := by
    intro w hw
    have : ((2 * w : ℕ) : ℝ) = ((m * (p - 1) : ℕ) : ℝ) := by rw [hw]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
    field_simp
    linarith
  rw [hc _ h1, hc _ h2] at hs2
  set K : ℤ := ∑ g : ZMod m, ⌊2 * frac (toConfig p m z g)⌋ with hK
  have hK' : (∑ g : ZMod m, (⌊2 * frac (toConfig p m z g)⌋ : ℝ)) = (K : ℝ) := by
    rw [hK]; push_cast; rfl
  rw [hK'] at hs2
  have h3 : ((2 * K : ℤ) : ℝ) = ((m : ℤ) : ℝ) := by push_cast; linarith
  have h4 : 2 * K = m := by exact_mod_cast h3
  obtain ⟨k, hk⟩ := hm
  omega

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The set `𝒢 = {(z, z') ∈ (ℤ/N_mℤ)² : (ψ(z), ψ(z')) ∈ 𝐔}` (write-up: proof of
`prop:periodone`). -/
def psiPairs (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) :
    Set (ZMod (p ^ S.m - 1) × ZMod (p ^ S.m - 1)) :=
  {zz' | (S.psiConfig p zz'.1, S.psiConfig p zz'.2) ∈ S.groupU p A B 𝒯}

/-- `z ↦ ψ(z)` as an additive homomorphism (write-up: `lem:periodoneiso`(a)). -/
noncomputable def psiHom {p : ℕ} (hp : 2 ≤ p) : ZMod (p ^ S.m - 1) →+ (Strip S.m → UnitAddCircle) :=
  AddMonoidHom.mk' (S.psiConfig p) (S.psiConfig_add hp)

/-- **`𝒢` is a subgroup** (write-up: proof of `prop:periodone`, by `lem:periodoneiso`(a)). -/
theorem exists_addSubgroup_coe_eq_psiPairs {p : ℕ} (hp : 2 ≤ p) (A B : CyclicPoly n)
    (𝒯 : Finset (DOTriple S.m n)) :
    ∃ G : AddSubgroup (ZMod (p ^ S.m - 1) × ZMod (p ^ S.m - 1)),
      (G : Set (ZMod (p ^ S.m - 1) × ZMod (p ^ S.m - 1))) = S.psiPairs p A B 𝒯 := by
  refine ⟨(S.groupU p A B 𝒯).comap ((S.psiHom hp).prodMap (S.psiHom hp)), ?_⟩
  ext ⟨z, z'⟩
  rfl

variable {S} {p : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
  {τℓ : ℕ → DOTriple S.m n} {W n' J₁ : ℕ} {i' j' : ZMod n'}

/-- `(x, y) ∈ 𝐔_1` iff `(x, y) = (ψ(z), ψ(z'))` with `(z, z') ∈ 𝒢` (write-up: proof of
`prop:periodone`). -/
theorem mem_UT_one_iff (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    {xy : FamilyPair (Strip S.m)} :
    xy ∈ S.UT p A B 𝒯 1 ↔ ∃ zz' ∈ S.psiPairs p A B 𝒯,
      xy = (S.psiConfig p zz'.1, S.psiConfig p zz'.2) := by
  constructor
  · intro h
    rw [UT, AddSubgroup.mem_inf, AddSubgroup.mem_prod] at h
    obtain ⟨hU, hx, hy⟩ := h
    obtain ⟨z, hz⟩ := S.exists_psiConfig_eq hp hγ hx
    obtain ⟨z', hz'⟩ := S.exists_psiConfig_eq hp hγ hy
    refine ⟨(z, z'), ?_, ?_⟩
    · show (S.psiConfig p z, S.psiConfig p z') ∈ S.groupU p A B 𝒯
      rw [hz, hz']
      exact hU
    · rw [hz, hz']
  · rintro ⟨⟨z, z'⟩, hzz, rfl⟩
    rw [UT, AddSubgroup.mem_inf, AddSubgroup.mem_prod]
    exact ⟨hzz, S.psiConfig_mem_periodicConfigs hp hγ z, S.psiConfig_mem_periodicConfigs hp hγ z'⟩

/-- **`|𝒢| ≥ N_m`** (write-up: `eq:Gcount` in the proof of `prop:periodone`):
`|𝒢| = |𝐔_1| ≥ |𝐇_1| = N_m`.  Uses `lem:periodoneiso`(a) and `prop:count`(c)
(`card_periodicConfigs_le_card_UT`). -/
theorem PeriodOneHyp.le_ncard_psiPairs (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') :
    p ^ S.m - 1 ≤ (S.psiPairs p A B 𝒯).ncard := by
  have hp : 2 ≤ p := by have := hP.five_le; omega
  have hγ := hP.coprime_gamma
  have h1 := S.card_periodicConfigs_le_card_UT hP.prime hP.primeTriples hP.nonvanishing
    (B := B) (T := 1) le_rfl
  rw [S.card_periodicConfigs_one hp hγ] at h1
  have h2 : Nat.card (S.UT p A B 𝒯 1) = (S.psiPairs p A B 𝒯).ncard := by
    rw [← Nat.card_coe_set_eq]
    symm
    let f : S.psiPairs p A B 𝒯 → S.UT p A B 𝒯 1 := fun zz =>
      ⟨(S.psiConfig p zz.1.1, S.psiConfig p zz.1.2), (mem_UT_one_iff hp hγ).mpr ⟨zz.1, zz.2, rfl⟩⟩
    apply Nat.card_eq_of_bijective f
    refine ⟨fun a b hab => ?_, fun xy => ?_⟩
    · have := congrArg Subtype.val hab
      simp only [f, Prod.mk.injEq] at this
      exact Subtype.ext (Prod.ext (S.psiConfig_injective hp hγ this.1)
        (S.psiConfig_injective hp hγ this.2))
    · obtain ⟨zz, hzz, hxy⟩ := (mem_UT_one_iff hp hγ).mp xy.2
      exact ⟨⟨zz, hzz⟩, Subtype.ext hxy.symm⟩
  omega

/-- **Constant configurations** (write-up: `eq:scalarpairs` in the proof of
`prop:periodone`): `(s_k, s_{2k}) ∈ 𝒢` for every integer `k`.  Uses a triple of `𝒯` (which is
nonempty by (H2) and (P2)), `lem:periodoneiso`(d) and `triplePair_mem_groupU`. -/
theorem PeriodOneHyp.scalarElt_mem_psiPairs
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') (k : ℤ) :
    (scalarElt p S.m k, scalarElt p S.m (2 * k)) ∈ S.psiPairs p A B 𝒯 := by
  have hp : 2 ≤ p := by have := hP.five_le; omega
  have hγ := hP.coprime_gamma
  obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd (by have := hP.one_lt_m; omega : S.m ≠ 1)
  have hℓ' : ℓ ∈ S.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓm, S.m_pos.ne'⟩
  obtain ⟨hτ, -, -⟩ := hP.primeTriples ℓ hℓ'
  set x := S.psiConfig p (scalarElt p S.m k) with hx
  have hconst : ∀ g, x g = (((k : ℝ) / ((p : ℝ) - 1) : ℝ) : UnitAddCircle) :=
    fun g => S.psiConfig_scalarElt hp k g
  have hshift : ∀ g', shift g' x = x := fun g' => funext fun g => by
    simp only [shift, hconst]
  have hmem := S.triplePair_mem_groupU A B hτ
    (S.psiConfig_mem_periodicConfigs hp hγ (scalarElt p S.m k)).1 (hshift _)
  rw [S.act_liftPoly_Q, hshift, hshift] at hmem
  have h2 : x + x = S.psiConfig p (scalarElt p S.m (2 * k)) := by
    funext g
    rw [Pi.add_apply, hconst, S.psiConfig_scalarElt hp, ← AddCircle.coe_add]
    congr 1
    push_cast
    ring
  show (x, S.psiConfig p (scalarElt p S.m (2 * k))) ∈ S.groupU p A B 𝒯
  rw [← h2]
  exact hmem

/-- `s_a + s_b = s_{a+b}` (write-up: proof of `prop:periodone`). -/
theorem scalarElt_add (p m : ℕ) (a b : ℤ) :
    scalarElt p m a + scalarElt p m b = scalarElt p m (a + b) := by
  unfold scalarElt
  push_cast
  ring

/-- `-s_a = s_{-a}` (write-up: proof of `prop:periodone`). -/
theorem scalarElt_neg (p m : ℕ) (a : ℤ) : -scalarElt p m a = scalarElt p m (-a) := by
  unfold scalarElt
  push_cast
  ring

/-- `s_{p-1} = 0` (write-up: proof of `prop:periodone`). -/
theorem scalarElt_sub_one_eq_zero {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    scalarElt p m ((p : ℤ) - 1) = 0 := by
  unfold scalarElt
  have hdvd : p - 1 ∣ p ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 m
  have h1 : ((p : ℤ) - 1) * (((p ^ m - 1) / (p - 1) : ℕ) : ℤ) = ((p ^ m - 1 : ℕ) : ℤ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [h1, Int.cast_natCast, ZMod.natCast_self]

/-- `⟨s_k⟩ = k N_m/(p-1)` for `0 ≤ k ≤ p - 2` (write-up: `lem:periodoneiso`(d)). -/
theorem val_scalarElt {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) {k : ℕ} (hk : k ≤ p - 2) :
    (scalarElt p m k).val = k * ((p ^ m - 1) / (p - 1)) := by
  have hdvd : p - 1 ∣ p ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 m
  have hN : 0 < p ^ m - 1 := pow_sub_one_pos hp hm
  obtain ⟨q, hq⟩ : ∃ q, q = (p ^ m - 1) / (p - 1) := ⟨_, rfl⟩
  have hqN : q * (p - 1) = p ^ m - 1 := by rw [hq]; exact Nat.div_mul_cancel hdvd
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hqN; omega
    · exact h
  have hlt : k * q < p ^ m - 1 := by
    rw [← hqN]
    calc k * q < (p - 1) * q := Nat.mul_lt_mul_of_pos_right (show k < p - 1 by omega) hqpos
      _ = q * (p - 1) := mul_comm _ _
  rw [← hq]
  unfold scalarElt
  rw [← hq, show ((k : ℤ) * (q : ℤ)) = ((k * q : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
    ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **The elements `(0, z')` of `𝒢`** (write-up: step "The elements `(0, z')`" in the proof of
`prop:periodone`): `(0, z') ∈ 𝒢` only if `z' = 0`.  Uses `prop:exact`, `eq:rot`,
`lem:doubling`, `eq:scalarpairs` and `lem:periodoneiso`(d) (with `p ≥ 5`). -/
theorem PeriodOneHyp.eq_zero_of_zero_mem_psiPairs
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') {z' : ZMod (p ^ S.m - 1)}
    (h : ((0 : ZMod (p ^ S.m - 1)), z') ∈ S.psiPairs p A B 𝒯) : z' = 0 := by
  by_contra hz'
  have hp5 := hP.five_le
  have hp : 2 ≤ p := by omega
  have hm := S.m_pos
  obtain ⟨G, hG⟩ := S.exists_addSubgroup_coe_eq_psiPairs hp A B 𝒯
  have hmemG : ∀ zz, zz ∈ S.psiPairs p A B 𝒯 ↔ zz ∈ G := fun zz => by rw [← hG]; rfl
  have hGU : ∀ z z' : ZMod (p ^ S.m - 1), (z, z') ∈ G →
      (S.psiConfig p z, S.psiConfig p z') ∈ S.groupU p A B 𝒯 := by
    intro z z' hzz
    rw [← SetLike.mem_coe, hG] at hzz
    exact hzz
  have h0 : digitSum p S.m 0 = 0 := by rw [digitSum, ZMod.val_zero, Nat.digits_zero, List.sum_nil]
  have key : ∀ w : ZMod (p ^ S.m - 1), w ≠ 0 → ((0 : ZMod (p ^ S.m - 1)), w) ∈ G →
      2 * digitSum p S.m w = S.m * (p - 1) := by
    intro w hw hwG
    have h1 := hP.le_two_mul_digitSum_add (z := 0) (z' := w) (Or.inr hw) (hGU _ _ hwG)
    have hnegG : ((0 : ZMod (p ^ S.m - 1)), -w) ∈ G := by
      have := G.neg_mem hwG
      rwa [Prod.neg_mk, neg_zero] at this
    have h2 := hP.le_two_mul_digitSum_add (z := 0) (z' := -w) (Or.inr (neg_ne_zero.mpr hw))
      (hGU _ _ hnegG)
    rw [neg_neg] at h2
    have h3 := digitSum_neg hp hm hw
    omega
  have hz'G := (hmemG _).mp h
  have hw1 := key z' hz' hz'G
  by_cases h2z : 2 * z' = 0
  · -- `z' = s_r` with `p - 1 = 2 r`
    obtain ⟨r, hr⟩ : ∃ r, p - 1 = 2 * r := by
      obtain ⟨k, hk⟩ := hP.odd
      exact ⟨k, by omega⟩
    have hN : 0 < p ^ S.m - 1 := pow_sub_one_pos hp hm
    have : NeZero (p ^ S.m - 1) := ⟨hN.ne'⟩
    set q := (p ^ S.m - 1) / (p - 1) with hq
    have hdvd : p - 1 ∣ p ^ S.m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 S.m
    have hqN : q * (p - 1) = p ^ S.m - 1 := Nat.div_mul_cancel hdvd
    have hval : z'.val = r * q := by
      have h1 : ((2 * z'.val : ℕ) : ZMod (p ^ S.m - 1)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact h2z
      rw [ZMod.natCast_eq_zero_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have hlt := ZMod.val_lt z'
      have hpos : 0 < z'.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero z').mpr hz')
      have hc1 : c = 1 := by
        rcases Nat.lt_or_ge c 2 with h | h
        · rcases Nat.lt_or_ge c 1 with h' | h'
          · have : c = 0 := by omega
            rw [this, mul_zero] at hc
            omega
          · omega
        · have : (p ^ S.m - 1) * 2 ≤ (p ^ S.m - 1) * c := Nat.mul_le_mul_left _ h
          omega
      rw [hc1, mul_one] at hc
      have : 2 * z'.val = 2 * (r * q) := by rw [hc, ← hqN, hr]; ring
      omega
    have hzr : z' = scalarElt p S.m r := by
      apply ZMod.val_injective
      rw [hval, val_scalarElt hp hm (by omega), ← hq]
    have hs := hP.scalarElt_mem_psiPairs 1
    have hsum : (scalarElt p S.m 1, scalarElt p S.m (2 * 1) + z') ∈ G := by
      have := G.add_mem ((hmemG _).mp hs) hz'G
      rwa [Prod.mk_add_mk, add_zero] at this
    rw [hzr, scalarElt_add] at hsum
    have hw0 : digitSum p S.m (scalarElt p S.m 1) = S.m * 1 := by
      have := digitSum_scalarElt (p := p) (m := S.m) (by omega) hm (k := 1) (by omega)
      simpa using this
    have hs1 : scalarElt p S.m 1 ≠ 0 := by
      intro h1
      rw [h1, h0] at hw0
      omega
    have hexact := hP.le_two_mul_digitSum_add (z := scalarElt p S.m 1)
      (z' := scalarElt p S.m (2 * 1 + (r : ℤ))) (Or.inl hs1) (hGU _ _ hsum)
    have hneg : -scalarElt p S.m (2 * 1 + (r : ℤ)) = scalarElt p S.m ((r - 2 : ℕ) : ℤ) := by
      rw [scalarElt_neg, ← add_zero (scalarElt p S.m _),
        ← scalarElt_sub_one_eq_zero (p := p) (by omega) S.m, scalarElt_add]
      congr 1
      have hr2 : 2 ≤ r := by omega
      have : (p : ℤ) = 2 * r + 1 := by omega
      push_cast [Nat.cast_sub hr2]
      omega
    rw [hneg] at hexact
    have hw2 := digitSum_scalarElt (p := p) (m := S.m) (by omega) hm (k := r - 2) (by omega)
    rw [hw0, hw2] at hexact
    have : S.m * (p - 1) = S.m * 2 * r := by rw [hr]; ring
    have h3 : S.m * 1 + S.m * (r - 2) = S.m * (r - 1) := by
      rw [← mul_add]; congr 1; omega
    rw [h3] at hexact
    have h4 : 2 * (S.m * (r - 1)) + 2 * S.m = S.m * 2 * r := by
      have : r - 1 + 1 = r := by omega
      calc 2 * (S.m * (r - 1)) + 2 * S.m = 2 * S.m * (r - 1 + 1) := by ring
        _ = S.m * 2 * r := by rw [this]; ring
    omega
  · have h2G : ((0 : ZMod (p ^ S.m - 1)), 2 * z') ∈ G := by
      have := G.add_mem hz'G hz'G
      simpa [two_mul] using this
    exact not_two_mul_digitSum_eq_and_eq hp hP.odd_m z' ⟨hw1, key (2 * z') h2z h2G⟩

/-- **The element `d_m`** (write-up: step "The element `d_m`" in the proof of
`prop:periodone`): `𝒢` is the graph of multiplication by some `d_m ∈ ℤ/N_mℤ` (the projection
`(z, z') ↦ z` is injective on the subgroup `𝒢`, hence bijective by `eq:Gcount`, and every
endomorphism of the cyclic group `ℤ/N_mℤ` is a multiplication). -/
theorem PeriodOneHyp.exists_psiPairs_eq_graph
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') :
    ∃ dm : ZMod (p ^ S.m - 1), S.psiPairs p A B 𝒯 = {zz' | zz'.2 = dm * zz'.1} := by
  classical
  have hp : 2 ≤ p := by have := hP.five_le; omega
  have hN : 0 < p ^ S.m - 1 := pow_sub_one_pos hp S.m_pos
  have : NeZero (p ^ S.m - 1) := ⟨hN.ne'⟩
  obtain ⟨G, hG⟩ := S.exists_addSubgroup_coe_eq_psiPairs hp A B 𝒯
  have hmemG : ∀ zz, zz ∈ S.psiPairs p A B 𝒯 ↔ zz ∈ G := fun zz => by rw [← hG]; rfl
  -- the projection to the first coordinate is injective on `𝒢`
  have huniq : ∀ z z₁ z₂ : ZMod (p ^ S.m - 1), (z, z₁) ∈ G → (z, z₂) ∈ G → z₁ = z₂ := by
    intro z z₁ z₂ h1 h2
    have h3 := G.sub_mem h1 h2
    rw [Prod.mk_sub_mk, sub_self] at h3
    exact sub_eq_zero.mp (hP.eq_zero_of_zero_mem_psiPairs ((hmemG _).mpr h3))
  have hinj : Set.InjOn Prod.fst (G : Set (ZMod (p ^ S.m - 1) × ZMod (p ^ S.m - 1))) := by
    rintro ⟨a, a'⟩ ha ⟨b, b'⟩ hb hab
    simp only at hab
    subst hab
    rw [huniq a a' b' ha hb]
  -- and surjective, by `eq:Gcount`
  have himg : Prod.fst '' (G : Set (ZMod (p ^ S.m - 1) × ZMod (p ^ S.m - 1))) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, Nat.card_zmod, hinj.ncard_image, hG]
    exact hP.le_ncard_psiPairs
  have hsurj : ∀ z, ∃ z', (z, z') ∈ G := by
    intro z
    have hz : z ∈ Prod.fst '' (G : Set (ZMod (p ^ S.m - 1) × ZMod (p ^ S.m - 1))) := by
      rw [himg]; trivial
    obtain ⟨⟨a, a'⟩, ha, rfl⟩ := hz
    exact ⟨a', ha⟩
  choose f hf using hsurj
  have hadd : ∀ a b, f (a + b) = f a + f b := fun a b =>
    huniq _ _ _ (hf (a + b)) (by have := G.add_mem (hf a) (hf b); rwa [Prod.mk_add_mk] at this)
  let F : ZMod (p ^ S.m - 1) →+ ZMod (p ^ S.m - 1) := AddMonoidHom.mk' f hadd
  have hf1 : ∀ z, f z = f 1 * z := by
    intro z
    have h1 : z = z.val • (1 : ZMod (p ^ S.m - 1)) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have h2 : f (z.val • (1 : ZMod (p ^ S.m - 1))) = z.val • f 1 := map_nsmul F z.val 1
    conv_lhs => rw [h1]
    rw [h2, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  refine ⟨f 1, ?_⟩
  ext ⟨z, z'⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    rw [huniq z z' (f z) ((hmemG _).mp h) (hf z), hf1]
  · intro h
    rw [h, ← hf1]
    exact (hmemG _).mpr (hf z)

/-- In `ℤ/N_mℤ`, `(N/g) · a ≡ 0` when `g = gcd(⟨a⟩, N)` (write-up: proof of `prop:periodone`,
(A2)). -/
theorem mul_natCast_div_gcd_eq_zero {N : ℕ} [NeZero N] (a : ZMod N) :
    a * ((N / Nat.gcd a.val N : ℕ) : ZMod N) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd a.val N := ⟨_, rfl⟩
  rw [← hg]
  have hg1 : g ∣ a.val := hg ▸ Nat.gcd_dvd_left _ _
  have hg2 : g ∣ N := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨c, hc⟩ := hg1
  calc a * ((N / g : ℕ) : ZMod N) = ((a.val : ℕ) : ZMod N) * ((N / g : ℕ) : ZMod N) := by
        rw [ZMod.natCast_zmod_val]
    _ = ((a.val * (N / g) : ℕ) : ZMod N) := by push_cast; ring
    _ = 0 := by
        rw [ZMod.natCast_eq_zero_iff, hc, mul_comm g c, mul_assoc, Nat.mul_div_cancel' hg2]
        exact dvd_mul_left _ _

/-- **`d_m` is admissible** (write-up: verification of (A1)–(A3) in the proof of
`prop:periodone`): (A1) from `d_m s_1 = s_2` (`eq:scalarpairs`), (A3) from `prop:exact`,
(A2) from (A3), `eq:rot` and `lem:doubling`. -/
theorem PeriodOneHyp.isAdmissible_of_psiPairs_eq_graph
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') {dm : ZMod (p ^ S.m - 1)}
    (hdm : S.psiPairs p A B 𝒯 = {zz' | zz'.2 = dm * zz'.1}) : IsAdmissible p S.m dm := by
  have hp5 := hP.five_le
  have hp : 2 ≤ p := by omega
  have hm := S.m_pos
  have hN : 0 < p ^ S.m - 1 := pow_sub_one_pos hp hm
  have : NeZero (p ^ S.m - 1) := ⟨hN.ne'⟩
  have hgraph : ∀ z : ZMod (p ^ S.m - 1),
      (S.psiConfig p z, S.psiConfig p (dm * z)) ∈ S.groupU p A B 𝒯 := by
    intro z
    have : (z, dm * z) ∈ S.psiPairs p A B 𝒯 := by rw [hdm]; rfl
    exact this
  -- (A3)
  have hA3 : SatisfiesA3 p S.m dm := fun z hz =>
    hP.le_two_mul_digitSum_add (z := z) (z' := dm * z) (Or.inl hz) (hgraph z)
  -- (A1)
  obtain ⟨q, hq⟩ : ∃ q, q = (p ^ S.m - 1) / (p - 1) := ⟨_, rfl⟩
  have hdvd : p - 1 ∣ p ^ S.m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 S.m
  have hqN : q * (p - 1) = p ^ S.m - 1 := by rw [hq]; exact Nat.div_mul_cancel hdvd
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hqN; omega
    · exact h
  have hs := hP.scalarElt_mem_psiPairs 1
  rw [hdm] at hs
  simp only [Set.mem_ofPred_eq] at hs
  have hdiv : ((p - 1 : ℕ) : ℤ) ∣ (dm.val : ℤ) - 2 := by
    unfold scalarElt at hs
    rw [← hq] at hs
    have hs' : dm * (q : ZMod (p ^ S.m - 1)) = 2 * (q : ZMod (p ^ S.m - 1)) := by
      push_cast at hs
      linear_combination -hs
    have h1 : (((dm.val * q : ℕ) : ℤ) : ZMod (p ^ S.m - 1)) = ((2 * q : ℕ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hs'
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : ((q : ℤ) * ((p - 1 : ℕ) : ℤ)) ∣ (q : ℤ) * (2 - (dm.val : ℤ)) := by
      have : ((q : ℤ) * ((p - 1 : ℕ) : ℤ)) = ((p ^ S.m - 1 : ℕ) : ℤ) := by rw [← hqN]; push_cast; ring
      rw [this]
      convert h1 using 1
      push_cast
      ring
    have h3 := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hqpos.ne') h2
    rw [← dvd_neg]
    convert h3 using 1
    ring
  have hA1 : SatisfiesA1 p S.m dm := by
    unfold SatisfiesA1
    have : ((dm.val : ℤ) : ZMod (p - 1)) = ((2 : ℤ) : ZMod (p - 1)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
      exact hdiv
    exact_mod_cast this
  -- (A2): every `z` with `dm z = 0` has `2 z = 0`
  have hker : ∀ z : ZMod (p ^ S.m - 1), dm * z = 0 → 2 * z = 0 := by
    have h0 : digitSum p S.m 0 = 0 := by rw [digitSum, ZMod.val_zero, Nat.digits_zero, List.sum_nil]
    have hw : ∀ w : ZMod (p ^ S.m - 1), w ≠ 0 → dm * w = 0 → 2 * digitSum p S.m w = S.m * (p - 1) := by
      intro w hw hdw
      have h1 := hA3 w hw
      have h2 := hA3 (-w) (neg_ne_zero.mpr hw)
      rw [hdw, neg_zero, h0, add_zero] at h1
      rw [mul_neg, hdw, neg_zero, neg_zero, h0, add_zero] at h2
      have h3 := digitSum_neg hp hm hw
      omega
    intro z hz
    by_contra h2z
    have hz0 : z ≠ 0 := by rintro rfl; exact h2z (mul_zero 2)
    have hdz2 : dm * (2 * z) = 0 := by rw [mul_left_comm, hz, mul_zero]
    exact not_two_mul_digitSum_eq_and_eq hp hP.odd_m z ⟨hw z hz0 hz, hw (2 * z) h2z hdz2⟩
  have hA2 : SatisfiesA2 p S.m dm := by
    unfold SatisfiesA2
    set g := Nat.gcd dm.val (p ^ S.m - 1) with hg
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hN
    -- `2 ∣ g`
    have hodd := hP.odd
    have h2N : 2 ∣ p ^ S.m - 1 := by
      have : Odd (p ^ S.m) := hodd.pow
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
    have h2d : 2 ∣ dm.val := by
      obtain ⟨k, hk⟩ := hodd
      have h2p : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := ⟨k, by push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; omega⟩
      have := h2p.trans hdiv
      have h3 : (2 : ℤ) ∣ (dm.val : ℤ) := by
        have := dvd_add this (dvd_refl (2 : ℤ))
        simpa using this
      exact_mod_cast h3
    have h2g : 2 ∣ g := Nat.dvd_gcd h2d h2N
    -- `g ∣ 2`
    have hz0 := mul_natCast_div_gcd_eq_zero dm
    rw [← hg] at hz0
    have h2z := hker _ hz0
    have h3 : ((2 * ((p ^ S.m - 1) / g) : ℕ) : ZMod (p ^ S.m - 1)) = 0 := by
      push_cast; exact h2z
    rw [ZMod.natCast_eq_zero_iff] at h3
    have hgN : g * ((p ^ S.m - 1) / g) = p ^ S.m - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hpos : 0 < (p ^ S.m - 1) / g := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right _ _)) hgpos
    have h3' : g * ((p ^ S.m - 1) / g) ∣ 2 * ((p ^ S.m - 1) / g) := by rw [hgN]; exact h3
    have hg2 : g ∣ 2 := Nat.dvd_of_mul_dvd_mul_right hpos h3'
    exact Nat.dvd_antisymm hg2 h2g
  exact ⟨hA1, hA2, hA3⟩

/-- **`𝐔_1` is the graph of an admissible exponent** (write-up:
`prop:periodone`, first assertion).  Under the hypotheses of `sec:periodone` there is an
admissible exponent `d_m ∈ ℤ/N_mℤ` with `𝐔_1 = {(ψ(z), ψ(d_m z)) : z ∈ ℤ/N_mℤ}`.  (Used in
`prop:twisted`.) -/
theorem PeriodOneHyp.exists_UT_one_eq_psiGraph
    (hP : S.PeriodOneHyp p d A B 𝒯 τℓ W n' J₁ i' j') :
    ∃ dm : ZMod (p ^ S.m - 1), IsAdmissible p S.m dm ∧
      (S.UT p A B 𝒯 1 : Set (FamilyPair (Strip S.m))) =
        Set.range fun z => (S.psiConfig p z, S.psiConfig p (dm * z)) := by
  have hp : 2 ≤ p := by have := hP.five_le; omega
  obtain ⟨dm, hdm⟩ := hP.exists_psiPairs_eq_graph
  refine ⟨dm, hP.isAdmissible_of_psiPairs_eq_graph hdm, ?_⟩
  ext xy
  rw [SetLike.mem_coe, mem_UT_one_iff hp hP.coprime_gamma, hdm]
  constructor
  · rintro ⟨⟨z, z'⟩, hzz, rfl⟩
    simp only [Set.mem_ofPred_eq] at hzz
    exact ⟨z, by rw [hzz]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, dm * z), rfl, rfl⟩

/-- **The graph of a sum of two shifts on `𝐇_1`** (write-up: `prop:periodone`,
second assertion).  If `𝐔_1 = {(ψ(z), ψ(d_m z))}` and `d_m = p^i + p^j` with `i, j ∈ ℤ/mℤ`,
then `(x, S^{(0,γ i)} x + S^{(0,γ j)} x) ∈ 𝐔` for all `x ∈ 𝐇_1`.  Uses
`lem:periodoneiso`(a)(b).  (Used in `prop:twisted` for condition (b) of `lem:tripling`.) -/
theorem mem_groupU_of_UT_one_eq_psiGraph (hp : 2 ≤ p) (hγ : IsCoprime S.γ (S.m : ℤ))
    {dm : ZMod (p ^ S.m - 1)}
    (hdm : (S.UT p A B 𝒯 1 : Set (FamilyPair (Strip S.m))) =
      Set.range fun z => (S.psiConfig p z, S.psiConfig p (dm * z)))
    {i j : ZMod S.m}
    (hij : dm = (p : ZMod (p ^ S.m - 1)) ^ i.val + (p : ZMod (p ^ S.m - 1)) ^ j.val)
    {x : Strip S.m → UnitAddCircle} (hx : x ∈ S.periodicConfigs p 1) :
    (x, shift ((0 : ℤ), (S.γ : ZMod S.m) * i) x + shift ((0 : ℤ), (S.γ : ZMod S.m) * j) x) ∈
      S.groupU p A B 𝒯 := by
  obtain ⟨z, rfl⟩ := S.exists_psiConfig_eq hp hγ hx
  have h1 : (S.psiConfig p z, S.psiConfig p (dm * z)) ∈ S.UT p A B 𝒯 1 := by
    rw [← SetLike.mem_coe, hdm]
    exact ⟨z, rfl⟩
  have h2 := (AddSubgroup.mem_inf.mp h1).1
  have e : ∀ k : ZMod S.m, shift ((0 : ℤ), (S.γ : ZMod S.m) * k) (S.psiConfig p z) =
      S.psiConfig p ((p : ZMod (p ^ S.m - 1)) ^ k.val * z) := by
    intro k
    rw [S.shift_psiConfig hp]
    congr 3
    simp only
    rw [← mul_assoc, mul_comm S.gammaInv, S.gamma_mul_gammaInv hγ, one_mul]
  rw [e, e, ← S.psiConfig_add hp, ← add_mul, ← hij]
  exact h2

end StripDatum

end DembowskiOstrom
