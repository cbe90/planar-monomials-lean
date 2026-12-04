module

public import DembowskiOstrom.Strip.Characters
public import DembowskiOstrom.Strip.SparseSum
public import DembowskiOstrom.Strip.Kummer

@[expose] public section

/-!
# The lift does not vanish at primitive pairs

Write-up: `strip.tex`, Section "Counting" (`sec:counting`): `prop:primitive`.

The proof of `prop:primitive` is split into two steps through the rational numbers
`f_{i,s} = ∑ F_g p^{q_g}`, the sum over the `g` in the support of a shift polynomial `F` with
`g = ϱ_g + q_g σ`, `ϱ_g = (i, s)` (`lem:rho`(c); `q_g = S.quot g`, `ϱ_g = S.rep g`).  The
family `(f_{i,s})` is `S.repCoeff p F : S.Rep → ℚ`; for `F = A^*` these are the numbers of the
proof of `prop:primitive`, and for general `F` those of the proof of `lem:conjugate`
(smallradical.tex).  Since `ϑ^e = p ζ^{-γ}`, `χ_{ϑ,ζ}(F) = ∑_{i<e} ϑ^i ∑_s f_{i,s} ζ^s`
(`chi_eq_sum_repCoeff`).
-/

namespace DembowskiOstrom

open CyclicPoly

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The rational numbers `f_{i,s} = ∑_{g : S.rep g = (i,s)} F_g p^{q_g}` (`q_g = S.quot g` may be
negative) (write-up: proofs of `prop:primitive` and of `lem:conjugate`). -/
noncomputable def repCoeff (p : ℕ) (F : ShiftPoly S.m) : S.Rep → ℚ :=
  fun ϱ => F.coeff.sum fun g c =>
    if S.rep g = ϱ then (c : ℚ) * (p : ℚ) ^ S.quot g else 0

/-- **`χ(F)` in terms of the `f_{i,s}`** (write-up: step in the proof of
`prop:primitive`; also used in smallradical.tex, `lem:conjugate`): for `(ϑ, ζ) ∈ Ω`,
`χ_{ϑ,ζ}(F) = ∑_{i<e} ϑ^i ∑_s f_{i,s} ζ^s`. -/
theorem chi_eq_sum_repCoeff {p : ℕ} (hp : p.Prime) (F : ShiftPoly S.m) {ω : ℂ × ℂ}
    (hω : ω ∈ S.pairs p) :
    ShiftPoly.chi ω F =
      ∑ ϱ : S.Rep, (S.repCoeff p F ϱ : ℂ) * ω.1 ^ (ϱ.1 : ℕ) * ω.2 ^ ϱ.2.val := by
  classical
  obtain ⟨hζ, hϑ⟩ := (S.mem_pairs p ω).1 hω
  have hϑ0 := S.fst_ne_zero_of_mem_pairs hp hω
  have hζ0 : ω.2 ≠ 0 := fun h => by
    rw [h, zero_pow S.m_pos.ne'] at hζ
    exact zero_ne_one hζ
  -- `ϑ^u ζ^v = p^q ϑ^i ζ^s` for `(u, v) = (i, s) + q σ`
  have hterm : ∀ g : Strip S.m, ω.1 ^ g.1 * ω.2 ^ g.2.val =
      (p : ℂ) ^ S.quot g * ω.1 ^ ((S.rep g).1 : ℕ) * ω.2 ^ (S.rep g).2.val := by
    intro g
    have hg := S.repEmb_rep_add_quot_smul g
    have h1 : g.1 = (((S.rep g).1 : ℕ) : ℤ) + S.quot g * S.e := by
      conv_lhs => rw [← hg]
      simp [repEmb, σ]
    have h2 : g.2 = (S.rep g).2 + (S.quot g : ZMod S.m) * (S.γ : ZMod S.m) := by
      conv_lhs => rw [← hg]
      simp [repEmb, σ]
    have e1 : ω.1 ^ g.1 = ω.1 ^ (((S.rep g).1 : ℕ)) * (ω.1 ^ S.e) ^ S.quot g := by
      rw [h1, zpow_add₀ hϑ0, zpow_natCast, mul_comm (S.quot g), zpow_mul, zpow_natCast]
    have e2 : ω.2 ^ g.2.val = ω.2 ^ (S.rep g).2.val * (ω.2 ^ S.γ) ^ S.quot g := by
      rw [ShiftPoly.pow_val_eq_zpow hζ (k := ((S.rep g).2.val : ℤ) + S.γ * S.quot g), zpow_add₀ hζ0,
        zpow_natCast, zpow_mul]
      rw [h2]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [e1, e2, ← hϑ, mul_zpow]
    ring
  have hcoe : ∀ ϱ : S.Rep, (S.repCoeff p F ϱ : ℂ) = ∑ g ∈ F.coeff.support,
      if S.rep g = ϱ then (F.coeff g : ℂ) * (p : ℂ) ^ S.quot g else 0 := by
    intro ϱ
    rw [repCoeff, Finsupp.sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  have hR : ∑ ϱ : S.Rep, (S.repCoeff p F ϱ : ℂ) * ω.1 ^ (ϱ.1 : ℕ) * ω.2 ^ ϱ.2.val =
      ∑ g ∈ F.coeff.support, (F.coeff g : ℂ) * (p : ℂ) ^ S.quot g *
        ω.1 ^ ((S.rep g).1 : ℕ) * ω.2 ^ (S.rep g).2.val := by
    simp_rw [hcoe, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (S.rep g)]
    · simp
    · intro ϱ _ hne
      simp [Ne.symm hne]
    · simp
  rw [hR, ShiftPoly.chi, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_assoc, hterm g]
  ring

/-- **If all `f_{i,s}` vanish, then `F(p) = 0`** (write-up: last step of the proof of
`prop:primitive`, for `F = A^*`): `F(p) = ∑_{i,s} f̄_{i,s} p^{α i + h s}` in `ℤ/N_nℤ`, where `f̄`
is the image of `f` under `ℤ[1/p] → ℤ/N_nℤ`. -/
theorem shiftValue_eq_zero_of_repCoeff_eq_zero {p : ℕ} (hp : p.Prime) (F : ShiftPoly S.m)
    (hf : ∀ ϱ, S.repCoeff p F ϱ = 0) : S.shiftValue p F = 0 := by
  classical
  have : NeZero n := ⟨S.n_pos.ne'⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- a power `p^K` clearing the denominators
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ g ∈ F.coeff.support, 0 ≤ S.quot g + K := by
    refine ⟨∑ g ∈ F.coeff.support, (S.quot g).natAbs, fun g hg => ?_⟩
    have h1 := Finset.single_le_sum (f := fun g => (S.quot g).natAbs) (fun _ _ => Nat.zero_le _) hg
    have h2 : ((S.quot g).natAbs : ℤ) ≤ ((∑ g ∈ F.coeff.support, (S.quot g).natAbs : ℕ) : ℤ) := by
      exact_mod_cast h1
    have h3 : -(S.quot g) ≤ ((S.quot g).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs _
    linarith
  -- the integers `p^K f_ϱ` vanish
  have hint : ∀ ϱ : S.Rep, ∑ g ∈ F.coeff.support,
      (if S.rep g = ϱ then F.coeff g * (p : ℤ) ^ (S.quot g + K).toNat else 0) = 0 := by
    intro ϱ
    have h : (((∑ g ∈ F.coeff.support,
        (if S.rep g = ϱ then F.coeff g * (p : ℤ) ^ (S.quot g + K).toNat else 0) : ℤ)) : ℚ) =
        (p : ℚ) ^ K * S.repCoeff p F ϱ := by
      rw [repCoeff, Finsupp.sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun g hg => ?_
      split_ifs
      · have hq := hK g hg
        rw [show ((p : ℚ) ^ (S.quot g + K).toNat) = (p : ℚ) ^ ((S.quot g + K : ℤ)) by
          rw [← zpow_natCast, Int.toNat_of_nonneg hq], zpow_add₀ hp0, zpow_natCast]
        ring
      · rw [mul_zero]
    rw [hf ϱ, mul_zero] at h
    exact_mod_cast h
  have hpn : (p : ZMod (p ^ n - 1)) ^ n = 1 := CyclicPoly.p_pow_n_eq_one hp.pos
  have hpow : ∀ a b : ℕ, (a : ZMod n) = (b : ZMod n) →
      (p : ZMod (p ^ n - 1)) ^ a = (p : ZMod (p ^ n - 1)) ^ b := by
    intro a b hab
    rw [pow_eq_pow_mod a hpn, pow_eq_pow_mod b hpn]
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rw [hab]
  -- `p^K F(p) = ∑_ϱ (p^K f_ϱ) p^{ρ(ϱ)} = 0`
  have hterm : ∀ g ∈ F.coeff.support, (p : ZMod (p ^ n - 1)) ^ K *
      ((F.coeff g : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (S.ρ g).val) =
      ((F.coeff g * (p : ℤ) ^ (S.quot g + K).toNat : ℤ) : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ (S.ρ (S.repEmb (S.rep g))).val := by
    intro g hg
    push_cast
    rw [mul_left_comm, mul_assoc, ← pow_add, ← pow_add]
    congr 1
    apply hpow
    have hdec := S.repEmb_rep_add_quot_smul g
    have hρ : S.ρ g = S.ρ (S.repEmb (S.rep g)) + (S.quot g : ZMod n) := by
      conv_lhs => rw [← hdec]
      rw [map_add, map_zsmul, S.rho_sigma, zsmul_one]
    have hq : (((S.quot g + K).toNat : ℕ) : ZMod n) = ((S.quot g + K : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hK g hg)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq, hρ]
    push_cast
    ring
  have hkey : (p : ZMod (p ^ n - 1)) ^ K * S.shiftValue p F = 0 := by
    rw [shiftValue, Finsupp.sum, Finset.mul_sum, Finset.sum_congr rfl hterm,
      ← Finset.sum_fiberwise (s := F.coeff.support) (g := S.rep)]
    refine Finset.sum_eq_zero fun ϱ _ => ?_
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.1 hg).2]), ← Finset.sum_mul,
      ← Int.cast_sum, Finset.sum_filter, hint ϱ, Int.cast_zero, zero_mul]
  have hunit : IsUnit ((p : ZMod (p ^ n - 1)) ^ K) := by
    apply IsUnit.pow
    refine IsUnit.of_mul_eq_one ((p : ZMod (p ^ n - 1)) ^ (n - 1)) ?_
    rw [← pow_succ', Nat.sub_add_cancel S.n_pos, hpn]
  exact hunit.mul_right_eq_zero.1 hkey

/-- **The lift does not vanish at primitive pairs** (write-up: `prop:primitive`).
Let `A(p) ≠ 0`, `p ∤ m`, and `m = 1` or `A` has fewer than `P⁻(m)` terms.  Then
`χ_{ϑ,ζ}(A^*) ≠ 0` for every primitive pair `(ϑ, ζ) ∈ Ω`.  Uses `lem:kummer` and
`lem:sparsesum`.  (Used in criterion.tex for (H3), and in smallradical.tex, Step 6.) -/
theorem chi_liftPoly_ne_zero {p : ℕ} (hp : p.Prime) {A : CyclicPoly n}
    (hA : evalAtP p n A ≠ 0) (hpm : ¬ p ∣ S.m) (hterms : S.m = 1 ∨ numTerms A < S.m.minFac)
    {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) (hprim : IsPrimitiveRoot ω.2 S.m) :
    ShiftPoly.chi ω (S.liftPoly A) ≠ 0 := by
  classical
  intro hchi
  obtain ⟨-, hϑ⟩ := (S.mem_pairs p ω).1 hω
  set f := S.repCoeff p (S.liftPoly A) with hf
  -- `χ(A^*) = ∑_i ϑ^i (∑_s f_{i,s} ζ^s)`
  have hsum : ∑ i : Fin S.e, (∑ s : ZMod S.m, (f (i, s) : ℂ) * ω.2 ^ s.val) * ω.1 ^ (i : ℕ) = 0 := by
    rw [← hchi, S.chi_eq_sum_repCoeff hp _ hω, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  -- Kummer: every inner sum vanishes
  have hinner := eq_zero_of_sum_mul_pow_eq_zero hp S.m_pos hpm hprim hϑ
    (fun i => ∑ s : ZMod S.m, (f (i, s) : ℂ) * ω.2 ^ s.val) (fun i => by
    refine IntermediateField.sum_mem _ fun s _ => IntermediateField.mul_mem _ ?_ ?_
    · exact SubfieldClass.ratCast_mem (IntermediateField.adjoin ℚ ({ω.2} : Set ℂ)) _
    · exact pow_mem
        (IntermediateField.subset_adjoin ℚ ({ω.2} : Set ℂ) (Set.mem_singleton _)) _) hsum
  -- sparse sums: all `f_{i,s}` vanish
  have hzero : ∀ ϱ : S.Rep, f ϱ = 0 := by
    rintro ⟨i, s⟩
    have hi := hinner i
    rcases hterms with h1 | hlt
    · -- `m = 1`: `ℤ/mℤ` has one element
      have hsub : Subsingleton (ZMod S.m) := by
        rw [h1]
        infer_instance
      rw [Fintype.sum_eq_single s (fun s' hs' => absurd (Subsingleton.elim s' s) hs')] at hi
      have hpow : ω.2 ^ s.val ≠ 0 := by
        have hζ0 : ω.2 ≠ 0 := hprim.ne_zero S.m_pos.ne'
        exact pow_ne_zero _ hζ0
      exact_mod_cast (mul_eq_zero.1 hi).resolve_right hpow
    · by_contra hfs
      have hm2 : 2 ≤ S.m := by
        by_contra h
        have : S.m = 1 := by have := S.m_pos; omega
        rw [this, Nat.minFac_one] at hlt
        have : numTerms A = 0 := by omega
        rw [numTerms, Finset.card_eq_zero, Finsupp.support_eq_empty] at this
        apply hA
        rw [evalAtP, this, Finsupp.sum_zero_index]
      have hcard : (Finset.univ.filter fun s' => f (i, s') ≠ 0).card ≤ numTerms A := by
        calc (Finset.univ.filter fun s' => f (i, s') ≠ 0).card
            ≤ ((S.liftPoly A).coeff.support.image fun g => (S.rep g).2).card := by
              apply Finset.card_le_card
              intro s' hs'
              rw [Finset.mem_filter] at hs'
              by_contra hnot
              apply hs'.2
              rw [hf, repCoeff, Finsupp.sum]
              refine Finset.sum_eq_zero fun g hg => ?_
              rw [ite_eq_right_iff]
              intro hrep
              exact absurd (Finset.mem_image.2 ⟨g, hg, by rw [hrep]⟩) hnot
          _ ≤ (S.liftPoly A).coeff.support.card := Finset.card_image_le
          _ ≤ numTerms A := by
              rw [S.support_liftPoly, numTerms]
              exact Finset.card_image_le
      exact sum_mul_pow_ne_zero_of_card_lt_minFac hm2 hprim (fun s' => f (i, s'))
        (Finset.card_pos.2 ⟨s, by simp [hfs]⟩) (lt_of_le_of_lt hcard hlt) hi
  have h0 := S.shiftValue_eq_zero_of_repCoeff_eq_zero hp _ hzero
  rw [S.shiftValue_liftPoly] at h0
  exact hA h0

end StripDatum

end DembowskiOstrom
