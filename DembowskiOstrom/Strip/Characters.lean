module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import DembowskiOstrom.Strip.ShiftPoly

@[expose] public section

/-!
# The pairs `(ϑ, ζ)` and the characters `χ_{ϑ,ζ}`

Write-up: `strip.tex`, Section "Counting" (`sec:counting`): `def:pairs` and the facts stated
after it.

* `S.pairs p : Finset (ℂ × ℂ)` is `Ω = {(ϑ, ζ) : ζ^m = 1, ϑ^e ζ^γ = p}` (constructed from
  `Polynomial.nthRoots`; its membership criterion is `mem_pairs`).
* A pair `ω` is *primitive* if `IsPrimitiveRoot ω.2 S.m`.
* `ShiftPoly.chi ω F = χ_{ϑ,ζ}(F) = ∑ F_{(u,v)} ϑ^u ζ^v` (with `ζ^v = ζ^{⟨v⟩}`).
-/

namespace DembowskiOstrom

namespace ShiftPoly

variable {m : ℕ}

/-- **The character `χ_{ϑ,ζ}`** (write-up: `def:pairs`):
`χ_{ϑ,ζ}(F) = ∑_{(u,v)} F_{(u,v)} ϑ^u ζ^v` for `ω = (ϑ, ζ)`. -/
noncomputable def chi (ω : ℂ × ℂ) (F : ShiftPoly m) : ℂ :=
  F.coeff.sum fun g c => (c : ℂ) * ω.1 ^ g.1 * ω.2 ^ g.2.val

/-- `χ(c S^g) = c ϑ^u ζ^v` for `g = (u, v)`. -/
theorem chi_single (ω : ℂ × ℂ) (g : Strip m) (c : ℤ) :
    chi ω (AddMonoidAlgebra.single g c) = (c : ℂ) * ω.1 ^ g.1 * ω.2 ^ g.2.val := by
  simp [chi, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- `χ` is additive (write-up: after `def:pairs`). -/
theorem chi_add (ω : ℂ × ℂ) (F G : ShiftPoly m) : chi ω (F + G) = chi ω F + chi ω G := by
  unfold chi
  rw [AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (by simp) (fun _ _ _ => by push_cast; ring)]

/-- `χ(0) = 0`. -/
theorem chi_zero (ω : ℂ × ℂ) : chi ω (0 : ShiftPoly m) = 0 := by
  simp [chi]

/-- `χ` is `ℤ`-linear. -/
theorem chi_zsmul (ω : ℂ × ℂ) (k : ℤ) (F : ShiftPoly m) : chi ω (k • F) = k * chi ω F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, chi_zero, mul_zero]
  | add F G hF hG => rw [smul_add, chi_add, chi_add, hF, hG, mul_add]
  | single g c =>
    rw [AddMonoidAlgebra.smul_single, chi_single, chi_single, smul_eq_mul]
    push_cast
    ring

/-- `ζ^{⟨v⟩} = ζ^k` if `ζ^m = 1` and `k ≡ v (mod m)`. -/
theorem pow_val_eq_zpow [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) {v : ZMod m} {k : ℤ}
    (hk : (k : ZMod m) = v) : ζ ^ v.val = ζ ^ k := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at hζ
    exact zero_ne_one hζ
  have h1 : ((v.val : ℤ) : ZMod m) = (k : ZMod m) := by simp [hk]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  rw [show k = (v.val : ℤ) + m * t by omega, zpow_add₀ hζ0, zpow_mul, zpow_natCast, zpow_natCast,
    hζ, one_zpow, mul_one]

/-- `χ_{ϑ,ζ}` is multiplicative when `ζ^m = 1`, `ϑ ≠ 0` and `m ≥ 1` (write-up:
after `def:pairs`, "`χ_{ϑ,ζ}` is a homomorphism of rings").  The hypothesis `[NeZero m]` is
needed: for `m = 0`, `ZMod 0 = ℤ` and `ζ^{⟨v⟩} = ζ^{|v|}`, and the statement is false (e.g. `ω = (1, 2)`,
`F = S^{(0,1)}`, `G = S^{(0,-1)}`: `χ(FG) = 1` but `χ(F) χ(G) = 4`). -/
theorem chi_mul [NeZero m] {ω : ℂ × ℂ} (hζ : ω.2 ^ m = 1) (hϑ : ω.1 ≠ 0) (F G : ShiftPoly m) :
    chi ω (F * G) = chi ω F * chi ω G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, chi_zero, zero_mul]
  | add F F' hF hF' => rw [add_mul, chi_add, chi_add, hF, hF', add_mul]
  | single g c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, chi_zero, mul_zero]
    | add G G' hG hG' => rw [mul_add, chi_add, chi_add, hG, hG', mul_add]
    | single g' c' =>
      rw [AddMonoidAlgebra.single_mul_single, chi_single, chi_single, chi_single,
        Prod.fst_add, Prod.snd_add, zpow_add₀ hϑ,
        pow_val_eq_zpow hζ (k := (g.2.val : ℤ) + (g'.2.val : ℤ)) (by simp),
        zpow_add₀ (fun h => by rw [h, zero_pow (NeZero.ne m)] at hζ; exact zero_ne_one hζ),
        zpow_natCast, zpow_natCast]
      push_cast
      ring

/-- `χ(1) = 1`. -/
theorem chi_one (ω : ℂ × ℂ) : chi ω (1 : ShiftPoly m) = 1 := by
  rw [AddMonoidAlgebra.one_def, chi_single]
  simp

end ShiftPoly

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

open Classical in
/-- **The set `Ω`** of pairs `(ϑ, ζ) ∈ ℂ²` with `ζ^m = 1` and `ϑ^e ζ^γ = p`
(write-up: `def:pairs`). -/
noncomputable def pairs (p : ℕ) : Finset (ℂ × ℂ) :=
  (Polynomial.nthRoots S.m (1 : ℂ)).toFinset.biUnion fun ζ =>
    (Polynomial.nthRoots S.e ((p : ℂ) * ζ ^ (-S.γ))).toFinset.image fun ϑ => (ϑ, ζ)

/-- **Membership in `Ω`** (write-up: `def:pairs`). -/
theorem mem_pairs (p : ℕ) (ω : ℂ × ℂ) :
    ω ∈ S.pairs p ↔ ω.2 ^ S.m = 1 ∧ ω.1 ^ S.e * ω.2 ^ S.γ = p := by
  classical
  obtain ⟨ϑ, ζ⟩ := ω
  simp only [pairs, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image,
    Polynomial.mem_nthRoots S.m_pos, Polynomial.mem_nthRoots S.e_pos, Prod.mk.injEq]
  constructor
  · rintro ⟨ζ', hζ', ϑ', hϑ', rfl, rfl⟩
    refine ⟨hζ', ?_⟩
    have hζ0 : ζ' ≠ 0 := by
      rintro rfl
      rw [zero_pow S.m_pos.ne'] at hζ'
      exact zero_ne_one hζ'
    rw [hϑ', mul_assoc, ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero, mul_one]
  · rintro ⟨hζ, hϑ⟩
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [zero_pow S.m_pos.ne'] at hζ
      exact zero_ne_one hζ
    refine ⟨ζ, hζ, ϑ, ?_, rfl, rfl⟩
    rw [← hϑ, mul_assoc, ← zpow_add₀ hζ0, add_neg_cancel, zpow_zero, mul_one]

/-- **`|Ω| = e m`** (write-up: after `def:pairs`; used with
`linearIndependent_eigenvector` in smallradical.tex, `lem:allpairs`). -/
theorem card_pairs {p : ℕ} (hp : p.Prime) : (S.pairs p).card = S.e * S.m := by
  classical
  have hm0 : S.m ≠ 0 := S.m_pos.ne'
  have he0 : S.e ≠ 0 := S.e_pos.ne'
  have hprim_m := Complex.isPrimitiveRoot_exp S.m hm0
  have hprim_e := Complex.isPrimitiveRoot_exp S.e he0
  have hcard_m : (Polynomial.nthRoots S.m (1 : ℂ)).toFinset.card = S.m := by
    rw [Multiset.toFinset_card_of_nodup hprim_m.nthRoots_one_nodup, hprim_m.card_nthRoots_one]
  have hcard_e : ∀ ζ ∈ (Polynomial.nthRoots S.m (1 : ℂ)).toFinset,
      ((Polynomial.nthRoots S.e ((p : ℂ) * ζ ^ (-S.γ))).toFinset.image
        fun ϑ => (ϑ, ζ)).card = S.e := by
    intro ζ hζ
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots S.m_pos] at hζ
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [zero_pow hm0] at hζ
      exact zero_ne_one hζ
    have ha : (p : ℂ) * ζ ^ (-S.γ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hp.ne_zero) (zpow_ne_zero _ hζ0)
    have hex : ∃ α : ℂ, α ^ S.e = (p : ℂ) * ζ ^ (-S.γ) := ⟨_, Complex.cpow_nat_inv_pow _ he0⟩
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Multiset.toFinset_card_of_nodup (hprim_e.nthRoots_nodup ha), hprim_e.card_nthRoots,
      ite_eq_left_of_eq_true _ _ (eq_true hex)]
  rw [pairs, Finset.card_biUnion, Finset.sum_congr rfl hcard_e, Finset.sum_const, hcard_m,
    smul_eq_mul, mul_comm]
  intro ζ _ ζ' _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨_, _, h⟩ := Finset.mem_image.1 hx'
  exact hne (Prod.mk.inj h).2.symm

/-- **`|ϑ| = p^{1/e}`** for `(ϑ, ζ) ∈ Ω` (write-up: after `def:pairs`). -/
theorem norm_fst_of_mem_pairs {p : ℕ} {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) :
    ‖ω.1‖ = (p : ℝ) ^ (1 / (S.e : ℝ)) := by
  obtain ⟨hζ, hϑ⟩ := (S.mem_pairs p ω).1 hω
  have hζn : ‖ω.2‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ S.m_pos.ne'
  have h1 : ‖ω.1‖ ^ S.e = p := by
    have := congrArg norm hϑ
    rw [norm_mul, norm_pow, norm_zpow, hζn, one_zpow, mul_one, Complex.norm_natCast] at this
    exact this
  rw [← h1, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) S.e_pos.ne']

/-- `ϑ ≠ 0` for `(ϑ, ζ) ∈ Ω` (write-up: after `def:pairs`). -/
theorem fst_ne_zero_of_mem_pairs {p : ℕ} (hp : p.Prime) {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) :
    ω.1 ≠ 0 := by
  intro h0
  obtain ⟨-, hϑ⟩ := (S.mem_pairs p ω).1 hω
  rw [h0, zero_pow S.e_pos.ne', zero_mul] at hϑ
  exact hp.ne_zero (by exact_mod_cast hϑ.symm)

/-- **`χ_{ϑ,ζ}(S^σ) = p`** (write-up: after `def:pairs`). -/
theorem chi_sigma {p : ℕ} {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p) :
    ShiftPoly.chi ω (ShiftPoly.ofShift S.σ) = p := by
  obtain ⟨hζ, hϑ⟩ := (S.mem_pairs p ω).1 hω
  rw [ShiftPoly.ofShift, ShiftPoly.chi_single, σ, ShiftPoly.pow_val_eq_zpow hζ rfl]
  simp only [Int.cast_one, one_mul, zpow_natCast]
  exact hϑ

end StripDatum

end DembowskiOstrom
