module

public import DembowskiOstrom.Strip.Count
public import DembowskiOstrom.Localization.Localized
public import DembowskiOstrom.SmallRadical.Lifts
public import DembowskiOstrom.SmallRadical.Elementary
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# The lift of `F = Π (φ₀ + X^j φ₁)` (`lem:liftF`)

Write-up: `smallradical.tex`, Section "The lift of the localized relation" (`sec:lifts`):
`lem:liftF` and `eq:liftF`.

Setting: `n = n₀ R` with `R = rad(n)` (`Localization.SubringSetup n n₀ R`), the subring
`ℛ' = ℤ[Y]/(Y^R - 1)`, `Y = X^{n₀}`, modelled by `CyclicPoly R` and `Localization.incl`, the
element `Π = Localization.piElem R`, and a strip datum `S` for `n` with `h ∣ n₀`, so that
`m = R f` with `f = n₀/h`.  The element `F` is `Localization.locF n n₀ tt φ₀ φ₁`
`= Π (φ₀ + X^{-tt} φ₁)`; the write-up's `X^j` is the case `tt = -j`.

* `S.inclPoint n₀ q = (0, f q) ∈ Σ` for `q ∈ ℤ/Rℤ`; the lift of `G = ∑ G_q Y^q` is
  `∑ G_q S^{(0, f q)}` (`liftPoly_incl`).

Proof structure: `liftPoly_incl`, `liftPoly_xPow_mul_incl`, `liftPoly_incl_mul` (the lifts of
elements of `ℛ'`), `liftPoly_locF` (`eq:liftF`), `chi_liftPoly_incl_piElem_eq_zero` (the pairs
that are not primitive), and the conclusion `liftNonvanishing_locF` (uses `lem:conjugate`,
`lem:allpairs`, `eq:liftvalue`).
-/

namespace DembowskiOstrom

open CyclicPoly _root_.DembowskiOstrom.Localization

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- The point `(0, f q)` of the strip, `f = n₀/h`, for `q ∈ ℤ/Rℤ` (write-up: proof of
`lem:liftF`, "the element `(0, fq)` of `Σ`"). -/
def inclPoint (n₀ : ℕ) {R : ℕ} (q : ZMod R) : Strip S.m :=
  ((0 : ℤ), (((n₀ / S.h) * q.val : ℕ) : ZMod S.m))

/-- `m = R f` with `f = n₀/h` (write-up: proof of `lem:liftF`, "`m = n/h = R f`"). -/
theorem m_eq_mul_div {n₀ R : ℕ} (hS : SubringSetup n n₀ R) (hh : S.h ∣ n₀) :
    S.m = n₀ / S.h * R := by
  have h1 : S.h * S.m = S.h * (n₀ / S.h * R) := by
    calc S.h * S.m = n := S.n_eq.symm
      _ = n₀ * R := hS.n_eq
      _ = S.h * (n₀ / S.h * R) := by rw [← mul_assoc, Nat.mul_div_cancel' hh]
  exact Nat.eq_of_mul_eq_mul_left S.h_pos h1

/-- `(n₀ q)^* = (0, f q)` (write-up: proof of `lem:liftF`). -/
theorem centredLift_natCast_mul {n₀ R : ℕ} (hh : S.h ∣ n₀) (q : ZMod R) :
    S.centredLift ((n₀ * q.val : ℕ) : ZMod n) = S.inclPoint n₀ q := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  symm
  apply S.eq_centredLift_of_rho_eq
  · rw [inclPoint, rho_apply]
    have := S.h_mul_val_intCast (((n₀ / S.h) * q.val : ℕ) : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast] at this
    rw [Int.cast_zero, mul_zero, zero_add, this, ← Nat.cast_mul, ← mul_assoc,
      Nat.mul_div_cancel' hh]
  · simp only [inclPoint]
    symm
    apply centredResidue_eq_of_dvd_sub
    · rw [sub_zero]
      apply Dvd.dvd.mul_left
      rw [ZMod.val_natCast]
      have h1 : S.h ∣ n₀ * q.val % n :=
        (Nat.dvd_mod_iff ⟨S.m, S.n_eq⟩).mpr (hh.mul_right _)
      exact_mod_cast h1
    · simp only [abs_zero, mul_zero]
      exact_mod_cast S.h_pos

/-- `(j + n₀ q)^* = j^* + (0, f q)` (write-up: proof of `lem:liftF`). -/
theorem centredLift_add_natCast_mul {n₀ R : ℕ} (hh : S.h ∣ n₀) (j : ZMod n) (q : ZMod R) :
    S.centredLift (j + ((n₀ * q.val : ℕ) : ZMod n)) = S.centredLift j + S.inclPoint n₀ q := by
  have : NeZero n := ⟨S.n_pos.ne'⟩
  symm
  apply S.eq_centredLift_of_rho_eq
  · rw [map_add, S.rho_centredLift, ← S.centredLift_natCast_mul hh, S.rho_centredLift]
  · rw [Prod.fst_add, S.centredLift_fst]
    simp only [inclPoint, add_zero]
    apply SmallRadical.centredResidue_congr
    have hn : (S.h : ℤ) ∣ (n : ℤ) := ⟨S.m, by exact_mod_cast S.n_eq⟩
    have h1 : (n : ℤ) ∣ ((j + ((n₀ * q.val : ℕ) : ZMod n)).val : ℤ) -
        ((j.val : ℤ) + ((n₀ * q.val : ℕ) : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp
    have h2 : (S.h : ℤ) ∣ ((n₀ * q.val : ℕ) : ℤ) := by exact_mod_cast hh.mul_right _
    have h3 : (S.h : ℤ) ∣ ((j + ((n₀ * q.val : ℕ) : ZMod n)).val : ℤ) - (j.val : ℤ) := by
      have := dvd_add (hn.trans h1) h2
      convert this using 1
      ring
    have := Dvd.dvd.mul_left h3 (S.e : ℤ)
    rw [← dvd_neg] at this
    convert this using 1
    ring

/-- **Lifts of elements of `ℛ'`** (write-up: step "The lifts of the elements of `ℛ'`" in the
proof of `lem:liftF`): if `h ∣ n₀`, then `(n₀ q)^* = (0, f q)`, hence
`G^* = ∑_q G_q S^{(0, f q)}` for `G = ∑_q G_q Y^q`. -/
theorem liftPoly_incl {n₀ R : ℕ} (hh : S.h ∣ n₀) (G : CyclicPoly R) :
    S.liftPoly (incl n n₀ G) = AddMonoidAlgebra.mapDomain (S.inclPoint n₀) G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => rw [incl_zero, AddMonoidAlgebra.mapDomain_zero]; exact S.liftPolyHom.map_zero
  | add G G' hG hG' => rw [incl_add, S.liftPoly_add, hG, hG', AddMonoidAlgebra.mapDomain_add]
  | single q c =>
    rw [incl, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
    rw [← CyclicPoly.monomial, S.liftPoly_monomial, S.centredLift_natCast_mul hh]

/-- **Lifts of rows** (write-up: step "The lifts of the elements of `ℛ'`" in the proof of
`lem:liftF`): if `h ∣ n₀`, then `(j + n₀ q)^* = j^* + (0, f q)`, hence
`(X^j G)^* = S^{j^*} G^*` for `G ∈ ℛ'`. -/
theorem liftPoly_xPow_mul_incl {n₀ R : ℕ} (hh : S.h ∣ n₀) (j : ZMod n) (G : CyclicPoly R) :
    S.liftPoly (xPow j * incl n n₀ G) =
      ShiftPoly.ofShift (S.centredLift j) * S.liftPoly (incl n n₀ G) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [incl_zero, mul_zero]
    have : S.liftPoly 0 = 0 := S.liftPolyHom.map_zero
    rw [this, mul_zero]
  | add G G' hG hG' => rw [incl_add, mul_add, S.liftPoly_add, hG, hG', S.liftPoly_add, mul_add]
  | single q c =>
    rw [incl, AddMonoidAlgebra.mapDomain_single, xPow, CyclicPoly.monomial,
      AddMonoidAlgebra.single_mul_single, one_mul, ← CyclicPoly.monomial, S.liftPoly_monomial,
      ← CyclicPoly.monomial, S.liftPoly_monomial, ShiftPoly.ofShift,
      AddMonoidAlgebra.single_mul_single, one_mul, S.centredLift_add_natCast_mul hh,
      S.centredLift_natCast_mul hh]

/-- `q ↦ (0, f q)` is a homomorphism `ℤ/Rℤ → Σ` when `m = R f` (write-up: proof of
`lem:liftF`). -/
def inclPointHom {n₀ R : ℕ} (hS : SubringSetup n n₀ R) (hh : S.h ∣ n₀) : ZMod R →+ Strip S.m where
  toFun := S.inclPoint n₀
  map_zero' := by simp [inclPoint]
  map_add' q q' := by
    have := hS.neZeroR
    simp only [inclPoint, Prod.mk_add_mk, add_zero]
    congr 1
    rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', S.m_eq_mul_div hS hh,
      Nat.mul_mod_mul_left, ← mul_add, Nat.mul_mod_mul_left, Nat.mod_mod]

/-- **The lift is multiplicative on `ℛ'`** (write-up: step "The lifts of the elements of `ℛ'`"
in the proof of `lem:liftF`): `(G G')^* = G^* G'^*` for `G, G' ∈ ℛ'` (because `m = R f`, the
map `q ↦ (0, f q)` is a homomorphism `ℤ/Rℤ → Σ`). -/
theorem liftPoly_incl_mul {n₀ R : ℕ} (hS : SubringSetup n n₀ R) (hh : S.h ∣ n₀)
    (G G' : CyclicPoly R) :
    S.liftPoly (incl n n₀ (G * G')) = S.liftPoly (incl n n₀ G) * S.liftPoly (incl n n₀ G') := by
  rw [S.liftPoly_incl hh, S.liftPoly_incl hh, S.liftPoly_incl hh]
  exact AddMonoidAlgebra.mapDomain_mul (S.inclPointHom hS hh) G G'

/-- **The lift of `F`** (write-up: `eq:liftF`):
`F^* = Π^* (φ₀^* + S^{(-tt)^*} φ₁^*)` for `F = Π (φ₀ + X^{-tt} φ₁)`. -/
theorem liftPoly_locF {n₀ R : ℕ} (hS : SubringSetup n n₀ R) (hh : S.h ∣ n₀) (tt : ZMod n)
    (φ₀ φ₁ : CyclicPoly R) :
    S.liftPoly (locF n n₀ tt φ₀ φ₁) = S.liftPoly (incl n n₀ (piElem R)) *
      (S.liftPoly (incl n n₀ φ₀) +
        ShiftPoly.ofShift (S.centredLift (-tt)) * S.liftPoly (incl n n₀ φ₁)) := by
  have e1 : locF n n₀ tt φ₀ φ₁ = incl n n₀ (piElem R * φ₀) +
      xPow (-tt) * incl n n₀ (piElem R * φ₁) := by
    rw [locF, incl_mul hS, incl_mul hS, mul_add]
    ring
  rw [e1, S.liftPoly_add, S.liftPoly_incl_mul hS hh, S.liftPoly_xPow_mul_incl hh,
    S.liftPoly_incl_mul hS hh]
  ring

/-- `χ_{ϑ,ζ}(∑_q G_q S^{(0, f q)}) = G(ζ^f)` (write-up: proof of `lem:liftF`). -/
theorem chi_mapDomain_inclPoint {n₀ R : ℕ} {ω : ℂ × ℂ} (hζ : ω.2 ^ S.m = 1) (G : CyclicPoly R) :
    ShiftPoly.chi ω (AddMonoidAlgebra.mapDomain (S.inclPoint n₀) G) =
      evalC G (ω.2 ^ (n₀ / S.h)) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => rw [AddMonoidAlgebra.mapDomain_zero, ShiftPoly.chi_zero, evalC_zero]
  | add G G' hG hG' =>
    rw [AddMonoidAlgebra.mapDomain_add, ShiftPoly.chi_add, hG, hG', evalC_add]
  | single q c =>
    rw [AddMonoidAlgebra.mapDomain_single, ShiftPoly.chi_single, evalC_single]
    simp only [inclPoint, zpow_zero, mul_one, ZMod.val_natCast]
    congr 1
    rw [← pow_mul]
    conv_rhs => rw [← Nat.mod_add_div (n₀ / S.h * q.val) S.m, pow_add, pow_mul, hζ, one_pow,
      mul_one]

/-- **`Π^*` vanishes at the pairs that are not primitive** (write-up: step "The pairs that are
not primitive" in the proof of `lem:liftF`): for `(ϑ, ζ) ∈ Ω`,
`χ_{ϑ,ζ}(Π^*) = ∏_ℓ (1 - ζ^{m/ℓ})`, which is `0` if `ζ` is not a primitive `m`-th root of
unity (the prime factors of `m = R f` are those of `R`). -/
theorem chi_liftPoly_incl_piElem_eq_zero {n₀ R : ℕ} (hS : SubringSetup n n₀ R)
    (hR : R = radical n) (hh : S.h ∣ n₀) {p : ℕ} {ω : ℂ × ℂ} (hω : ω ∈ S.pairs p)
    (hprim : ¬ IsPrimitiveRoot ω.2 S.m) :
    ShiftPoly.chi ω (S.liftPoly (incl n n₀ (piElem R))) = 0 := by
  obtain ⟨hζ, -⟩ := (S.mem_pairs p ω).1 hω
  set f := n₀ / S.h with hf
  have hm := S.m_eq_mul_div hS hh
  have hR0 := hS.R_pos
  rw [S.liftPoly_incl hh, S.chi_mapDomain_inclPoint hζ]
  have hζf : (ω.2 ^ f) ^ R = 1 := by rw [← pow_mul, ← hm, hζ]
  rw [evalC_piElem hR0 hζf]
  -- some factor vanishes
  apply Finset.prod_eq_zero_iff.mpr
  -- the order of `ζ` is a proper divisor of `m`
  set k := orderOf ω.2 with hk
  have hkdvd : k ∣ S.m := orderOf_dvd_of_pow_eq_one hζ
  have hkne : k ≠ S.m := fun h => hprim (h ▸ IsPrimitiveRoot.orderOf ω.2)
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd S.m_pos
  obtain ⟨c, hc⟩ := hkdvd
  have hc1 : c ≠ 1 := by rintro rfl; exact hkne (by rw [hc, mul_one])
  obtain ⟨ℓ, hℓ, hℓc⟩ := Nat.exists_prime_and_dvd hc1
  -- `ℓ ∣ m`, so `ℓ` is a prime factor of `R`
  have hℓm : ℓ ∣ S.m := hℓc.trans ⟨k, by rw [hc]; ring⟩
  have hn0 : n ≠ 0 := S.n_pos.ne'
  have hℓn : ℓ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hℓ, hℓm.trans ⟨S.h, by rw [mul_comm]; exact S.n_eq⟩, hn0⟩
  have hℓR : ℓ ∈ R.primeFactors := by
    rw [hR, radical, Nat.primeFactors_prod_primeFactors]
    exact hℓn
  refine ⟨ℓ, hℓR, ?_⟩
  rw [sub_eq_zero, ← pow_mul]
  -- `f (R/ℓ) = m/ℓ` and `k ∣ m/ℓ`
  have hℓRdvd : ℓ ∣ R := Nat.dvd_of_mem_primeFactors hℓR
  have h1 : f * (R / ℓ) = k * (c / ℓ) := by
    have e1 : f * (R / ℓ) = S.m / ℓ := by
      rw [hm, Nat.mul_div_assoc _ hℓRdvd]
    have e2 : S.m / ℓ = k * (c / ℓ) := by
      rw [hc, Nat.mul_div_assoc _ hℓc]
    rw [e1, e2]
  rw [h1, pow_mul, pow_orderOf_eq_one, one_pow]

/-- **The lift of `F` does not vanish at primitive pairs** (write-up: `lem:liftF`).
Let `n = n₀ R` with `R = rad(n)`, let `h ∣ n₀`, `p ∤ m`, `φ₀, φ₁ ∈ ℛ'`, `tt ∈ ℤ/nℤ` and
`F = Π (φ₀ + X^{-tt} φ₁)`.  If `F(p) ≠ 0`, then `F^*` does not vanish at any primitive pair.
(Used in Step 6 of the proof of `prop:smallradical`.) -/
theorem liftNonvanishing_locF {p : ℕ} (hp : p.Prime) {n₀ R : ℕ} (hS : SubringSetup n n₀ R)
    (hR : R = radical n) (hh : S.h ∣ n₀) (hpm : ¬ p ∣ S.m) (tt : ZMod n)
    (φ₀ φ₁ : CyclicPoly R) (hF : evalAtP p n (locF n n₀ tt φ₀ φ₁) ≠ 0) :
    S.LiftNonvanishing p (locF n n₀ tt φ₀ φ₁) := by
  intro ω hω hprim h0
  have hall : ∀ ω' ∈ S.pairs p, ShiftPoly.chi ω' (S.liftPoly (locF n n₀ tt φ₀ φ₁)) = 0 := by
    intro ω' hω'
    by_cases hprim' : IsPrimitiveRoot ω'.2 S.m
    · exact S.chi_eq_zero_of_isPrimitiveRoot hp hpm _ hω hprim h0 hω' hprim'
    · rw [S.liftPoly_locF hS hh, ShiftPoly.chi_mul ((S.mem_pairs p ω').1 hω').1
        (S.fst_ne_zero_of_mem_pairs hp hω'), S.chi_liftPoly_incl_piElem_eq_zero hS hR hh hω' hprim',
        zero_mul]
  have := S.shiftValue_eq_zero_of_forall_chi_eq_zero hp hall
  rw [S.shiftValue_liftPoly] at this
  exact hF this

end StripDatum

end DembowskiOstrom
