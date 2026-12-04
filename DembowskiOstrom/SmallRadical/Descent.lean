module

public import DembowskiOstrom.SmallRadical.DescentSteps

@[expose] public section

/-!
# The descent: assembling the proof of `prop:smallradical`

Write-up: `smallradical.tex`, Section "Proof of Proposition `prop:smallradical`"
(`sec:smallradicalproof`): Steps 7 and 9, and the assembly of Steps 1–9.

`SmallRadHyp.isDOExponent_of_image_eq` is the argument after the normalization (Steps 3–9);
`SmallRadHyp.isDOExponent` adds Step 2.  The final contradiction (with `p₄` chosen so that
`eq:pfour` holds) is `log_radical_gt_of_isMinimalCounterexample` in `SmallRadical/SmallRadical`.
-/

namespace DembowskiOstrom.SmallRadical

open CyclicPoly _root_.DembowskiOstrom.Localization

variable {β : ℝ} {C p n : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n}

/-- `A(p) ≠ 0` implies that `A` has at least one term (write-up: Step 3 of the proof of
`prop:smallradical`, "`A ≠ 0` because `A(p) ≠ 0`"). -/
theorem one_le_numTerms_of_evalAtP_ne_zero {A : CyclicPoly n} (hA : evalAtP p n A ≠ 0) :
    1 ≤ numTerms A := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hA
  have : A = 0 := by
    rw [← AddMonoidAlgebra.coeff_eq_zero]
    unfold numTerms at h0
    rwa [Finset.card_eq_zero, Finsupp.support_eq_empty] at h0
  rw [this, evalAtP_zero]

/-- **Steps 3–9 of the proof of `prop:smallradical`** (write-up: `sec:smallradicalproof`).
Under the standing data, if `p ≥ p₇` and the image of `d` in `ℤ/N_{n₀}ℤ` is `1 + p^t`, then `d`
is a DO exponent.  Proof outline: Step 1 (`radical_sizes`, `locParam_bounds`, `n0_large`);
Step 3 (`exists_localized`) with `𝒫 = {t} ∪ supp₀ A ∪ 𝒴`, `|𝒫| ≤ 29`; Step 4
(`exists_descentDatum`, `descent_Lprops`); Step 5 (`exists_tripleExponents`,
`radius_mul_le_of_residues`); Step 6 (`liftNonvanishing_mul_locF`, with
`residue_of_mem_supp_locF`, `abs_centredResidue_mul_val_neg`); Step 7
(`pow_five_lt_of_large`, `exists_dvd_le_lt_mul` with `X = L⁵`); Step 8
(`J₁ = ⌈log_p(‖A₁‖₁ + ‖B₁‖₁ + 3ω(L))⌉`, `clog_add_three_mul_le`,
`three_mul_numPrimeFactors_le_pow`, `twisted_conditions`); Step 9 (`TwistedHyp` for the
datum, the relation `(A₁, B₁)`, the `Q_ℓ` and `n'`, and `IsTwistedThreshold`). -/
theorem SmallRadHyp.isDOExponent_of_image_eq {p₇ : ℕ} (h₇ : IsTwistedThreshold p₇)
    (hp₇ : p₇ ≤ p) (hH : SmallRadHyp β C p n d A B) {n₀ R : ℕ} (hR : R = radical n)
    (hn : n = n₀ * R) {t : ZMod n₀}
    (himg : reduceExponent p n n₀ d = 1 + (p : ZMod (p ^ n₀ - 1)) ^ t.val) :
    IsDOExponent p n d := by
  classical
  -- Step 1
  obtain ⟨hn2, hRdvd, hpR, -, -, -⟩ := hH.radical_sizes
  obtain ⟨hlarge4000, hlarge⟩ := hH.n0_large
  have hp := hH.prime.two_le
  have hp2 := hH.two_pow_le
  have hp5 : 5 ≤ p := by omega
  have hRpos : 0 < R := by rw [hR]; omega
  have hn₀R : n / radical n = n₀ := by
    rw [← hR, hn, Nat.mul_div_cancel _ hRpos]
  rw [hn₀R, ← hR] at hlarge4000 hlarge
  rw [← hR] at hpR
  have hn₀pos : 0 < n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h | h
    · rw [h, zero_mul] at hn; omega
    · exact h
  have hS : SubringSetup n n₀ R := ⟨hn, hn₀pos, hRpos⟩
  obtain ⟨-, hA, hA7, -, -⟩ := hH.sparse
  have hA1 : 1 ≤ numTerms A := one_le_numTerms_of_evalAtP_ne_zero hA
  -- Step 3
  obtain ⟨tt, v, φ₀, φ₁, B₁, Y, htt, hv1, hvV, hY, hrel, hF, hB₁Y, hA₁res, hnorm⟩ :=
    hH.exists_localized hR hn himg
  set M₀ := locM0 A B with hM₀
  set M₁ := locM1 A B with hM₁
  set θ := locTheta p R M₀ M₁ with hθ
  set V₁ := locV1 p R M₀ M₁ with hV₁
  have hM₀1 : 1 ≤ M₀ := by simp only [hM₀, locM0]; omega
  have hM₁1 : 1 ≤ M₁ := by
    simp only [hM₁, locM1]
    have := numTerms_le_l1Norm A
    omega
  have hθ2 : 2 ≤ θ := two_le_locTheta _ _ _ _
  have hV₁1 : 1 ≤ V₁ := by
    simp only [hV₁, locV1, locV0]
    apply Nat.one_le_iff_ne_zero.mpr
    have : θ ≠ 0 := by omega
    positivity
  set F := locF n n₀ tt φ₀ φ₁ with hFdef
  set A₁ := A * F with hA₁def
  -- the set `𝒫`
  set P : Finset (ZMod n₀) := insert t (supp0 n₀ A ∪ Y) with hPdef
  have hPcard : P.card ≤ 29 := by
    have h1 : (supp0 n₀ A).card ≤ 7 := Finset.card_image_le.trans hA7
    have h2 : P.card ≤ (supp0 n₀ A ∪ Y).card + 1 := Finset.card_insert_le _ _
    have h3 := Finset.card_union_le (supp0 n₀ A) Y
    omega
  -- Step 4
  obtain ⟨S, f, hf0, hSm, hn₀fh, hγ, hfe, hPbound⟩ :=
    exists_descentDatum hR hn (by omega) hn₀pos P hPcard
  have hfn : f ∣ n := ⟨S.h * R, by
    calc n = n₀ * R := hn
      _ = f * (S.h * R) := by rw [hn₀fh]; ring⟩
  obtain ⟨hcop6, hminFac, hRL, -, hprimesL, hprimesR⟩ :=
    descent_Lprops hp5 hn2 hR hH.primeFactors_gt hfn S.e_pos hfe
  rw [← hSm] at hcop6 hminFac hRL hprimesL
  have hhn₀ : S.h ∣ n₀ := ⟨f, by rw [hn₀fh]; ring⟩
  have hn₀n : n₀ ∣ n := ⟨R, hn⟩
  -- Step 5
  obtain ⟨b, b', hbimg, hbres⟩ := exists_tripleExponents hH.prime hp5 hH.minimal hR hn himg
  have htP : t ∈ P := Finset.mem_insert_self _ _
  have hA₁P : ∀ j ∈ supp A₁, residue n₀ j ∈ P ∪ P.image (· - t) := by
    intro j hj
    rcases Finset.mem_union.mp (hA₁res j hj) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    · obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_left _ hy), hyj⟩)
  have hB₁P : ∀ j ∈ supp B₁, residue n₀ j ∈ P := fun j hj =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (hB₁Y j hj))
  have hbres' : ∀ ℓ ∈ S.m.primeFactors, (residue n₀ (b ℓ) = 0 ∧ residue n₀ (b' ℓ) = t) ∨
      (residue n₀ (b ℓ) = t ∧ residue n₀ (b' ℓ) = 0) := by
    intro ℓ hℓ
    rw [hprimesL, hprimesR] at hℓ
    exact hbres ℓ hℓ
  set W := S.radius A₁ B₁ (S.twistedTriples b b') with hWdef
  have hW : W * R ^ 3 * f ≤ 2 * S.h :=
    radius_mul_le_of_residues S hhn₀ hn₀n P htP hPbound hA₁P hB₁P hbres'
  -- Step 6
  have hpm : ¬ p ∣ S.m := by
    intro hdvd
    have : S.m.minFac ≤ p := Nat.minFac_le_of_dvd hH.prime.two_le hdvd
    omega
  have hterms : numTerms A < S.m.minFac := by omega
  have hR3f : 4 < R ^ 3 * f := by
    have : 4 < R ^ 3 := by
      calc 4 < R := by omega
        _ ≤ R ^ 3 := Nat.le_self_pow (by norm_num) R
    calc 4 < R ^ 3 := this
      _ ≤ R ^ 3 * f := Nat.le_mul_of_pos_right _ hf0
  have hsmallP : ∀ y ∈ P, |centredResidue S.h ((S.e : ℤ) * (y.val : ℤ))| * (R ^ 3 * f : ℕ) ≤
      (S.h : ℤ) := by
    intro y hy
    have := hPbound y hy
    push_cast
    linarith [this]
  have hsmall : ∀ a ∈ supp A, ∀ j ∈ supp F,
      2 * (|centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| +
        |centredResidue S.h ((S.e : ℤ) * (j.val : ℤ))|) < (S.h : ℤ) := by
    intro a ha j hj
    have ha' : |centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| * (R ^ 3 * f : ℕ) ≤ (S.h : ℤ) := by
      rw [← centredResidue_mul_val_residue hhn₀ hn₀n]
      exact hsmallP _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ha)))
    have hj' : |centredResidue S.h ((S.e : ℤ) * (j.val : ℤ))| * (R ^ 3 * f : ℕ) ≤ (S.h : ℤ) := by
      rw [← centredResidue_mul_val_residue hhn₀ hn₀n]
      rcases residue_of_mem_supp_locF hS tt φ₀ φ₁ hj with h0 | h0
      · rw [h0, ZMod.val_zero]
        have hc0 : centredResidue S.h ((S.e : ℤ) * ((0 : ℕ) : ℤ)) = 0 := by
          have hneg : ¬ ((S.h : ℤ) < 0) := not_lt.mpr (by positivity)
          simp only [Nat.cast_zero, mul_zero, centredResidue, Int.zero_emod]
          exact ite_eq_right_iff.mpr fun h => absurd h hneg
        rw [hc0, abs_zero, zero_mul]
        exact_mod_cast Nat.zero_le _
      · rw [h0, htt, abs_centredResidue_mul_val_neg hhn₀]
        exact hsmallP t htP
    have hh0 : (0 : ℤ) < S.h := by exact_mod_cast S.h_pos
    have hR3f' : (4 : ℤ) < ((R ^ 3 * f : ℕ) : ℤ) := by exact_mod_cast hR3f
    nlinarith [abs_nonneg (centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))),
      abs_nonneg (centredResidue S.h ((S.e : ℤ) * (j.val : ℤ)))]
  have hnonvan : S.LiftNonvanishing p A₁ :=
    liftNonvanishing_mul_locF S hH.prime hS hR hhn₀ hpm hA hterms tt φ₀ φ₁ hF hsmall
  -- Step 7
  have hL5 : (R * f) ^ 5 < n₀ :=
    pow_five_lt_of_large (by omega) S.e_pos hfe (by omega) hV₁1 hlarge
  have hn₀le : n₀ ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ hRpos
  have hLprimes : ∀ ℓ ∈ n.primeFactors, ℓ ≤ R * f := by
    intro ℓ hℓ
    have h1 : ℓ ∣ R := by rw [hR]; exact Finset.dvd_prod_of_mem _ hℓ
    exact (Nat.le_of_dvd hRpos h1).trans (hRL.trans_eq hSm)
  obtain ⟨n', hn'dvd, hn'pos, hn'le, hn'gt⟩ :=
    exists_dvd_le_lt_mul (n := n) (X := (R * f) ^ 5) (L := R * f)
      (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by omega) hLprimes
  have hn'4 : (R * f) ^ 4 < n' := by
    have hLpos : 0 < R * f := by positivity
    have : (R * f) ^ 4 * (R * f) < n' * (R * f) := by
      calc (R * f) ^ 4 * (R * f) = (R * f) ^ 5 := by ring
        _ < n' * (R * f) := hn'gt
    exact Nat.lt_of_mul_lt_mul_right this
  -- Step 8
  set J₁ := Nat.clog p (l1Norm A₁ + l1Norm B₁ + 3 * numPrimeFactors S.m) with hJ₁def
  have hJ₁spec : l1Norm A₁ + l1Norm B₁ + 3 * numPrimeFactors S.m ≤ p ^ J₁ :=
    Nat.le_pow_clog (by omega) _
  have h3ω : 3 * numPrimeFactors S.m ≤ p ^ θ :=
    three_mul_numPrimeFactors_le_pow hp (by omega) hM₀1 hM₁1 (by rw [hprimesL])
  have hJ₁ : J₁ ≤ 2 * V₁ + θ + 1 := by
    have h1 : 3 * numPrimeFactors S.m ≤ p ^ (2 * v + θ) :=
      h3ω.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have := clog_add_three_mul_le hp hnorm h1
    omega
  obtain ⟨hn'large, hhlarge, hLn⟩ :=
    twisted_conditions (p := p) (R := R) (f := f) (h := S.h) (e := S.e) (L := R * f) (n₀ := n₀)
      (n := n) (n' := n') (W := W) (J₁ := J₁) (V₁ := V₁) (θ := θ) (c₀ := srC0)
      (by omega) hpR rfl hn₀fh hn S.e_pos hfe hW hn'4 hn'le hJ₁ hθ2 hV₁1 hlarge
  -- Step 9
  have hT : S.TwistedHyp p d A₁ B₁ b b' n' W J₁ := {
    prime := hH.prime
    two_le_n := hn2
    minimal := fun n'' hn'' hlt d'' hd'' => hH.minimal.isDOExponent_of_lt hn'' hlt hd''
    admissible := hH.minimal.1.2.1
    one_lt_m := by rw [hSm]; omega
    m_lt_n := by rw [hSm]; exact hLn
    coprime_six := hcop6
    coprime_gamma := hγ
    rel := hrel
    nonvanishing := hnonvan
    image_eq := fun ℓ hℓ => hbimg ℓ (by rw [hprimesL, hprimesR] at hℓ; exact hℓ)
    n'_pos := hn'pos
    n'_dvd := hn'dvd
    n'_lt := by omega
    radius_le := le_rfl
    J₁_spec := hJ₁spec
    n'_large := by rw [hSm]; exact hn'large
    h_large := by rw [hSm]; exact hhlarge }
  exact h₇ p hp₇ n d S A₁ B₁ b b' n' W J₁ hT

/-- **The descent** (write-up: proof of `prop:smallradical`, Steps 1–9).  Under
the standing data `SmallRadHyp` and `p ≥ p₇`, `d` is a DO exponent (which contradicts the
assumption that `(n, d)` is a counterexample). -/
theorem SmallRadHyp.isDOExponent {p₇ : ℕ} (h₇ : IsTwistedThreshold p₇) (hp₇ : p₇ ≤ p)
    (hH : SmallRadHyp β C p n d A B) : IsDOExponent p n d := by
  obtain ⟨i, t, hH', himg⟩ := hH.exists_normalized
  obtain ⟨hn2, hdvd, -, -, -, -⟩ := hH.radical_sizes
  have h := hH'.isDOExponent_of_image_eq h₇ hp₇ rfl (Nat.div_mul_cancel hdvd).symm himg
  exact IsDOExponent.of_pow_val_mul (by have := hH.two_pow_le; omega) (by omega) i h

end DembowskiOstrom.SmallRadical
