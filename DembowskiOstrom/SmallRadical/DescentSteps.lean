module

public import DembowskiOstrom.SmallRadical.Elementary
public import DembowskiOstrom.SmallRadical.Factorization
public import DembowskiOstrom.SmallRadical.Sizes
public import DembowskiOstrom.SmallRadical.Twisted
public import DembowskiOstrom.SmallRadical.LiftF
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Steps 2–6 of the proof of `prop:smallradical`

Write-up: `smallradical.tex`, Section "Proof of Proposition `prop:smallradical`"
(`sec:smallradicalproof`): Step 2 (normalization), Step 3 (localization, `eq:locnorm`),
Step 4 (the strip datum, `eq:fhe`, `eq:Lprops`), Step 5 (the DO triples and the radius,
`eq:Wsmall`), Step 6 (the lift of `A₁`).

Notation: `R = rad(n)`, `n = n₀ R` (hypotheses `hR : R = radical n`, `hn : n = n₀ * R`), the
residue of `j ∈ ℤ/nℤ` modulo `n₀` is `Localization.residue n₀ j`, `[e y]_h` is
`centredResidue h (e * y.val)`.  The strip datum of Step 4 is `(h, L, e, α, γ)` with `L = R f`;
in Lean it is a `StripDatum n` with `S.m = R * f`.
-/

namespace DembowskiOstrom.SmallRadical

open CyclicPoly _root_.DembowskiOstrom.Localization

variable {β : ℝ} {C p n : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n}

/-- **Step 2: normalization** (write-up: Step 2 of the proof of `prop:smallradical`).
Since `n₀ = n/R` is a proper divisor of `n`, the image of `d` in `ℤ/N_{n₀}ℤ` is a DO exponent
`p^{i₀} + p^{j₀}` (`lem:minimal`); for `d^♭ = p^{-ĩ₀} d` and `B^♭ = X^{-ĩ₀} B` the standing data
still hold and the image of `d^♭` is `1 + p^t`, `t = j₀ - i₀`.  Uses
`IsMinimalCounterexample.isDOExponent_reduceExponent`, `exists_pow_val_mul_reduceExponent_eq`,
`IsMinimalCounterexample.pow_val_mul`, `IsSparseRelation.pow_val_mul`. -/
theorem SmallRadHyp.exists_normalized (hH : SmallRadHyp β C p n d A B) :
    ∃ (i : ZMod n) (t : ZMod (n / radical n)),
      SmallRadHyp β C p n ((p : ZMod (p ^ n - 1)) ^ i.val * d) A (xPow i * B) ∧
      reduceExponent p n (n / radical n) ((p : ZMod (p ^ n - 1)) ^ i.val * d) =
        1 + (p : ZMod (p ^ (n / radical n) - 1)) ^ t.val := by
  have hp := hH.prime.two_le
  have hn2 := hH.two_le_n
  have hpR := hH.lt_radical
  have hRdvd := radical_dvd_n n
  have hRle := hH.radical_le_n
  have hRpos : 0 < radical n := by omega
  have hn₀dvd : n / radical n ∣ n := Nat.div_dvd_of_dvd hRdvd
  have hn₀pos : 0 < n / radical n := Nat.div_pos hRle hRpos
  have hn₀lt : n / radical n < n := Nat.div_lt_self (by omega) (by omega)
  have hDO := hH.minimal.isDOExponent_reduceExponent hH.prime hH.odd hn₀pos hn₀dvd hn₀lt
  obtain ⟨i, t, hit⟩ := exists_pow_val_mul_reduceExponent_eq hp (by omega) hn₀pos hn₀dvd hDO
  refine ⟨i, t, ?_, hit⟩
  exact { hH with
    minimal := IsMinimalCounterexample.pow_val_mul hH.prime hH.minimal i
    sparse := IsSparseRelation.pow_val_mul hp (by omega) hH.sparse i }

/-- **Step 3: localization** (write-up: Step 3 of the proof of `prop:smallradical`,
`eq:locnorm`).  If the image of `d` in `ℤ/N_{n₀}ℤ` is `1 + p^t`, then the standing assumptions
of localization.tex hold (`LocHyp`, with `\tilde t` the canonical lift of `t`), and
`prop:localized` (`exists_localizedRelation`) gives `v, φ₀, φ₁, B₁, 𝒴` with `|𝒴| ≤ 21`, such
that `(A₁, B₁)`, `A₁ = A F`, `F = Π (φ₀ + X^{-\tilde t} φ₁)`, is a relation for `d`, `F(p) ≠ 0`,
`1 ≤ v ≤ V₁`, `‖A₁‖₁ + ‖B₁‖₁ ≤ p^{2v+θ}`, the residues of the exponents of `B₁` lie in `𝒴` and
those of `A₁` in `supp₀ A ∪ (supp₀ A - t)`.  Uses Step 1 (`radical_sizes`, `n0_large`). -/
theorem SmallRadHyp.exists_localized (hH : SmallRadHyp β C p n d A B) {n₀ R : ℕ}
    (hR : R = radical n) (hn : n = n₀ * R) {t : ZMod n₀}
    (himg : reduceExponent p n n₀ d = 1 + (p : ZMod (p ^ n₀ - 1)) ^ t.val) :
    ∃ (tt : ZMod n) (v : ℕ) (φ₀ φ₁ : CyclicPoly R) (B₁ : CyclicPoly n) (Y : Finset (ZMod n₀)),
      residue n₀ tt = t ∧ 1 ≤ v ∧ v ≤ locV1 p R (locM0 A B) (locM1 A B) ∧ Y.card ≤ 21 ∧
      IsRelation p n d (A * locF n n₀ tt φ₀ φ₁) B₁ ∧
      evalAtP p n (locF n n₀ tt φ₀ φ₁) ≠ 0 ∧
      (∀ j ∈ supp B₁, residue n₀ j ∈ Y) ∧
      (∀ j ∈ supp (A * locF n n₀ tt φ₀ φ₁),
        residue n₀ j ∈ supp0 n₀ A ∪ (supp0 n₀ A).image (· - t)) ∧
      l1Norm (A * locF n n₀ tt φ₀ φ₁) + l1Norm B₁ ≤
        p ^ (2 * v + locTheta p R (locM0 A B) (locM1 A B)) := by
  obtain ⟨hn2, -, hpR, hcop6, -, -⟩ := hH.radical_sizes
  obtain ⟨h4000, -⟩ := hH.n0_large
  have hp50 := hH.two_pow_le
  have hRle := hH.radical_le_n
  have hRpos : 0 < R := by rw [hR]; omega
  have hn₀R : n / radical n = n₀ := by
    rw [← hR, hn, Nat.mul_div_cancel _ hRpos]
  rw [hn₀R, ← hR] at h4000
  have hn₀pos : 0 < n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h | h
    · rw [h, zero_mul] at hn; omega
    · exact h
  have : NeZero n := ⟨by omega⟩
  have hdvd : n₀ ∣ n := ⟨R, hn⟩
  have hLoc : LocHyp p n n₀ R d t (liftRes n t) :=
    { n_eq := hn
      n₀_pos := hn₀pos
      R_pos := hRpos
      prime := hH.prime
      five_le_p := by omega
      five_le_n := by omega
      coprime_six := hcop6
      radical_eq := hR
      a3 := hH.minimal.1.2.1.a3
      image_eq := himg
      residue_tt := residue_liftRes hdvd t }
  obtain ⟨-, hA, hA7, -, -⟩ := hH.sparse
  have hA0 : A ≠ 0 := fun h => hA (h ▸ evalAtP_zero)
  obtain ⟨v, φ₀, φ₁, B₁, Y, hv1, hvV, hY, -, hrel, hF, hB₁, hA₁, hnorm⟩ :=
    exists_localizedRelation hLoc hH.sparse.1 hA0 (by rw [hR]; omega) h4000
  exact ⟨liftRes n t, v, φ₀, φ₁, B₁, Y, residue_liftRes hdvd t, hv1, hvV, by omega, hrel, hF, hB₁,
    hA₁, hnorm⟩

/-- **Step 4: the strip datum** (write-up: Step 4 of the proof of `prop:smallradical`,
`eq:fhe`).  Let `n = n₀ R` with `R = rad(n) ≥ 2`, and let `𝒫 ⊆ ℤ/n₀ℤ` have at most `29`
elements.  `cor:factorization` with `k = 29`, `Λ = R³`, and `lem:gammacoprime` give a strip
datum `(h, L, e, α, γ)` for `n` with `L = R f`, `n₀ = f h`, `gcd(γ, L) = 1`,
`f e ≤ R^{4c₀}` and `|[e y]_h| ≤ h/(R³ f)` for `y ∈ 𝒫`. -/
theorem exists_descentDatum {n₀ R : ℕ} (hR : R = radical n) (hn : n = n₀ * R) (hR2 : 2 ≤ R)
    (hn₀ : 1 ≤ n₀) (P : Finset (ZMod n₀)) (hP : P.card ≤ 29) :
    ∃ (S : StripDatum n) (f : ℕ), 0 < f ∧ S.m = R * f ∧ n₀ = f * S.h ∧
      IsCoprime S.γ (S.m : ℤ) ∧ f * S.e ≤ R ^ (4 * srC0) ∧
      ∀ y ∈ P, |centredResidue S.h ((S.e : ℤ) * (y.val : ℤ))| * R ^ 3 * f ≤ S.h := by
  have hrad : ∀ ℓ ∈ n₀.primeFactors, ℓ ∣ R := by
    intro ℓ hℓ
    have hn0 : n ≠ 0 := by rw [hn]; positivity
    have : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      (Nat.dvd_of_mem_primeFactors hℓ).trans ⟨R, hn⟩, hn0⟩
    rw [hR]
    exact Finset.dvd_prod_of_mem _ this
  have hΛ : 2 ≤ R ^ 3 := le_trans hR2 (Nat.le_self_pow (by norm_num) R)
  obtain ⟨f, h, e, hf, hh, he, hn₀fh, hcop, hfe, hy⟩ :=
    exists_factorization 29 (by norm_num) hn₀ hR2 hrad P hP hΛ
  obtain ⟨α, γ, hbez, hγ⟩ :=
    exists_bezout_isCoprime (m := R * f) hh (Nat.mul_pos (by omega) hf) he hcop
  refine ⟨⟨h, R * f, e, α, γ, hh, Nat.mul_pos (by omega) hf, he,
    by rw [hn, hn₀fh]; ring, hbez⟩, f, hf, rfl, hn₀fh, hγ, ?_, ?_⟩
  · have : (R ^ 3 * R) ^ gcdApproxExponent 29 = R ^ (4 * srC0) := by
      rw [← pow_succ, ← pow_mul]
      rfl
    rw [← this]
    exact hfe
  · intro y hyP
    have := hy y hyP
    push_cast at this ⊢
    exact this

/-- **Properties of `L = R f`** (write-up: `eq:Lprops` in Step 4 of the proof of
`prop:smallradical`): if every prime factor of `n ≥ 2` exceeds `p ≥ 5`, `R = rad(n)`, `f ∣ n`
and `f e ≤ R^{4c₀}` with `e ≥ 1`, then `gcd(L, 6) = 1`, `P⁻(L) > p`, `R ≤ L ≤ R^{4c₀+1}`, and
`L`, `R` and `n` have the same prime factors. -/
theorem descent_Lprops {R f e : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n) (hR : R = radical n)
    (hgt : ∀ ℓ ∈ n.primeFactors, p < ℓ) (hf : f ∣ n) (he : 1 ≤ e)
    (hfe : f * e ≤ R ^ (4 * srC0)) :
    Nat.Coprime (R * f) 6 ∧ p < (R * f).minFac ∧ R ≤ R * f ∧ R * f ≤ R ^ (4 * srC0 + 1) ∧
      (R * f).primeFactors = R.primeFactors ∧ R.primeFactors = n.primeFactors := by
  have hRprimes : R.primeFactors = n.primeFactors := by
    rw [hR]
    exact Nat.primeFactors_prod_primeFactors n
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hf
    omega
  have hR0 : R ≠ 0 := by
    rw [hR]
    exact (Finset.prod_pos fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).pos).ne'
  have hfprimes : f.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hf (by omega)
  have hRfprimes : (R * f).primeFactors = R.primeFactors := by
    rw [Nat.primeFactors_mul hR0 hf0, hRprimes]
    exact Finset.union_eq_left.mpr hfprimes
  have hgt' : ∀ ℓ ∈ (R * f).primeFactors, p < ℓ := by
    rw [hRfprimes, hRprimes]
    exact hgt
  have hf1 : f ≤ R ^ (4 * srC0) := le_trans (Nat.le_mul_of_pos_right f he) hfe
  have hne : (R * f).primeFactors.Nonempty := by
    rw [hRfprimes, hRprimes]
    exact Nat.nonempty_primeFactors.mpr (by omega)
  have hRf1 : R * f ≠ 1 := by
    intro h1
    rw [h1, Nat.primeFactors_one] at hne
    exact Finset.not_nonempty_empty hne
  refine ⟨?_, ?_, Nat.le_mul_of_pos_right R (Nat.pos_of_ne_zero hf0), ?_, hRfprimes, hRprimes⟩
  · apply Nat.coprime_of_dvd
    intro k hk hk1 hk6
    have := hgt' k (Nat.mem_primeFactors.mpr ⟨hk, hk1, Nat.mul_ne_zero hR0 hf0⟩)
    have := Nat.le_of_dvd (by norm_num) hk6
    have : k ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hk
    omega
  · exact hgt' _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hRf1, Nat.minFac_dvd _,
      Nat.mul_ne_zero hR0 hf0⟩)
  · rw [pow_succ, mul_comm (R ^ (4 * srC0))]
    exact Nat.mul_le_mul_left R hf1

/-- **Step 5: the DO triples** (write-up: Step 5 of the proof of `prop:smallradical`).
For every prime `ℓ ∣ n`, `n/ℓ` is a proper divisor of `n`, so the image of `d` in `ℤ/N_{n/ℓ}ℤ` is a
DO exponent `p^{b_ℓ} + p^{b'_ℓ}` (`lem:minimal`); since `n₀ ∣ n/ℓ` and the DO representation is
unique, the residues of `b_ℓ, b'_ℓ` modulo `n₀` are `0` and `t` in some order. -/
theorem exists_tripleExponents (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmin : IsMinimalCounterexample p n d)
    {n₀ R : ℕ} (hR : R = radical n) (hn : n = n₀ * R) {t : ZMod n₀}
    (himg : reduceExponent p n n₀ d = 1 + (p : ZMod (p ^ n₀ - 1)) ^ t.val) :
    ∃ b b' : ℕ → ZMod n,
      (∀ ℓ ∈ n.primeFactors, reduceExponent p n (n / ℓ) d =
        (p : ZMod (p ^ (n / ℓ) - 1)) ^ (b ℓ).val + (p : ZMod (p ^ (n / ℓ) - 1)) ^ (b' ℓ).val) ∧
      ∀ ℓ ∈ n.primeFactors, (residue n₀ (b ℓ) = 0 ∧ residue n₀ (b' ℓ) = t) ∨
        (residue n₀ (b ℓ) = t ∧ residue n₀ (b' ℓ) = 0) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hn0 : 0 < n := hmin.1.1
  have : NeZero n := ⟨hn0.ne'⟩
  have hn₀pos : 0 < n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h | h
    · rw [h, zero_mul] at hn; omega
    · exact h
  have : NeZero n₀ := ⟨hn₀pos.ne'⟩
  have hex : ∀ ℓ, ∃ i j : ℕ, ℓ ∈ n.primeFactors → i < n / ℓ ∧ j < n / ℓ ∧
      reduceExponent p n (n / ℓ) d =
        (p : ZMod (p ^ (n / ℓ) - 1)) ^ i + (p : ZMod (p ^ (n / ℓ) - 1)) ^ j := by
    intro ℓ
    by_cases hℓ : ℓ ∈ n.primeFactors
    · have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hdvd : n / ℓ ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hℓ)
      have hpos : 0 < n / ℓ :=
        Nat.div_pos (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hℓ)) hℓp.pos
      have hlt : n / ℓ < n := Nat.div_lt_self hn0 hℓp.one_lt
      obtain ⟨i, j, hij, hj, heq⟩ := hmin.isDOExponent_reduceExponent hp hodd hpos hdvd hlt
      exact ⟨i, j, fun _ => ⟨by omega, hj, heq⟩⟩
    · exact ⟨0, 0, fun h => absurd h hℓ⟩
  choose i j hij using hex
  have hval : ∀ ℓ ∈ n.primeFactors, ((i ℓ : ZMod n)).val = i ℓ ∧ ((j ℓ : ZMod n)).val = j ℓ := by
    intro ℓ hℓ
    obtain ⟨hi, hj, -⟩ := hij ℓ hℓ
    have hle : n / ℓ ≤ n := Nat.div_le_self n ℓ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  refine ⟨fun ℓ => (i ℓ : ZMod n), fun ℓ => (j ℓ : ZMod n), ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨-, -, heq⟩ := hij ℓ hℓ
    obtain ⟨h1, h2⟩ := hval ℓ hℓ
    simp only
    rw [h1, h2]
    exact heq
  · intro ℓ hℓ
    obtain ⟨hi, hj, heq⟩ := hij ℓ hℓ
    obtain ⟨h1, h2⟩ := hval ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hdvd : n / ℓ ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hℓ)
    have hpos : 0 < n / ℓ :=
      Nat.div_pos (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hℓ)) hℓp.pos
    have hℓR : ℓ ∣ R := by rw [hR]; exact Finset.dvd_prod_of_mem _ hℓ
    have hn₀dvd : n₀ ∣ n / ℓ := ⟨R / ℓ, by rw [hn, Nat.mul_div_assoc _ hℓR]⟩
    have h3 := congrArg (reduceExponent p (n / ℓ) n₀) heq
    rw [reduceExponent_reduceExponent hp.two_le hn0 hn₀pos hn₀dvd hdvd, himg,
      reduceExponent_pow_add_pow hp.two_le hpos hn₀pos hn₀dvd] at h3
    have h4 : (p : ZMod (p ^ n₀ - 1)) ^ (0 : ℕ) + (p : ZMod (p ^ n₀ - 1)) ^ t.val =
        (p : ZMod (p ^ n₀ - 1)) ^ i ℓ + (p : ZMod (p ^ n₀ - 1)) ^ j ℓ := by
      rw [pow_zero]
      exact h3
    have hres : ∀ k : ℕ, k < n → residue n₀ ((k : ZMod n)) = (k : ZMod n₀) := by
      intro k hk
      unfold residue
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    have hle : n / ℓ ≤ n := Nat.div_le_self n ℓ
    simp only
    rw [hres _ (by omega), hres _ (by omega)]
    rcases natCast_eq_of_pow_add_pow_eq hp5 hn₀pos h4 with ⟨a, b⟩ | ⟨a, b⟩
    · left
      rw [← a, ← b, ZMod.natCast_zmod_val, Nat.cast_zero]
      exact ⟨rfl, rfl⟩
    · right
      rw [← a, ← b, ZMod.natCast_zmod_val, Nat.cast_zero]
      exact ⟨rfl, rfl⟩

/-- `[e·0]_h = 0` (write-up: Step 5 of the proof of `prop:smallradical`). -/
theorem centredResidue_mul_zero (h : ℕ) (e : ℤ) : centredResidue h (e * ((0 : ℕ) : ℤ)) = 0 := by
  have hneg : ¬ ((h : ℤ) < 0) := not_lt.mpr (by positivity)
  simp only [Nat.cast_zero, mul_zero, centredResidue, Int.zero_emod]
  exact ite_eq_right_iff.mpr fun h' => absurd h' hneg

/-- **Step 5: the radius** (write-up: `eq:Wsmall` in Step 5 of the proof of
`prop:smallradical`).  If `|[e y]_h| ≤ h/(R³ f)` for `y ∈ 𝒫 ∋ t`, the residues modulo `n₀` of
the exponents of `A₁` lie in `𝒫 ∪ (𝒫 - t)`, those of `B₁` in `𝒫`, and those of `b_ℓ, b'_ℓ` are
`0` and `t`, then the radius `W` of `(A₁, B₁)` and `𝒯 = {τ_ℓ}` satisfies `W ≤ 2h/(R³ f)`.  Uses
`centredResidue_mul_val_residue`, `abs_centredResidue_mul_val_sub_le`. -/
theorem radius_mul_le_of_residues (S : StripDatum n) {n₀ R f : ℕ} (hh : S.h ∣ n₀)
    (hn₀ : n₀ ∣ n) {t : ZMod n₀} (P : Finset (ZMod n₀)) (ht : t ∈ P)
    (hP : ∀ y ∈ P, |centredResidue S.h ((S.e : ℤ) * (y.val : ℤ))| * R ^ 3 * f ≤ S.h)
    {A₁ B₁ : CyclicPoly n} (hA₁ : ∀ j ∈ supp A₁, residue n₀ j ∈ P ∪ P.image (· - t))
    (hB₁ : ∀ j ∈ supp B₁, residue n₀ j ∈ P) {b b' : ℕ → ZMod n}
    (hbb' : ∀ ℓ ∈ S.m.primeFactors, (residue n₀ (b ℓ) = 0 ∧ residue n₀ (b' ℓ) = t) ∨
      (residue n₀ (b ℓ) = t ∧ residue n₀ (b' ℓ) = 0)) :
    S.radius A₁ B₁ (S.twistedTriples b b') * R ^ 3 * f ≤ 2 * S.h := by
  classical
  have hh0 : (0 : ℤ) ≤ S.h := by positivity
  have hM : (0 : ℤ) ≤ (R : ℤ) ^ 3 * f := by positivity
  -- the bound for a residue
  have hres : ∀ y : ZMod n₀, (y ∈ P ∨ y = 0 ∨ ∃ y' ∈ P, y = y' - t) →
      |centredResidue S.h ((S.e : ℤ) * (y.val : ℤ))| * R ^ 3 * f ≤ 2 * S.h := by
    intro y hy
    rcases hy with hy | rfl | ⟨y', hy', rfl⟩
    · linarith [hP y hy]
    · rw [ZMod.val_zero, centredResidue_mul_zero]
      simp only [abs_zero, zero_mul]
      linarith
    · have h1 := abs_centredResidue_mul_val_sub_le hh (S.e : ℤ) y' t
      have h2 := hP y' hy'
      have h3 := hP t ht
      calc |centredResidue S.h ((S.e : ℤ) * ((y' - t).val : ℤ))| * R ^ 3 * f
          = |centredResidue S.h ((S.e : ℤ) * ((y' - t).val : ℤ))| * ((R : ℤ) ^ 3 * f) := by ring
        _ ≤ (|centredResidue S.h ((S.e : ℤ) * (y'.val : ℤ))| +
              |centredResidue S.h ((S.e : ℤ) * (t.val : ℤ))|) * ((R : ℤ) ^ 3 * f) :=
            mul_le_mul_of_nonneg_right h1 hM
        _ ≤ 2 * S.h := by linarith
  have key : ∀ x ∈ S.exponents A₁ B₁ (S.twistedTriples b b'),
      ((centredResidue S.h ((S.e : ℤ) * (x.val : ℤ))).natAbs : ℤ) * R ^ 3 * f ≤ 2 * S.h := by
    intro x hx
    rw [Int.natCast_natAbs, ← centredResidue_mul_val_residue hh hn₀]
    apply hres
    simp only [StripDatum.exponents, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with (hx | hx) | ⟨τ, hτ, hx⟩
    · rcases Finset.mem_union.mp (hA₁ x hx) with h | h
      · exact Or.inl h
      · obtain ⟨y', hy', hyx⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inr ⟨y', hy', hyx.symm⟩)
    · exact Or.inl (hB₁ x hx)
    · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hτ
      simp only [StripDatum.twistedTriple, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hbb' ℓ hℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with rfl | rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (h2 ▸ ht)
      · exact Or.inl (h1 ▸ ht)
      · exact Or.inr (Or.inl h2)
  rcases (S.exponents A₁ B₁ (S.twistedTriples b b')).eq_empty_or_nonempty with hE | hE
  · simp [StripDatum.radius, hE]
  · obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup _ hE
      (fun b => (centredResidue S.h ((S.e : ℤ) * (b.val : ℤ))).natAbs)
    have := key x hx
    rw [StripDatum.radius, hsup]
    exact_mod_cast this

/-- **Step 6: the lift of `A₁ = A F`** (write-up: Step 6 of the proof of
`prop:smallradical`). If `A(p) ≠ 0`, `p ∤ m`, `A` has fewer than `P⁻(m)` terms, `F(p) ≠ 0` and
`|[e a]_h| + |[e j]_h| < h/2` for `a ∈ supp A`, `j ∈ supp F`, then `(A F)^*` does not vanish at
any primitive pair.  Uses `prop:primitive` (`chi_liftPoly_ne_zero`), `lem:liftF`,
`lem:liftproduct` and `chi_mul`. -/
theorem liftNonvanishing_mul_locF (S : StripDatum n) (hp : p.Prime) {n₀ R : ℕ}
    (hS : SubringSetup n n₀ R) (hR : R = radical n) (hh : S.h ∣ n₀) (hpm : ¬ p ∣ S.m)
    (hA : evalAtP p n A ≠ 0) (hterms : numTerms A < S.m.minFac) (tt : ZMod n)
    (φ₀ φ₁ : CyclicPoly R) (hF : evalAtP p n (locF n n₀ tt φ₀ φ₁) ≠ 0)
    (hsmall : ∀ a ∈ supp A, ∀ j ∈ supp (locF n n₀ tt φ₀ φ₁),
      2 * (|centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))| +
        |centredResidue S.h ((S.e : ℤ) * (j.val : ℤ))|) < (S.h : ℤ)) :
    S.LiftNonvanishing p (A * locF n n₀ tt φ₀ φ₁) := by
  intro ω hω hprim
  rw [S.liftPoly_mul_of_small hsmall,
    ShiftPoly.chi_mul ((S.mem_pairs p ω).1 hω).1 (S.fst_ne_zero_of_mem_pairs hp hω)]
  exact mul_ne_zero (S.chi_liftPoly_ne_zero hp hA hpm (Or.inr hterms) hω hprim)
    (S.liftNonvanishing_locF hp hS hR hh hpm tt φ₀ φ₁ hF ω hω hprim)

end DembowskiOstrom.SmallRadical
