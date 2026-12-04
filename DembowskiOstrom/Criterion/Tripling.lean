module

public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Strip.Defect
public import DembowskiOstrom.Strip.Count

@[expose] public section

/-!
# Periods that are powers of three

Write-up: `criterion.tex`, Section "Periods that are powers of three" (`sec:tripling`): the
standing hypotheses (H1)–(H3) and `lem:tripling`.

Formalisation notes.

* The hypotheses (H1)–(H3), together with the standing assumption "`p` is an odd prime" and
  the choice of an integer `W ≥` radius, are bundled in `S.StripHyp p d A B 𝒯 τℓ W`.
* "Let `p(3)` and `ε(3)` be the constants of `thm:general` for `r = 3`" is formalised through
  the predicate `HasOddLiftingConstants 3 pr ε` (the part of the conclusion of
  `lifting_general` that is used, for groups of odd order); `exists_hasOddLiftingConstants`
  (in `Criterion/LiftingConstants.lean`) derives it from `lifting_general`.  Of the lifting
  chapter, this file imports only `Lifting/Defs`.
* `S.periodicGraph p T g₁ g₂` is the set `{(x, S^{g₁} x + S^{g₂} x) : x ∈ 𝐇_T}`.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- The constants `p(r)`, `ε(r)` of `thm:general`, as far as they are used in criterion.tex
and smallradical.tex: every lifting datum `(p, G, σ, U)` of index `r` and defect `ε` with
`p ≥ p(r)` and `|G|` odd is the graph of a sum of two shifts (`thm:general`(b)). -/
def HasOddLiftingConstants (r pr : ℕ) (ε : ℝ) : Prop :=
  ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G) (U : AddSubgroup (FamilyPair G)),
    pr ≤ p → IsLiftingDatum r ε p σ U → Odd (Fintype.card G) →
      ∃ i j : G, (U : Set (FamilyPair G)) = twoShiftGraph p σ i j

/-- The height inequality with defect (write-up: `def:defect`) is monotone in the defect:
if `U` satisfies it with defect `ε ≤ ε'`, it satisfies it with defect `ε'`. -/
theorem HeightIneqWithDefect.mono {G : Type*} [AddCommGroup G] [Fintype G] {ε ε' : ℝ}
    {U : Set ((G → UnitAddCircle) × (G → UnitAddCircle))} (h : HeightIneqWithDefect ε U)
    (hε : ε ≤ ε') : HeightIneqWithDefect ε' U := by
  intro x y hxy δ hδ hδ'
  refine (h x y hxy δ hδ hδ').trans ?_
  gcongr

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- **The standing hypotheses (H1)–(H3)** of criterion.tex, Sections `sec:tripling` and
`sec:return`, for a strip datum `S`: `p` is an odd prime; (H1) `d` satisfies `eq:upper`;
(H2) `(A, B)` is a relation for `d`, `𝒯` is a finite set of DO triples for `d`, and for every
prime `ℓ ∣ m` the triple `(n/ℓ, (0, m/ℓ), Q_ℓ)` is `τℓ ℓ ∈ 𝒯`; (H3) `A^*` does not vanish at
any primitive pair.  Moreover `W` is an upper bound for the radius (the write-up's `W` is the
radius itself). -/
structure StripHyp (p : ℕ) (d : ZMod (p ^ n - 1)) (A B : CyclicPoly n)
    (𝒯 : Finset (DOTriple S.m n)) (τℓ : ℕ → DOTriple S.m n) (W : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  /-- (H1) -/
  upper : SatisfiesUpperBound p n d
  /-- (H2), the relation -/
  rel : IsRelation p n d A B
  /-- (H2), the DO triples -/
  triples : ∀ τ ∈ 𝒯, S.IsDOTriple p d τ
  /-- (H2), the triples for the primes dividing `m` -/
  primeTriples : S.HasPrimeTriples 𝒯 τℓ
  /-- (H3) -/
  nonvanishing : S.LiftNonvanishing p A
  radius_le : S.radius A B 𝒯 ≤ W

/-- `{(x, S^{g₁} x + S^{g₂} x) : x ∈ 𝐇_T}`. -/
def periodicGraph (p T : ℕ) (g₁ g₂ : Strip S.m) : Set (FamilyPair (Strip S.m)) :=
  {xy | xy.1 ∈ S.periodicConfigs p T ∧ xy.2 = shift g₁ xy.1 + shift g₂ xy.1}

variable {S} {p : ℕ} {d : ZMod (p ^ n - 1)} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)}
  {τℓ : ℕ → DOTriple S.m n} {W : ℕ}

/-- **`(p, G_T, σ_T, 𝐔̄_T)` is a lifting datum of index `3`** (write-up: the claim in the proof
of `lem:tripling`, conditions (L1)–(L4)), for `T = 3 T'` prime to `m`, if condition (c) of
`lem:tripling` holds and `𝐔` contains the graph of a sum of two shifts on `𝐇_{T'}`.  Uses
`lem:Hstrip`(b), `eq:Uinvariant`, `prop:count`(c), `cor:stripdefect`, `card_Ubar`. -/
theorem isLiftingDatum_Ubar (hH : S.StripHyp p d A B 𝒯 τℓ W) {ε : ℝ}
    (hc : ∃ J : ℕ, 1 ≤ J ∧ S.stripDefect p A B 𝒯 W J ≤ ε) {T' : ℕ} [NeZero T']
    (hcop : Nat.Coprime (3 * T') S.m)
    (hL4 : ∃ g g' : Strip S.m, ∀ x ∈ S.periodicConfigs p T',
      (x, shift g x + shift g' x) ∈ S.groupU p A B 𝒯) :
    IsLiftingDatum 3 ε p (S.σT (3 * T')) (S.Ubar p A B 𝒯 (3 * T')) := by
  obtain ⟨J, hJ, hJε⟩ := hc
  refine
    { prime := hH.prime
      odd := hH.odd
      cyclic := isAddCyclic_of_surjective (ZMod.chineseRemainder hcop)
        (ZMod.chineseRemainder hcop).surjective
      dvd_card := ?_
      le_prod := inf_le_right
      shift_mem := ?_
      card_le := ?_
      heightIneq := ?_
      twoShift := ?_ }
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, mul_assoc]
    exact dvd_mul_right 3 _
  · intro x y hxy a
    obtain ⟨hU, hx, hy⟩ := (S.mem_Ubar_iff).1 hxy
    obtain ⟨g, rfl⟩ := S.πT_surjective (3 * T') a
    refine (S.mem_Ubar_iff).2 ⟨?_, shift_mem_configurations hx _, shift_mem_configurations hy _⟩
    simp only
    rw [← S.shift_pullback_piT, ← S.shift_pullback_piT]
    exact S.shift_mem_groupU hU g
  · rw [S.card_configurations_σT, S.card_Ubar]
    exact S.card_periodicConfigs_le_card_UT hH.prime hH.primeTriples hH.nonvanishing
      (by have := NeZero.pos T'; omega)
  · exact (S.heightIneqWithDefect_Ubar hH.prime hH.upper hH.rel hH.triples hH.radius_le
      (3 * T') hJ).mono hJε
  · obtain ⟨g, g', hgg'⟩ := hL4
    refine ⟨S.πT (3 * T') g, S.πT (3 * T') g', fun x hx hconst => ?_⟩
    have hper : pullback (S.πT (3 * T')) x ∈ S.periodicConfigs p T' := by
      refine (S.mem_periodicConfigs_iff).2
        ⟨pullback_mem_configurations (S.πT (3 * T')) hx, ?_⟩
      rw [shift_pullback]
      congr 1
      funext g₀
      refine hconst g₀ _ ?_
      rw [← map_nsmul]
      have h3 : (3 : ℕ) • (((T' : ℤ), (0 : ZMod S.m)) : Strip S.m) =
          ((((3 * T' : ℕ) : ℤ)), (0 : ZMod S.m)) := by
        ext <;> simp
      rw [h3]
      refine Prod.ext ?_ rfl
      show ((((3 * T' : ℕ) : ℤ)) : ZMod (3 * T')) = 0
      rw [Int.cast_natCast, ZMod.natCast_self]
    refine (S.mem_Ubar_iff).2 ⟨?_, hx, AddSubgroup.add_mem _ (shift_mem_configurations hx _)
      (shift_mem_configurations hx _)⟩
    simp only
    rw [pullback_add, ← S.shift_pullback_piT, ← S.shift_pullback_piT]
    exact hgg' _ hper

/-- **From `𝐔̄_T` to `𝐔_T`** (write-up: last paragraph of the proof of `lem:tripling`): if
`𝐔̄_T` is the graph of `S^{i₁} + S^{i₂}` on `H_{G_T,σ_T}`, then `𝐔_T` is the graph of
`S^{g₁} + S^{g₂}` on `𝐇_T` for any `g_ν ∈ Σ` with `π_T(g_ν) = i_ν`.  Uses `lem:Hstrip`(b). -/
theorem exists_UT_eq_of_Ubar_eq {T : ℕ} {i₁ i₂ : ZMod T × ZMod S.m}
    (h : (S.Ubar p A B 𝒯 T : Set (FamilyPair (ZMod T × ZMod S.m))) =
      twoShiftGraph p (S.σT T) i₁ i₂) :
    ∃ g₁ g₂ : Strip S.m,
      (S.UT p A B 𝒯 T : Set (FamilyPair (Strip S.m))) = S.periodicGraph p T g₁ g₂ := by
  obtain ⟨g₁, rfl⟩ := S.πT_surjective T i₁
  obtain ⟨g₂, rfl⟩ := S.πT_surjective T i₂
  refine ⟨g₁, g₂, Set.ext fun ⟨x, y⟩ => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · obtain ⟨hU, hT⟩ := AddSubgroup.mem_inf.1 hxy
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.1 hT
    obtain ⟨x', hx', rfl⟩ := S.exists_pullback_piT_eq p T hx
    obtain ⟨y', hy', rfl⟩ := S.exists_pullback_piT_eq p T hy
    have hmem : (x', y') ∈ (S.Ubar p A B 𝒯 T : Set (FamilyPair (ZMod T × ZMod S.m))) :=
      (S.mem_Ubar_iff).2 ⟨hU, hx', hy'⟩
    rw [h] at hmem
    obtain ⟨-, hy'eq⟩ := hmem
    refine ⟨hx, ?_⟩
    simp only at hy'eq ⊢
    rw [hy'eq, pullback_add, S.shift_pullback_piT, S.shift_pullback_piT]
  · obtain ⟨hx, hy⟩ := hxy
    simp only at hx hy
    subst hy
    obtain ⟨x', hx', rfl⟩ := S.exists_pullback_piT_eq p T hx
    have hmem : (x', shift (S.πT T g₁) x' + shift (S.πT T g₂) x') ∈
        (S.Ubar p A B 𝒯 T : Set (FamilyPair (ZMod T × ZMod S.m))) := by
      rw [h]
      exact ⟨hx', rfl⟩
    obtain ⟨hU, -, hy'⟩ := (S.mem_Ubar_iff).1 hmem
    rw [S.shift_pullback_piT, S.shift_pullback_piT, ← pullback_add]
    exact AddSubgroup.mem_inf.2 ⟨hU, AddSubgroup.mem_prod.2
      ⟨hx, S.pullback_piT_mem_periodicConfigs p T hy'⟩⟩

/-- **Periods that are powers of three** (write-up: `lem:tripling`).  Let
`p(3), ε(3)` be constants as in `thm:general` for `r = 3`.  Assume (a) `gcd(m, 6) = 1` and
`p ≥ p(3)`; (b) `𝐔` contains `(x, S^g x + S^{g'} x)` for all `x ∈ 𝐇_1`; (c) some `J ≥ 1` has
`min{1, (2W + e(J-1))/h} + (‖A‖₁ + ‖B‖₁ + 3|𝒯|) p^{-J} ≤ ε(3)`.  Then for every `s ≥ 1`,
`𝐔_{3^s} = {(x, S^{g₁} x + S^{g₂} x) : x ∈ 𝐇_{3^s}}` for some `g₁, g₂ ∈ Σ`.
Uses `thm:general`(b).  (Used in smallradical.tex, `prop:twisted`.) -/
theorem exists_UT_eq_periodicGraph (hH : S.StripHyp p d A B 𝒯 τℓ W) {pr : ℕ} {ε : ℝ}
    (hconst : HasOddLiftingConstants 3 pr ε) (hm6 : Nat.Coprime S.m 6) (hpr : pr ≤ p)
    (hb : ∃ g g' : Strip S.m, ∀ x ∈ S.periodicConfigs p 1,
      (x, shift g x + shift g' x) ∈ S.groupU p A B 𝒯)
    (hc : ∃ J : ℕ, 1 ≤ J ∧ S.stripDefect p A B 𝒯 W J ≤ ε) (s : ℕ) (hs : 1 ≤ s) :
    ∃ g₁ g₂ : Strip S.m,
      (S.UT p A B 𝒯 (3 ^ s) : Set (FamilyPair (Strip S.m))) = S.periodicGraph p (3 ^ s) g₁ g₂ := by
  have hm3 : Nat.Coprime 3 S.m := (Nat.Coprime.coprime_dvd_right (by norm_num) hm6).symm
  have hm2 : Nat.Coprime 2 S.m := (Nat.Coprime.coprime_dvd_right (by norm_num) hm6).symm
  -- one step of the induction: from period `T'` to period `3 T'`
  have step : ∀ s' : ℕ, (∃ g g' : Strip S.m, ∀ x ∈ S.periodicConfigs p (3 ^ s'),
      (x, shift g x + shift g' x) ∈ S.groupU p A B 𝒯) →
      ∃ g₁ g₂ : Strip S.m, (S.UT p A B 𝒯 (3 * 3 ^ s') : Set (FamilyPair (Strip S.m))) =
        S.periodicGraph p (3 * 3 ^ s') g₁ g₂ := by
    intro s' hL4
    have hcop : Nat.Coprime (3 * 3 ^ s') S.m := by
      rw [← pow_succ']
      exact Nat.Coprime.pow_left _ hm3
    have hU := S.isLiftingDatum_Ubar hH hc hcop hL4
    have hodd : Odd (Fintype.card (ZMod (3 * 3 ^ s') × ZMod S.m)) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_succ']
      refine Odd.mul (Odd.pow (by decide)) ?_
      rcases Nat.even_or_odd S.m with he | ho
      · exact absurd (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.1 he) hm2)
          (by norm_num)
      · exact ho
    obtain ⟨i, j, hij⟩ := hconst p _ (S.σT (3 * 3 ^ s')) _ hpr hU hodd
    exact S.exists_UT_eq_of_Ubar_eq hij
  have main : ∀ s' : ℕ, ∃ g₁ g₂ : Strip S.m,
      (S.UT p A B 𝒯 (3 * 3 ^ s') : Set (FamilyPair (Strip S.m))) =
        S.periodicGraph p (3 * 3 ^ s') g₁ g₂ := by
    intro s'
    induction s' with
    | zero => exact step 0 (by rw [pow_zero]; exact hb)
    | succ s' ih =>
      refine step (s' + 1) ?_
      obtain ⟨g₁, g₂, hg⟩ := ih
      refine ⟨g₁, g₂, fun x hx => ?_⟩
      have hmem : (x, shift g₁ x + shift g₂ x) ∈
          (S.UT p A B 𝒯 (3 * 3 ^ s') : Set (FamilyPair (Strip S.m))) := by
        rw [hg]
        exact ⟨by rw [← pow_succ']; exact hx, rfl⟩
      exact (AddSubgroup.mem_inf.1 hmem).1
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [pow_succ']
  exact main s'

end StripDatum

end DembowskiOstrom
