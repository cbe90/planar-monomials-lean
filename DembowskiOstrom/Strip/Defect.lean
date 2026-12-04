module

public import DembowskiOstrom.Strip.Transfer

@[expose] public section

/-!
# The height inequality on the strip

Write-up: `strip.tex`, Section "Transfer" (`sec:striptransfer`): the group `𝐔̄_T` (before
`cor:stripdefect`) and `cor:stripdefect`.

* `S.Ubar p A B 𝒯 T` is `𝐔̄_T ⊆ H_{G_T,σ_T} × H_{G_T,σ_T}`, the pairs whose pullback along
  `π_T` lies in `𝐔`.
* `S.stripDefect p A B 𝒯 W J` is the defect
  `min{1, (2W + e(J-1))/h} + (‖A‖₁ + ‖B‖₁ + 3|𝒯|) p^{-J}` of `cor:stripdefect`.

Proofs use `prop:striptransfer`, `lem:Hstrip`(b), `lem:smoothed`(a)(c), `prop:graph`(c)
(files `Configurations/Smoothed`, `Graph`).
-/

namespace DembowskiOstrom

open CyclicPoly

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

/-- `𝐔̄_T = {(x̄, ȳ) ∈ H_{G_T,σ_T}² : (π_T^* x̄, π_T^* ȳ) ∈ 𝐔}` (write-up: before
`cor:stripdefect`). -/
def Ubar (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) (T : ℕ) :
    AddSubgroup (FamilyPair (ZMod T × ZMod S.m)) :=
  (S.groupU p A B 𝒯).comap
      ((Strip.pullbackHom (S.πT T)).prodMap (Strip.pullbackHom (S.πT T))) ⊓
    (configurations p (S.σT T)).prod (configurations p (S.σT T))

theorem mem_Ubar_iff {p : ℕ} {A B : CyclicPoly n} {𝒯 : Finset (DOTriple S.m n)} {T : ℕ}
    {xy : FamilyPair (ZMod T × ZMod S.m)} :
    xy ∈ S.Ubar p A B 𝒯 T ↔
      (pullback (S.πT T) xy.1, pullback (S.πT T) xy.2) ∈ S.groupU p A B 𝒯 ∧
        xy.1 ∈ configurations p (S.σT T) ∧ xy.2 ∈ configurations p (S.σT T) :=
  Iff.rfl

/-- **`𝐔̄_T ≅ 𝐔_T`** (write-up: before `cor:stripdefect`): `(x̄, ȳ) ↦ (π_T^* x̄, π_T^* ȳ)` is an
isomorphism from `𝐔̄_T` onto `𝐔_T`; in particular they have the same cardinality.  Uses
`lem:Hstrip`(b). -/
theorem card_Ubar (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n)) (T : ℕ) :
    Nat.card (S.Ubar p A B 𝒯 T) = Nat.card (S.UT p A B 𝒯 T) := by
  let f : S.Ubar p A B 𝒯 T → S.UT p A B 𝒯 T := fun xy =>
    ⟨(pullback (S.πT T) xy.1.1, pullback (S.πT T) xy.1.2), by
      obtain ⟨hU, hx, hy⟩ := (S.mem_Ubar_iff).1 xy.2
      exact AddSubgroup.mem_inf.2 ⟨hU, AddSubgroup.mem_prod.2
        ⟨S.pullback_piT_mem_periodicConfigs p T hx, S.pullback_piT_mem_periodicConfigs p T hy⟩⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      simp only [f, Prod.mk.injEq] at h
      apply Subtype.ext
      exact Prod.ext (S.pullback_piT_injective T h.1) (S.pullback_piT_injective T h.2)
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨hU, hT⟩ := AddSubgroup.mem_inf.1 hxy
      obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.1 hT
      obtain ⟨x', hx', rfl⟩ := S.exists_pullback_piT_eq p T hx
      obtain ⟨y', hy', rfl⟩ := S.exists_pullback_piT_eq p T hy
      exact ⟨⟨(x', y'), (S.mem_Ubar_iff).2 ⟨hU, hx', hy'⟩⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

/-- The defect `min{1, (2W + e(J-1))/h} + (‖A‖₁ + ‖B‖₁ + 3|𝒯|) p^{-J}` of `cor:stripdefect`
(also condition (c) of `lem:tripling`). -/
noncomputable def stripDefect (p : ℕ) (A B : CyclicPoly n) (𝒯 : Finset (DOTriple S.m n))
    (W J : ℕ) : ℝ :=
  min 1 (((2 * W + S.e * (J - 1) : ℕ) : ℝ) / (S.h : ℝ)) +
    ((l1Norm A + l1Norm B + 3 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J

open Classical in
/-- **The sites outside `I_J`** (write-up: proof of `cor:stripdefect`, the number `β₀`):
`∑_i 2·[i ∉ I_J] ≤ 2 min{1, (2W + e(J-1))/h} · n`, i.e. the proportion of sites outside
`I_J` is at most `min{1, (2W + e(J-1))/h}`.  Uses `prop:striptransfer`(b). -/
theorem sum_ite_goodSites_le [NeZero n] (W : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ i : ZMod n, (if i ∈ S.goodSites W J then (0 : ℝ) else 2) ≤
      2 * min 1 (((2 * W + S.e * (J - 1) : ℕ) : ℝ) / (S.h : ℝ)) * n := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  set c := (Finset.univ.filter fun i : ZMod n => ¬ i ∈ S.goodSites W J).card with hc
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : ZMod n => i ∈ S.goodSites W J)
  have hgood : (Finset.univ.filter fun i : ZMod n => i ∈ S.goodSites W J).card =
      S.m * (S.h - 2 * W - S.e * (J - 1)) := by
    rw [← S.ncard_goodSites W hJ, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [Finset.card_univ, ZMod.card, hgood, ← hc] at hsplit
  have hn : n = S.m * S.h := S.n_eq.trans (mul_comm _ _)
  set k := 2 * W + S.e * (J - 1) with hk
  have hk' : S.h - 2 * W - S.e * (J - 1) = S.h - k := by omega
  rw [hk'] at hsplit
  have hmul : S.m * S.h ≤ S.m * k + S.m * (S.h - k) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 : c ≤ n := by omega
  have hc2 : c ≤ S.m * k := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  have hhpos : (0 : ℝ) < S.h := by exact_mod_cast S.h_pos
  have hmin : (c : ℝ) ≤ min 1 ((k : ℝ) / (S.h : ℝ)) * n := by
    rw [← div_le_iff₀ hnpos, le_min_iff, div_le_one hnpos, div_le_div_iff₀ hnpos hhpos]
    constructor
    · exact_mod_cast hc1
    · have h2 : (c : ℝ) ≤ S.m * k := by exact_mod_cast hc2
      have hn' : (n : ℝ) = S.m * S.h := by exact_mod_cast hn
      rw [hn']
      calc (c : ℝ) * S.h ≤ (S.m * k) * S.h := mul_le_mul_of_nonneg_right h2 hhpos.le
        _ = k * (S.m * S.h) := by ring
  linarith

/-- **The averaged inequality for a fixed translate `g`** (write-up: first half of the proof
of `cor:stripdefect`).  For `(x, y) ∈ 𝐔`, `g ∈ Σ` and `0 < δ < 1/2`,
`n⁻¹ ∑_i ({y_{κ(i)+g}}⁻_δ - {x_{κ(i)+g}}⁺_δ) ≤ 1/2 + (β₁ + β₂)/δ + 2 β₀`, where
`β₀ = min{1, (2W + e(J-1))/h}` and `β₁ + β₂ = (‖A‖₁ + ‖B‖₁ + 3|𝒯|) p^{-J}`.  Uses
`prop:striptransfer`, `lem:smoothed`(a)(c), `prop:graph`(c). -/
theorem mean_fracLower_sub_fracUpper_le [NeZero n] {p : ℕ} (hp : p.Prime)
    {d : ZMod (p ^ n - 1)} (hd : SatisfiesUpperBound p n d) {A B : CyclicPoly n}
    (hrel : IsRelation p n d A B) {𝒯 : Finset (DOTriple S.m n)}
    (h𝒯 : ∀ τ ∈ 𝒯, S.IsDOTriple p d τ) {W : ℕ} (hW : S.radius A B 𝒯 ≤ W)
    {J : ℕ} (hJ : 1 ≤ J) {x y : Strip S.m → UnitAddCircle}
    (hxy : (x, y) ∈ S.groupU p A B 𝒯) (g : Strip S.m) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    (∑ i : ZMod n, (fracLower δ (y (S.chart i + g)) - fracUpper δ (x (S.chart i + g)))) / n ≤
      1 / 2 + ((l1Norm A + l1Norm B + 3 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J / δ +
        2 * min 1 (((2 * W + S.e * (J - 1) : ℕ) : ℝ) / (S.h : ℝ)) := by
  classical
  have hp2 := hp.two_le
  obtain ⟨z, hz⟩ := S.exists_toConfig_close_of_mem_groupU hp hrel h𝒯 hW hJ hxy g
  set X := toConfig p n z with hX
  set Y := toConfig p n (d * z) with hY
  set β : ℝ := ((l1Norm A + l1Norm B + 3 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J with hβ
  have hpJ : (0 : ℝ) < (p : ℝ) ^ J := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hβδ : 0 ≤ β / δ := div_nonneg (by positivity) hδ₀.le
  have hgraph := heightIneqWithDefect_multGraph_of_satisfiesUpperBound hp2 hd X Y ⟨z, rfl⟩ δ hδ₀ hδ₁
  rw [zero_div, add_zero, heightLower, heightUpper, ZMod.card, ← sub_div] at hgraph
  have hpt : ∀ i : ZMod n,
      fracLower δ (y (S.chart i + g)) - fracUpper δ (x (S.chart i + g)) ≤
        (fracLower δ (Y i) - fracUpper δ (X i)) + β / δ +
          (if i ∈ S.goodSites W J then 0 else 2) := by
    intro i
    split_ifs with hi
    · obtain ⟨h1, h2⟩ := hz i hi
      have e1 := abs_le.1 (abs_fracLower_sub_le hδ₀ hδ₁ (Y i) (y (S.chart i + g)))
      have e2 := abs_le.1 (abs_fracUpper_sub_le hδ₀ hδ₁ (X i) (x (S.chart i + g)))
      have h1' := div_le_div_of_nonneg_right h1 hδ₀.le
      have h2' := div_le_div_of_nonneg_right h2 hδ₀.le
      have hsum : ((l1Norm A + 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J / δ +
          ((l1Norm B + 2 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J / δ = β / δ := by
        rw [hβ]
        push_cast
        ring
      linarith [e1.1, e2.2]
    · have := fracLower_nonneg hδ₀ hδ₁ (Y i)
      have := fracUpper_le_one hδ₀ hδ₁ (X i)
      have := fracLower_le_frac hδ₀ hδ₁ (y (S.chart i + g))
      have := frac_lt_one (y (S.chart i + g))
      have := frac_le_fracUpper hδ₀ hδ₁ (x (S.chart i + g))
      have := frac_nonneg (x (S.chart i + g))
      linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) => hpt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  simp only [Finset.sum_sub_distrib] at hsum ⊢
  have hc := S.sum_ite_goodSites_le W hJ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [div_le_iff₀ hn] at hgraph
  rw [div_le_iff₀ hn]
  nlinarith

/-- **Height inequality on the strip** (write-up: `cor:stripdefect`).  If `d` satisfies
`eq:upper`, then for all `T, J ≥ 1` the set `𝐔̄_T` satisfies the height inequality with
defect `min{1, (2W + e(J-1))/h} + (‖A‖₁ + ‖B‖₁ + 3|𝒯|) p^{-J}`. -/
theorem heightIneqWithDefect_Ubar {p : ℕ} (hp : p.Prime) {d : ZMod (p ^ n - 1)}
    (hd : SatisfiesUpperBound p n d) {A B : CyclicPoly n} (hrel : IsRelation p n d A B)
    {𝒯 : Finset (DOTriple S.m n)} (h𝒯 : ∀ τ ∈ 𝒯, S.IsDOTriple p d τ) {W : ℕ}
    (hW : S.radius A B 𝒯 ≤ W) (T : ℕ) [NeZero T] {J : ℕ} (hJ : 1 ≤ J) :
    HeightIneqWithDefect (S.stripDefect p A B 𝒯 W J)
      (S.Ubar p A B 𝒯 T : Set (FamilyPair (ZMod T × ZMod S.m))) := by
  classical
  have : NeZero n := ⟨S.n_pos.ne'⟩
  intro xb yb hxy δ hδ₀ hδ₁
  obtain ⟨hU, -, -⟩ := (S.mem_Ubar_iff).1 hxy
  set β : ℝ := ((l1Norm A + l1Norm B + 3 * 𝒯.card : ℕ) : ℝ) / (p : ℝ) ^ J with hβ
  set β₀ : ℝ := min 1 (((2 * W + S.e * (J - 1) : ℕ) : ℝ) / (S.h : ℝ)) with hβ₀
  let lift : ZMod T × ZMod S.m → Strip S.m := fun gb => ((gb.1.val : ℤ), gb.2)
  have hlift : ∀ gb, S.πT T (lift gb) = gb := by
    intro gb
    ext
    · simp [πT, lift]
    · rfl
  have hmean := fun gb => S.mean_fracLower_sub_fracUpper_le hp hd hrel h𝒯 hW hJ hU (lift gb) hδ₀ hδ₁
  have hrw : ∀ gb i, fracLower δ (pullback (S.πT T) yb (S.chart i + lift gb)) -
      fracUpper δ (pullback (S.πT T) xb (S.chart i + lift gb)) =
      fracLower δ (yb (S.πT T (S.chart i) + gb)) - fracUpper δ (xb (S.πT T (S.chart i) + gb)) := by
    intro gb i
    simp only [pullback, map_add, hlift]
  simp only [hrw] at hmean
  have hsum := Finset.sum_le_sum (fun gb (_ : gb ∈ (Finset.univ : Finset (ZMod T × ZMod S.m))) =>
    hmean gb)
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_const, Finset.card_univ] at hsum
  have hinner : ∀ i : ZMod n, ∑ gb : ZMod T × ZMod S.m,
      (fracLower δ (yb (S.πT T (S.chart i) + gb)) - fracUpper δ (xb (S.πT T (S.chart i) + gb))) =
      ∑ gb, fracLower δ (yb gb) - ∑ gb, fracUpper δ (xb gb) := by
    intro i
    rw [Finset.sum_sub_distrib]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft (S.πT T (S.chart i))) (fun gb => fracLower δ (yb gb))
    · exact Equiv.sum_comp (Equiv.addLeft (S.πT T (S.chart i))) (fun gb => fracUpper δ (xb gb))
  simp only [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [mul_div_cancel_left₀ _ hn.ne'] at hsum
  have hcard : (Fintype.card (ZMod T × ZMod S.m) : ℝ) = (T : ℝ) * S.m := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    ring
  have hTm : (0 : ℝ) < (T : ℝ) * S.m := by
    have : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    have : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
    positivity
  rw [hcard] at hsum
  unfold heightLower heightUpper
  rw [hcard, ← sub_div, div_le_iff₀ hTm]
  have hβ₀0 : 0 ≤ β₀ := le_min zero_le_one (by positivity)
  have h2 : 2 * β₀ ≤ β₀ / δ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have hdef : S.stripDefect p A B 𝒯 W J / δ = β₀ / δ + β / δ := by
    rw [stripDefect, add_div]
  rw [hdef]
  nlinarith

end StripDatum

end DembowskiOstrom
