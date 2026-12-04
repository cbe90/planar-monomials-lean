module

public import DembowskiOstrom.Localization.Residues

@[expose] public section

/-!
# The subring `ℛ'` and collected forms

Write-up: `localization.tex`, Section "Rows and collected forms" (`sec:rows`): the
subring `ℛ' = ℤ[Y]/(Y^R-1)` (modelled by `CyclicPoly R` and the inclusion `incl`), the
coordinates `E^{(i)}` (`coord`), rows and widths (text after `def:width`), and
`lem:collected`.  Several facts about `ℛ'` proved here are also used in smallradical.tex
(`lem:liftF`).
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### Arithmetic of the decomposition `⟨j⟩ = i + n₀ q` -/

/-- `n > 0` under `SubringSetup`. -/
theorem SubringSetup.n_pos (hS : SubringSetup n n₀ R) : 0 < n := by
  rw [hS.n_eq]
  exact Nat.mul_pos hS.n₀_pos hS.R_pos

/-- `NeZero R` under `SubringSetup`. -/
theorem SubringSetup.neZeroR (hS : SubringSetup n n₀ R) : NeZero R :=
  ⟨hS.R_pos.ne'⟩

/-- `i + n₀ q < n` for `i < n₀`, `q < R`. -/
theorem lt_of_decomp (hS : SubringSetup n n₀ R) {i : ℕ} (hi : i < n₀) {q : ℕ} (hq : q < R) :
    i + n₀ * q < n := by
  rw [hS.n_eq]
  calc i + n₀ * q < n₀ + n₀ * q := by omega
    _ = n₀ * (q + 1) := by ring
    _ ≤ n₀ * R := Nat.mul_le_mul_left _ hq

/-- `⟨i + n₀ q⟩ = i + n₀ q` for `i < n₀`, `q ∈ ℤ/Rℤ`. -/
theorem val_decomp (hS : SubringSetup n n₀ R) {i : ℕ} (hi : i < n₀) (q : ZMod R) :
    (((i + n₀ * q.val : ℕ) : ZMod n)).val = i + n₀ * q.val := by
  have := hS.neZeroR
  exact ZMod.val_cast_of_lt (lt_of_decomp hS hi (ZMod.val_lt q))

/-- `(i + n₀ q) mod n₀ = i`. -/
theorem decomp_mod {i : ℕ} (hi : i < n₀) (q : ℕ) : (i + n₀ * q) % n₀ = i := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- `(i + n₀ q) / n₀ = q`. -/
theorem decomp_div {i : ℕ} (hi : i < n₀) (q : ℕ) : (i + n₀ * q) / n₀ = q := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

/-- `⟨j⟩ / n₀ < R`. -/
theorem val_div_lt (hS : SubringSetup n n₀ R) (j : ZMod n) : j.val / n₀ < R := by
  have := hS.neZero
  have h : j.val < n₀ * R := hS.n_eq ▸ ZMod.val_lt j
  exact Nat.div_lt_of_lt_mul h

/-- Every `j ∈ ℤ/nℤ` is `i + n₀ q` with `i = ⟨j⟩ mod n₀`, `q = ⌊⟨j⟩/n₀⌋`. -/
theorem eq_decomp (hS : SubringSetup n n₀ R) (j : ZMod n) :
    j = (((j.val % n₀ + n₀ * ((j.val / n₀ : ℕ) : ZMod R).val : ℕ)) : ZMod n) := by
  have := hS.neZero
  have := hS.neZeroR
  rw [ZMod.val_cast_of_lt (val_div_lt hS j), Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- Sums over `ℤ/nℤ` as double sums over `i < n₀` and `q ∈ ℤ/Rℤ`. -/
theorem sum_decomp [NeZero n] [NeZero R] (hS : SubringSetup n n₀ R) {M : Type*}
    [AddCommMonoid M] (f : ZMod n → M) :
    ∑ j, f j = ∑ i ∈ Finset.range n₀, ∑ q : ZMod R, f (((i + n₀ * q.val : ℕ) : ZMod n)) := by
  rw [← Finset.sum_product' (s := Finset.range n₀) (t := Finset.univ)
    (f := fun i (q : ZMod R) ↦ f (((i + n₀ * q.val : ℕ) : ZMod n)))]
  refine Finset.sum_nbij' (fun j ↦ (j.val % n₀, ((j.val / n₀ : ℕ) : ZMod R)))
    (fun x ↦ (((x.1 + n₀ * x.2.val : ℕ) : ZMod n))) ?_ ?_ ?_ ?_ ?_
  · intro j _
    simp [Nat.mod_lt _ hS.n₀_pos]
  · intro x _
    simp
  · intro j _
    exact (eq_decomp hS j).symm
  · intro x hx
    have hx' : x.1 < n₀ := by simpa using hx
    rw [val_decomp hS hx', decomp_mod hx', decomp_div hx', ZMod.natCast_zmod_val]
  · intro j _
    simp only
    rw [← eq_decomp hS j]

/-- The additive homomorphism `ℤ/Rℤ → ℤ/nℤ`, `q ↦ n₀ q` (defined since `n = n₀ R`). -/
def inclHom (hS : SubringSetup n n₀ R) : ZMod R →+ ZMod n where
  toFun q := ((n₀ * q.val : ℕ) : ZMod n)
  map_zero' := by simp
  map_add' q q' := by
    have := hS.neZeroR
    rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', hS.n_eq,
      Nat.mul_mod_mul_left, ← mul_add, Nat.mul_mod_mul_left, Nat.mod_mod]

/-- `q ↦ n₀ q` is injective. -/
theorem inclHom_injective (hS : SubringSetup n n₀ R) : Function.Injective (inclHom hS) := by
  have := hS.neZeroR
  intro q q' h
  have h' := congrArg ZMod.val h
  change (((n₀ * q.val : ℕ) : ZMod n)).val = (((n₀ * q'.val : ℕ) : ZMod n)).val at h'
  have hlt : ∀ x : ZMod R, n₀ * x.val < n := fun x ↦ by
    have := lt_of_decomp hS hS.n₀_pos (ZMod.val_lt x)
    omega
  rw [ZMod.val_cast_of_lt (hlt q), ZMod.val_cast_of_lt (hlt q')] at h'
  exact ZMod.val_injective R (Nat.eq_of_mul_eq_mul_left hS.n₀_pos h')

/-- `q ↦ n₀ q` is injective (as a plain function). -/
theorem incl_fun_injective (hS : SubringSetup n n₀ R) :
    Function.Injective fun q : ZMod R ↦ ((n₀ * q.val : ℕ) : ZMod n) :=
  inclHom_injective hS

/-- Extensionality for `CyclicPoly` through the coefficients. -/
theorem coeff_ext {m : ℕ} {G H : CyclicPoly m} (h : ∀ q, G.coeff q = H.coeff q) : G = H :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext h)

/-- `E = ∑_{j ∈ supp E} E_j X^j`. -/
theorem eq_sum_monomial {m : ℕ} (E : CyclicPoly m) :
    E = ∑ j ∈ supp E, monomial j (E.coeff j) := by
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [monomial, AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single E.coeff).symm

/-! ### The subring `ℛ'` and the coordinates `E^{(i)}` -/

/-- The inclusion `ℛ' → ℛ_n` is additive. -/
theorem incl_add (G H : CyclicPoly R) : incl n n₀ (G + H) = incl n n₀ G + incl n n₀ H :=
  AddMonoidAlgebra.mapDomain_add _ G H

/-- The inclusion maps `0` to `0`. -/
theorem incl_zero : incl n n₀ (0 : CyclicPoly R) = 0 :=
  AddMonoidAlgebra.mapDomain_zero _

/-- The inclusion `ℛ' → ℛ_n` is multiplicative when `n = n₀ R`. -/
theorem incl_mul (hS : SubringSetup n n₀ R) (G H : CyclicPoly R) :
    incl n n₀ (G * H) = incl n n₀ G * incl n n₀ H := by
  show AddMonoidAlgebra.mapDomain (inclHom hS) (G * H) =
    AddMonoidAlgebra.mapDomain (inclHom hS) G * AddMonoidAlgebra.mapDomain (inclHom hS) H
  exact AddMonoidAlgebra.mapDomain_mul (inclHom hS) G H

/-- The inclusion maps `1` to `1`. -/
theorem incl_one (_hS : SubringSetup n n₀ R) : incl n n₀ (1 : CyclicPoly R) = 1 := by
  rw [incl, AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.one_def]
  simp

/-- The inclusion is injective when `n = n₀ R`. -/
theorem incl_injective (hS : SubringSetup n n₀ R) :
    Function.Injective (incl n n₀ : CyclicPoly R → CyclicPoly n) :=
  AddMonoidAlgebra.mapDomain_injective (inclHom_injective hS)

/-- The coefficient of `G ∈ ℛ'` at the exponent `n₀ q` of `ℛ_n` is
`G_q` (write-up: `sec:rows`). -/
theorem coeff_incl (hS : SubringSetup n n₀ R) (G : CyclicPoly R) (q : ZMod R) :
    (incl n n₀ G).coeff ((n₀ * q.val : ℕ) : ZMod n) = G.coeff q :=
  Finsupp.mapDomain_apply_of_injective (inclHom_injective hS) G.coeff q

/-- The exponents of `incl G` are the elements `n₀ q` with `G_q ≠ 0`. -/
theorem supp_incl (hS : SubringSetup n n₀ R) (G : CyclicPoly R) :
    supp (incl n n₀ G) = (supp G).image fun q : ZMod R => ((n₀ * q.val : ℕ) : ZMod n) :=
  Finsupp.mapDomain_support_of_injective (inclHom_injective hS) G.coeff

/-- `‖G‖₁` is the same in `ℛ'` and in `ℛ_n` (write-up: `sec:rows`). -/
theorem l1Norm_incl (hS : SubringSetup n n₀ R) (G : CyclicPoly R) :
    l1Norm (incl n n₀ G) = l1Norm G := by
  rw [l1Norm_eq_sum_of_subset _ (supp_incl hS G).subset,
    Finset.sum_image fun a _ b _ h ↦ incl_fun_injective hS h]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [coeff_incl hS]

/-- The coefficients of `incl G` vanish off `n₀ ℤ/nℤ`. -/
theorem coeff_incl_eq_zero_of_residue_ne_zero (hS : SubringSetup n n₀ R) (G : CyclicPoly R)
    {x : ZMod n} (hx : residue n₀ x ≠ 0) : (incl n n₀ G).coeff x = 0 := by
  by_contra h
  have hmem : x ∈ supp (incl n n₀ G) := mem_supp_iff.mpr h
  rw [supp_incl hS, Finset.mem_image] at hmem
  obtain ⟨q, _, rfl⟩ := hmem
  apply hx
  rw [residue_natCast hS.dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- The exponents of a row `X^j G` all have the residue `j̄` (write-up: after
`def:width`). -/
theorem residue_of_mem_supp_xPow_mul_incl (hS : SubringSetup n n₀ R) (j : ZMod n)
    (G : CyclicPoly R) {j' : ZMod n} (hj' : j' ∈ supp (xPow j * incl n n₀ G)) :
    residue n₀ j' = residue n₀ j := by
  have := hS.neZero
  rw [supp_xPow_mul, Finset.mem_image] at hj'
  obtain ⟨x, hx, rfl⟩ := hj'
  rw [supp_incl hS, Finset.mem_image] at hx
  obtain ⟨q, _, rfl⟩ := hx
  rw [residue_add hS.dvd, residue_natCast hS.dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero]

/-- The coefficient of the row `X^j G` at `j + n₀ q` is `G_q` (write-up: after
`def:width`). -/
theorem coeff_xPow_mul_incl (hS : SubringSetup n n₀ R) (j : ZMod n) (G : CyclicPoly R)
    (q : ZMod R) :
    (xPow j * incl n n₀ G).coeff (j + ((n₀ * q.val : ℕ) : ZMod n)) = G.coeff q := by
  rw [coeff_xPow_mul, add_sub_cancel_left, coeff_incl hS]

/-- **Coefficients of the coordinates**: `(E^{(i)})_q = E_{i + n₀ q}` for `i < n₀`. -/
theorem coeff_coord (hS : SubringSetup n n₀ R) {i : ℕ} (hi : i < n₀) (E : CyclicPoly n)
    (q : ZMod R) : (coord n₀ R E i).coeff q = E.coeff (((i + n₀ * q.val : ℕ) : ZMod n)) := by
  have := hS.neZero
  have := hS.neZeroR
  set j₀ : ZMod n := ((i + n₀ * q.val : ℕ) : ZMod n) with hj₀
  have hv : j₀.val = i + n₀ * q.val := val_decomp hS hi q
  have hq : ((j₀.val / n₀ : ℕ) : ZMod R) = q := by
    rw [hv, decomp_div hi, ZMod.natCast_zmod_val]
  have hmod : j₀.val % n₀ = i := by rw [hv, decomp_mod hi]
  have hinj : Set.InjOn (fun j : ZMod n ↦ ((j.val / n₀ : ℕ) : ZMod R))
      {j : ZMod n | j.val % n₀ = i} := by
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    simp only at hab
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_cast_of_lt (val_div_lt hS a), ZMod.val_cast_of_lt (val_div_lt hS b)] at h1
    apply ZMod.val_injective n
    rw [← Nat.mod_add_div a.val n₀, ← Nat.mod_add_div b.val n₀, ha, hb, h1]
  have key := Finsupp.mapDomain_apply' {j : ZMod n | j.val % n₀ = i}
    (f := fun j : ZMod n ↦ ((j.val / n₀ : ℕ) : ZMod R))
    (E.coeff.filter fun j ↦ j.val % n₀ = i)
    (fun j hj ↦ by
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hj
      exact hj.2) hinj (a := j₀) hmod
  rw [hq] at key
  unfold coord
  rw [AddMonoidAlgebra.coeff_ofCoeff, key,
    Finsupp.filter_apply_pos (fun j : ZMod n ↦ j.val % n₀ = i) _ hmod]

/-- The coordinates vanish for `i ≥ n₀`. -/
theorem coord_of_le (hS : SubringSetup n n₀ R) {i : ℕ} (hi : n₀ ≤ i) (E : CyclicPoly n) :
    coord n₀ R E i = 0 := by
  unfold coord
  rw [(Finsupp.filter_eq_zero_iff _ _).mpr fun j hj ↦ absurd hj (by
    have := Nat.mod_lt j.val hS.n₀_pos
    omega), Finsupp.mapDomain_zero, AddMonoidAlgebra.ofCoeff_zero]

/-- The coefficients of `∑_{i<n₀} X^i G_i` at `i + n₀ q` (write-up: `sec:rows`). -/
theorem coeff_sum_xPow_mul_incl (hS : SubringSetup n n₀ R) (G : ℕ → CyclicPoly R) {i : ℕ}
    (hi : i < n₀) (q : ZMod R) :
    (∑ i' ∈ Finset.range n₀, xPow (i' : ZMod n) * incl n n₀ (G i')).coeff
      (((i + n₀ * q.val : ℕ) : ZMod n)) = (G i).coeff q := by
  have := hS.neZero
  have := neZero_of_dvd hS.dvd
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [coeff_xPow_mul, show ((i + n₀ * q.val : ℕ) : ZMod n) - (i : ZMod n) =
      ((n₀ * q.val : ℕ) : ZMod n) by push_cast; ring, coeff_incl hS]
  · intro i' hi' hne
    rw [coeff_xPow_mul]
    apply coeff_incl_eq_zero_of_residue_ne_zero hS
    rw [residue_sub hS.dvd, residue_natCast hS.dvd, residue_natCast hS.dvd]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, sub_ne_zero]
    intro h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt (Finset.mem_range.mp hi')] at h'
    exact hne h'.symm
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

/-- `ℛ_n` is generated by `1, X, …, X^{n₀-1}` over `ℛ'`:
`E = ∑_{i<n₀} X^i E^{(i)}` (write-up: `sec:rows`). -/
theorem sum_xPow_mul_incl_coord (hS : SubringSetup n n₀ R) (E : CyclicPoly n) :
    ∑ i ∈ Finset.range n₀, xPow (i : ZMod n) * incl n n₀ (coord n₀ R E i) = E := by
  refine coeff_ext fun j ↦ ?_
  rw [eq_decomp hS j, coeff_sum_xPow_mul_incl hS _ (Nat.mod_lt _ hS.n₀_pos),
    coeff_coord hS (Nat.mod_lt _ hS.n₀_pos)]

/-- The expression `E = ∑_{i<n₀} X^i E^{(i)}` is unique (write-up: `sec:rows`, "free
`ℛ'`-module with the basis `1, X, …, X^{n₀-1}`"). -/
theorem coord_sum_xPow_mul_incl (hS : SubringSetup n n₀ R) (G : ℕ → CyclicPoly R)
    {i : ℕ} (hi : i < n₀) :
    coord n₀ R (∑ i' ∈ Finset.range n₀, xPow (i' : ZMod n) * incl n n₀ (G i')) i = G i := by
  refine coeff_ext fun q ↦ ?_
  rw [coeff_coord hS hi, coeff_sum_xPow_mul_incl hS G hi]

/-- The coordinates are additive. -/
theorem coord_add (E E' : CyclicPoly n) (i : ℕ) :
    coord n₀ R (E + E') i = coord n₀ R E i + coord n₀ R E' i := by
  apply AddMonoidAlgebra.coeff_injective
  simp only [coord, AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_add,
    Finsupp.filter_add, Finsupp.mapDomain_add]

/-- The coordinates are `ℛ'`-linear. -/
theorem coord_incl_mul (hS : SubringSetup n n₀ R) (G : CyclicPoly R) (E : CyclicPoly n)
    (i : ℕ) : coord n₀ R (incl n n₀ G * E) i = G * coord n₀ R E i := by
  by_cases hi : i < n₀
  · conv_lhs => rw [← sum_xPow_mul_incl_coord hS E, Finset.mul_sum]
    have : ∀ i' ∈ Finset.range n₀, incl n n₀ G * (xPow (i' : ZMod n) * incl n n₀ (coord n₀ R E i'))
        = xPow (i' : ZMod n) * incl n n₀ (G * coord n₀ R E i') := fun i' _ ↦ by
      rw [incl_mul hS]
      ring
    rw [Finset.sum_congr rfl this, coord_sum_xPow_mul_incl hS _ hi]
  · rw [coord_of_le hS (not_lt.mp hi), coord_of_le hS (not_lt.mp hi), mul_zero]

/-- `‖E‖₁ = ∑_i ‖E^{(i)}‖₁` (write-up: proof of `lem:collected`(b)). -/
theorem l1Norm_eq_sum_coord (hS : SubringSetup n n₀ R) (E : CyclicPoly n) :
    l1Norm E = ∑ i ∈ Finset.range n₀, l1Norm (coord n₀ R E i) := by
  have := hS.neZero
  have := hS.neZeroR
  rw [l1Norm_eq_sum_of_subset E (Finset.subset_univ _), sum_decomp hS]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [l1Norm_eq_sum_of_subset (coord n₀ R E i) (Finset.subset_univ _)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [coeff_coord hS (Finset.mem_range.mp hi)]

/-- `supp₀ E` is the set of the classes of the indices `i < n₀` with `E^{(i)} ≠ 0`
(write-up: proof of `lem:conjugation`). -/
theorem supp0_eq_coord (hS : SubringSetup n n₀ R) (E : CyclicPoly n) :
    supp0 n₀ E = ((Finset.range n₀).filter fun i => coord n₀ R E i ≠ 0).image
      fun i : ℕ => (i : ZMod n₀) := by
  have := hS.neZero
  ext s
  simp only [supp0, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hi := Nat.mod_lt j.val hS.n₀_pos
    refine ⟨j.val % n₀, ⟨hi, fun h0 ↦ ?_⟩, ?_⟩
    · have := coeff_coord hS hi E ((j.val / n₀ : ℕ) : ZMod R)
      rw [h0, ← eq_decomp hS j] at this
      exact (mem_supp_iff.mp hj) this.symm
    · rw [residue, ZMod.natCast_mod]
  · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, (coord n₀ R E i).coeff q ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hne (coeff_ext fun q ↦ by rw [hall q]; rfl)
    rw [coeff_coord hS hi] at hq
    refine ⟨((i + n₀ * q.val : ℕ) : ZMod n), mem_supp_iff.mpr hq, ?_⟩
    rw [residue_natCast hS.dvd]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]

/-- The width condition in the form of `def:width`: for `k < n₀`, `E` has width at
most `k` iff `E^{(i)} = 0` for `k < i < n₀` (write-up: after `def:width`). -/
theorem hasWidthLE_iff_coord (hS : SubringSetup n n₀ R) {k : ℕ} (_hk : k < n₀)
    (E : CyclicPoly n) :
    HasWidthLE n₀ k E ↔ ∀ i, k < i → i < n₀ → coord n₀ R E i = 0 := by
  have hval : ∀ j : ZMod n, (residue n₀ j).val = j.val % n₀ := fun j ↦ by
    rw [residue, ZMod.val_natCast]
  constructor
  · intro hw i hki hi
    refine coeff_ext fun q ↦ ?_
    rw [coeff_coord hS hi]
    by_contra hne
    have := hw _ (mem_supp_iff.mpr hne)
    rw [hval, val_decomp hS hi, decomp_mod hi] at this
    show False
    omega
  · intro hc j hj
    rw [hval]
    by_contra hgt
    have hlt := Nat.mod_lt j.val hS.n₀_pos
    have h0 := hc _ (by omega) hlt
    have := coeff_coord hS hlt E ((j.val / n₀ : ℕ) : ZMod R)
    rw [h0, ← eq_decomp hS j] at this
    exact (mem_supp_iff.mp hj) this.symm

/-! ### Collected forms (`lem:collected`) -/

/-- The coordinates of a monomial. -/
theorem coord_monomial (j : ZMod n) (c : ℤ) (i : ℕ) :
    coord n₀ R (monomial j c) i =
      if j.val % n₀ = i then monomial ((j.val / n₀ : ℕ) : ZMod R) c else 0 := by
  unfold coord monomial
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_single]
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos (fun j : ZMod n ↦ j.val % n₀ = i) h,
      Finsupp.mapDomain_single, AddMonoidAlgebra.coeff_single]
  · rw [Finsupp.filter_single_of_neg (fun j : ZMod n ↦ j.val % n₀ = i) h,
      Finsupp.mapDomain_zero, AddMonoidAlgebra.coeff_zero]

/-- The collected form of a monomial: `(c X^{i + n₀ q})° = c p^i Y^q`. -/
theorem collected_monomial (hn₀ : 0 < n₀) (j : ZMod n) (c : ℤ) :
    collected n₀ R p (monomial j c) =
      monomial ((j.val / n₀ : ℕ) : ZMod R) ((p : ℤ) ^ (j.val % n₀) * c) := by
  unfold collected
  simp only [coord_monomial, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt _ hn₀))]
  unfold monomial
  rw [AddMonoidAlgebra.smul_single']

/-- `0° = 0`. -/
theorem collected_zero : collected n₀ R p (0 : CyclicPoly n) = 0 := by
  unfold collected
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : coord n₀ R (0 : CyclicPoly n) i = 0 := by
    unfold coord
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.filter_zero, Finsupp.mapDomain_zero,
      AddMonoidAlgebra.ofCoeff_zero]
  rw [this, smul_zero]
/-- `E ↦ E°` is additive (write-up: `lem:collected`(a)). -/
theorem collected_add (E E' : CyclicPoly n) :
    collected n₀ R p (E + E') = collected n₀ R p E + collected n₀ R p E' := by
  unfold collected
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coord_add, smul_add]

/-- `E ↦ E°` as an additive homomorphism. -/
noncomputable def collectedHom (n₀ R p : ℕ) (n : ℕ) : CyclicPoly n →+ CyclicPoly R where
  toFun := collected n₀ R p
  map_zero' := collected_zero
  map_add' := collected_add

/-- `(∑ E_i)° = ∑ E_i°`. -/
theorem collected_sum {ι : Type*} (s : Finset ι) (E : ι → CyclicPoly n) :
    collected n₀ R p (∑ i ∈ s, E i) = ∑ i ∈ s, collected n₀ R p (E i) :=
  map_sum (collectedHom n₀ R p n) E s

/-- `E° = ∑_{j ∈ supp E} E_j p^{⟨j⟩ mod n₀} Y^{⌊⟨j⟩/n₀⌋}`. -/
theorem collected_eq_sum (hn₀ : 0 < n₀) (E : CyclicPoly n) :
    collected n₀ R p E = ∑ j ∈ supp E,
      monomial ((j.val / n₀ : ℕ) : ZMod R) ((p : ℤ) ^ (j.val % n₀) * E.coeff j) := by
  conv_lhs => rw [eq_sum_monomial E]
  rw [collected_sum]
  exact Finset.sum_congr rfl fun j _ ↦ collected_monomial hn₀ j _

/-- `(x + n₀ y) mod n₀R = x + n₀ (y mod R)` for `x < n₀`. -/
theorem add_mul_mod_mul {x y : ℕ} (hx : x < n₀) (hR : 0 < R) :
    (x + n₀ * y) % (n₀ * R) = x + n₀ * (y % R) := by
  have hy := Nat.mod_add_div y R
  have h1 : x + n₀ * y = (x + n₀ * (y % R)) + n₀ * R * (y / R) := by
    calc x + n₀ * y = x + n₀ * (y % R + R * (y / R)) := by rw [hy]
      _ = (x + n₀ * (y % R)) + n₀ * R * (y / R) := by ring
  have h2 : x + n₀ * (y % R) < n₀ * R := by
    have := Nat.mod_lt y hR
    calc x + n₀ * (y % R) < n₀ + n₀ * (y % R) := by omega
      _ = n₀ * (y % R + 1) := by ring
      _ ≤ n₀ * R := Nat.mul_le_mul_left _ this
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

/-- `c X^j · c' X^{j'} = c c' X^{j + j'}`. -/
theorem monomial_mul_monomial {m : ℕ} (j j' : ZMod m) (c c' : ℤ) :
    monomial j c * monomial j' c' = monomial (j + j') (c * c') :=
  AddMonoidAlgebra.single_mul_single ..

/-- **Collected forms of products of monomials** without carry. -/
theorem collected_monomial_mul (hS : SubringSetup n n₀ R) (j j' : ZMod n) (c c' : ℤ)
    (h : j.val % n₀ + j'.val % n₀ < n₀) :
    collected n₀ R p (monomial j c * monomial j' c') =
      collected n₀ R p (monomial j c) * collected n₀ R p (monomial j' c') := by
  have := hS.neZero
  have hn₀ := hS.n₀_pos
  have hsum : (j + j').val =
      (j.val % n₀ + j'.val % n₀) + n₀ * ((j.val / n₀ + j'.val / n₀) % R) := by
    rw [ZMod.val_add, show (j.val + j'.val) % n = (j.val + j'.val) % (n₀ * R) from
      congrArg _ hS.n_eq, ← add_mul_mod_mul h hS.R_pos]
    congr 1
    have h1 := Nat.mod_add_div j.val n₀
    have h2 := Nat.mod_add_div j'.val n₀
    rw [mul_add]
    omega
  rw [monomial_mul_monomial, collected_monomial hn₀, collected_monomial hn₀,
    collected_monomial hn₀, monomial_mul_monomial, hsum, decomp_mod h, decomp_div h,
    ZMod.natCast_mod, Nat.cast_add, pow_add]
  congr 1
  ring

/-- **Collected forms of products without carry**: if the residues of the exponents of
`E` and `E'` add up to less than `n₀`, then `(EE')° = E° E'°`. -/
theorem collected_mul_of_forall (hS : SubringSetup n n₀ R) (E E' : CyclicPoly n)
    (h : ∀ j ∈ supp E, ∀ j' ∈ supp E', j.val % n₀ + j'.val % n₀ < n₀) :
    collected n₀ R p (E * E') = collected n₀ R p E * collected n₀ R p E' := by
  conv_lhs => rw [eq_sum_monomial E, eq_sum_monomial E', Finset.sum_mul_sum]
  conv_rhs => rw [eq_sum_monomial E, eq_sum_monomial E', collected_sum, collected_sum,
    Finset.sum_mul_sum]
  rw [collected_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [collected_sum]
  exact Finset.sum_congr rfl fun j' hj' ↦ collected_monomial_mul hS j j' _ _ (h j hj j' hj')

/-- The collected form of an element of `ℛ'` is the element itself. -/
theorem collected_incl (hS : SubringSetup n n₀ R) (G : CyclicPoly R) :
    collected n₀ R p (incl n n₀ G) = G := by
  have := hS.neZeroR
  rw [collected_eq_sum hS.n₀_pos, supp_incl hS,
    Finset.sum_image fun a _ b _ h ↦ incl_fun_injective hS h]
  conv_rhs => rw [eq_sum_monomial G]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hv := val_decomp hS hS.n₀_pos q
  rw [zero_add] at hv
  rw [coeff_incl hS, hv, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hS.n₀_pos,
    ZMod.natCast_zmod_val, pow_zero, one_mul]

/-- `E ↦ E°` is `ℛ'`-linear (write-up: `lem:collected`(a)). -/
theorem collected_incl_mul (hS : SubringSetup n n₀ R) (G : CyclicPoly R) (E : CyclicPoly n) :
    collected n₀ R p (incl n n₀ G * E) = G * collected n₀ R p E := by
  rw [collected_mul_of_forall hS _ _ fun j hj j' _ ↦ ?_, collected_incl hS]
  rw [supp_incl hS, Finset.mem_image] at hj
  obtain ⟨q, _, rfl⟩ := hj
  have := val_decomp hS hS.n₀_pos q
  rw [zero_add] at this
  rw [this, Nat.mul_mod_right, zero_add]
  exact Nat.mod_lt _ hS.n₀_pos

/-- **`E°(p) = E(p)`** (write-up: `lem:collected`(a)). -/
theorem evalAtP_incl_collected (hS : SubringSetup n n₀ R) (_hp : 2 ≤ p) (E : CyclicPoly n) :
    evalAtP p n (incl n n₀ (collected n₀ R p E)) = evalAtP p n E := by
  have := hS.neZeroR
  let ι : CyclicPoly R →+ CyclicPoly n :=
    { toFun := incl n n₀, map_zero' := incl_zero, map_add' := incl_add }
  rw [collected_eq_sum hS.n₀_pos, show incl n n₀ (∑ j ∈ supp E, monomial ((j.val / n₀ : ℕ) :
      ZMod R) ((p : ℤ) ^ (j.val % n₀) * E.coeff j)) = ∑ j ∈ supp E, incl n n₀ (monomial
      ((j.val / n₀ : ℕ) : ZMod R) ((p : ℤ) ^ (j.val % n₀) * E.coeff j)) from map_sum ι _ _,
    evalAtP_sum]
  conv_rhs => rw [eq_sum_monomial E, evalAtP_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold incl monomial
  rw [AddMonoidAlgebra.mapDomain_single, ← monomial, ← monomial, evalAtP_monomial,
    evalAtP_monomial, ZMod.val_cast_of_lt (val_div_lt hS j)]
  have hlt : n₀ * (j.val / n₀) < n := by
    have := lt_of_decomp hS hS.n₀_pos (val_div_lt hS j)
    omega
  rw [ZMod.val_cast_of_lt hlt]
  push_cast
  conv_rhs => rw [← Nat.mod_add_div j.val n₀, pow_add]
  ring

/-- **Norm of a collected form** (write-up: `lem:collected`(b)): if `E` has width at most
`k`, then `‖E°‖₁ ≤ p^k ‖E‖₁`. -/
theorem l1Norm_collected_le (hS : SubringSetup n n₀ R) (hp : 0 < p) {k : ℕ}
    {E : CyclicPoly n} (hE : HasWidthLE n₀ k E) :
    l1Norm (collected n₀ R p E) ≤ p ^ k * l1Norm E := by
  rw [collected_eq_sum hS.n₀_pos]
  refine (l1Norm_sum_le _ _).trans ?_
  rw [l1Norm, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [l1Norm_monomial, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hk : j.val % n₀ ≤ k := by
    have := hE j hj
    rwa [residue, ZMod.val_natCast] at this
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hk)

/-- **Width of a product** (write-up: `lem:collected`(c), first part). -/
theorem hasWidthLE_mul (hS : SubringSetup n n₀ R) {k k' : ℕ} {E E' : CyclicPoly n}
    (hE : HasWidthLE n₀ k E) (hE' : HasWidthLE n₀ k' E') (hkk : k + k' < n₀) :
    HasWidthLE n₀ (k + k') (E * E') := by
  have := hS.neZero
  have := neZero_of_dvd hS.dvd
  intro j hj
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_supp_mul hj
  have h1 := hE b hb
  have h2 := hE' c hc
  rw [residue_add hS.dvd, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Collected form of a product** (write-up: `lem:collected`(c), second part):
`(EE')° = E° E'°` if `E`, `E'` have widths at most `k`, `k'` with `k + k' < n₀`. -/
theorem collected_mul (hS : SubringSetup n n₀ R) {k k' : ℕ} {E E' : CyclicPoly n}
    (hE : HasWidthLE n₀ k E) (hE' : HasWidthLE n₀ k' E') (hkk : k + k' < n₀) :
    collected n₀ R p (E * E') = collected n₀ R p E * collected n₀ R p E' := by
  refine collected_mul_of_forall hS E E' fun j hj j' hj' ↦ ?_
  have h1 := hE j hj
  have h2 := hE' j' hj'
  rw [residue, ZMod.val_natCast] at h1 h2
  omega

end DembowskiOstrom.Localization
