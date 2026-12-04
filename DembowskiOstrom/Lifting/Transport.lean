module

public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Configurations.Smoothed
public import DembowskiOstrom.Circulants.CirculantTheorem

@[expose] public section

/-!
# Circulants on finite cyclic groups

Write-up: `lifting.tex`, Section "The general form of the lifting theorem", the paragraph
before `def:datum`: an isomorphism `φ : ℤ/tℤ → G` transports circulants, generic vectors,
heights, configurations and the height inequality, and `thm:circulant` holds for
circulants on any finite cyclic group `G`.

Here `φ : G' ≃+ G` and `x ↦ x ∘ φ` is `φ^*`; the circulant with coefficients `c` on `G`
becomes the one with coefficients `c ∘ φ` on `G'`.  (Configurations: `lem:pullback`(a),
digits chapter, applied to `φ` and `φ⁻¹`.)
-/

namespace DembowskiOstrom

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']

/-- `φ^* (Γ x) = Γ' (φ^* x)` for `Γ = ∑ c_a S^a` and `Γ' = ∑ c_{φ(a)} S^a`. -/
theorem circulant_comp_addEquiv (φ : G' ≃+ G) (c : G → ℤ) {M : Type*} [AddCommGroup M]
    (x : G → M) : circulant (c ∘ φ) (x ∘ φ) = circulant c x ∘ φ := by
  funext g
  simp only [circulant, Function.comp_apply, map_add]
  exact φ.toEquiv.sum_comp (fun b => c b • x (φ g + b))

/-- `φ^*` preserves heights of real vectors. -/
theorem realHeight_comp_addEquiv (φ : G' ≃+ G) (x : G → ℝ) :
    realHeight (x ∘ φ) = realHeight x := by
  unfold realHeight
  rw [Fintype.card_congr φ.toEquiv]
  congr 1
  exact φ.toEquiv.sum_comp (fun g => Int.fract (x g))

/-- `φ^*` preserves genericity. -/
theorem isGeneric_comp_addEquiv_iff (φ : G' ≃+ G) (c : G → ℤ) (x : G → ℝ) :
    IsGeneric (c ∘ φ) (x ∘ φ) ↔ IsGeneric c x := by
  unfold IsGeneric
  rw [circulant_comp_addEquiv φ c x]
  constructor
  · intro h g
    obtain ⟨g', rfl⟩ := φ.surjective g
    exact h g'
  · intro h g'
    exact h (φ g')

omit [Fintype G] [Fintype G'] in
/-- Composition with an additive equivalence `φ : G' ≃+ G` is injective on families. -/
theorem comp_addEquiv_injective {α : Type*} (φ : G' ≃+ G) :
    Function.Injective (fun x : G → α => x ∘ φ) :=
  φ.surjective.injective_comp_right

/-- `φ^*` preserves invertibility of circulants on `ℝ^G`. -/
theorem injective_circulant_comp_addEquiv_iff (φ : G' ≃+ G) (c : G → ℤ) :
    Function.Injective (circulant (c ∘ φ) : (G' → ℝ) → (G' → ℝ)) ↔
      Function.Injective (circulant c : (G → ℝ) → (G → ℝ)) := by
  constructor
  · intro h x x' hxx'
    apply comp_addEquiv_injective φ
    apply h
    simp only [circulant_comp_addEquiv, hxx']
  · intro h y y' hyy'
    have hy : y = (y ∘ φ.symm) ∘ φ := by funext g; simp
    have hy' : y' = (y' ∘ φ.symm) ∘ φ := by funext g; simp
    rw [hy, hy'] at hyy' ⊢
    rw [circulant_comp_addEquiv, circulant_comp_addEquiv] at hyy'
    rw [h (comp_addEquiv_injective φ hyy')]

/-- `φ^*` transports the height inequality for the graph of a circulant: if
`{(x, Γ x) : x ∈ H_{G,σ}}` satisfies it with defect `ε`, so does
`{(x', Γ' x') : x' ∈ H_{G',φ⁻¹(σ)}}` (write-up: proof of `thm:general`, application of
`prop:transfer`; heights, lower and upper heights are preserved because `φ^*` only renames
coordinates). -/
theorem heightIneqWithDefect_circulantGraph_comp_addEquiv (φ : G' ≃+ G) {p : ℕ} {σ : G}
    {c : G → ℤ} {ε : ℝ} (h : HeightIneqWithDefect ε (circulantGraph p σ c)) :
    HeightIneqWithDefect ε (circulantGraph p (φ.symm σ) (c ∘ φ)) := by
  rintro x' y' ⟨hx', hy'⟩ δ hδ hδ'
  simp only at hx' hy'
  subst hy'
  set x : G → UnitAddCircle := x' ∘ φ.symm with hxdef
  have hxx' : x' = x ∘ φ := by funext g; simp [hxdef]
  have hx : x ∈ configurations p σ :=
    pullback_mem_configurations (π := (φ.symm : G ≃+ G').toAddMonoidHom) hx'
  have key := h x (circulant c x) ⟨hx, rfl⟩ δ hδ hδ'
  rw [hxx', circulant_comp_addEquiv]
  have h1 : heightLower δ (fun g => circulant c x (φ g)) = heightLower δ (circulant c x) :=
    heightLower_pullback (π := (φ : G' ≃+ G).toAddMonoidHom) φ.surjective δ (circulant c x)
  have h2 : heightUpper δ (fun g => x (φ g)) = heightUpper δ x :=
    heightUpper_pullback (π := (φ : G' ≃+ G).toAddMonoidHom) φ.surjective δ x
  change heightLower δ (fun g => circulant c x (φ g)) -
    heightUpper δ (fun g => x (φ g)) ≤ 1 / 2 + ε / δ
  rw [h1, h2]
  exact key

/-- `φ^*` transports the inequality `ht(x) + ht(-Γ x) ≥ 1/2` for generic vectors
(`eq:transfergoal` on `ℤ/tℤ` gives `eq:finalgoal` on `G`). -/
theorem circulant_ineq_of_comp_addEquiv (φ : G' ≃+ G) {c : G → ℤ}
    (h : ∀ x' : G' → ℝ, IsGeneric (c ∘ φ) x' →
      1 / 2 ≤ realHeight x' + realHeight (-(circulant (c ∘ φ) x'))) :
    ∀ x : G → ℝ, IsGeneric c x → 1 / 2 ≤ realHeight x + realHeight (-(circulant c x)) := by
  intro x hx
  have := h (x ∘ φ) ((isGeneric_comp_addEquiv_iff φ c x).2 hx)
  rw [circulant_comp_addEquiv, realHeight_comp_addEquiv] at this
  have e : -(circulant c x ∘ φ) = (-(circulant c x)) ∘ φ := rfl
  rwa [e, realHeight_comp_addEquiv] at this

/-- **Circulant theorem for circulants on a finite cyclic group** (write-up: paragraph
before `def:datum`, "this applies in particular … to `thm:circulant`").  Let `G` be finite
cyclic and `Γ = ∑ c_a S^a` an integral circulant on `G` with `∑ c_a = 2` and
`ht(x) + ht(-Γ x) ≥ 1/2` for every `Γ`-generic `x ∈ ℝ^G`.  If `|G|` is odd or `Γ` is
invertible, then `Γ = S^i + S^j` for some `i, j ∈ G`.  (From `circulant_theorem` via
`zmodAddCyclicAddEquiv`.) -/
theorem circulant_theorem_of_isAddCyclic (hG : IsAddCyclic G) (c : G → ℤ)
    (hsum : ∑ a, c a = 2)
    (hineq : ∀ x : G → ℝ, IsGeneric c x → 1 / 2 ≤ realHeight x + realHeight (-(circulant c x)))
    (hinv : Odd (Fintype.card G) ∨ Function.Injective (circulant c : (G → ℝ) → (G → ℝ))) :
    ∃ i j : G, ∀ x : G → ℝ, circulant c x = shift i x + shift j x := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  set φ : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv hG
  have hc : (c ∘ φ) ∘ φ.symm = c := by funext a; simp
  have hineq' : ∀ x' : ZMod (Nat.card G) → ℝ, IsGeneric (c ∘ φ) x' →
      1 / 2 ≤ realHeight x' + realHeight (-(circulant (c ∘ φ) x')) := by
    have := circulant_ineq_of_comp_addEquiv φ.symm (c := c ∘ φ) (by rwa [hc])
    exact this
  obtain ⟨a, b, hab⟩ := circulant_theorem (Nat.card G) (c ∘ φ)
    (by rw [← hsum]; exact φ.toEquiv.sum_comp c)
    (fun x' hx' => (half_le_realHeight_add_iff (c ∘ φ) x').1 (hineq' x' hx'))
    (by
      rcases hinv with hodd | hinj
      · left; rwa [Nat.card_eq_fintype_card]
      · right; exact (injective_circulant_comp_addEquiv_iff φ c).2 hinj)
  refine ⟨φ a, φ b, fun x => ?_⟩
  have := hab (x ∘ φ)
  rw [circulant_comp_addEquiv] at this
  funext g
  obtain ⟨g', rfl⟩ := φ.surjective g
  have := congrFun this g'
  simpa [shift, map_add] using this

/-- The coefficients of a circulant that equals `S^i + S^j` on `ℝ^G` are `δ_i + δ_j`. -/
theorem coeff_eq_of_circulant_eq_shift_add_shift [DecidableEq G] {c : G → ℤ} {i j : G}
    (h : ∀ x : G → ℝ, circulant c x = shift i x + shift j x) (a : G) :
    c a = (if a = i then 1 else 0) + (if a = j then 1 else 0) := by
  have := congrFun (h (Pi.single a (1 : ℝ))) 0
  simp only [circulant, shift, zero_add, Pi.add_apply] at this
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
    (by simp)] at this
  rw [Pi.single_eq_same, zsmul_eq_mul, mul_one, Pi.single_apply, Pi.single_apply] at this
  have e : ((c a : ℤ) : ℝ) = (((if a = i then 1 else 0) + (if a = j then 1 else 0) : ℤ) : ℝ) := by
    rw [this]
    push_cast
    simp only [eq_comm (a := i), eq_comm (a := j)]
  exact_mod_cast e

/-- A circulant with coefficients `δ_i + δ_j` is `S^i + S^j` on every `M^G`. -/
theorem circulant_shift_add_shift_coeff [DecidableEq G] {M : Type*} [AddCommGroup M] (i j : G)
    (x : G → M) :
    circulant (fun a => (if a = i then (1 : ℤ) else 0) + (if a = j then 1 else 0)) x =
      shift i x + shift j x := by
  funext g
  simp [circulant, shift, add_smul, Finset.sum_add_distrib, ite_smul]

/-- If `Γ = S^i + S^j` on `ℝ^G`, then the graph of `Γ` on `H_{G,σ}` is the graph of
`S^i + S^j` (the coefficients are `δ_i + δ_j`, so `Γ = S^i + S^j` also on `(ℝ/ℤ)^G`). -/
theorem circulantGraph_eq_twoShiftGraph_of_circulant_eq {p : ℕ} {σ : G} {c : G → ℤ}
    {i j : G} (h : ∀ x : G → ℝ, circulant c x = shift i x + shift j x) :
    circulantGraph p σ c = twoShiftGraph p σ i j := by
  classical
  have hc : c = fun a => (if a = i then (1 : ℤ) else 0) + (if a = j then 1 else 0) :=
    funext (coeff_eq_of_circulant_eq_shift_add_shift h)
  ext xy
  simp only [circulantGraph, twoShiftGraph, Set.mem_ofPred_eq, hc,
    circulant_shift_add_shift_coeff]

end DembowskiOstrom
