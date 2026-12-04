module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.LinearCombination
public import DembowskiOstrom.Basic.Arith

@[expose] public section

/-!
# The strip

Write-up: `strip.tex`, Section "The strip" (`sec:strip`): `def:stripdatum`, `lem:rho`,
`def:chart`, `lem:chart`.

Formalisation notes.

* A strip datum `(h, m, e, α, γ)` for `n` is a structure `StripDatum n` bundling the five
  integers and the conditions `h, m, e > 0`, `n = h m`, `e α + h γ = 1`.  The strip of the
  datum is `Strip S.m = ℤ × ZMod S.m`.  Constructions that need `S.m` to be a *given*
  number `m` should build the structure explicitly (`{ h := …, m := m, … }`), so that
  `S.m` is definitionally `m`.
* `ρ(u, v) = α u + h v` is an additive homomorphism `S.ρ : Strip S.m →+ ZMod n`.
* For `a ∈ ℤ/nℤ` the write-up's `[e a]_h` is `centredResidue S.h (S.e * a.val)`.
* `S.liftAt a u` is the point `(u, (⟨a⟩ - α u)/h mod m)`; it lies in `ρ⁻¹(a)` when
  `u ≡ e a (mod h)` (`lem:rho`(b)).  The chart `κ(a)` and the centred lift `a*`
  (`def:chart`) are `S.liftAt a (S.r a)` and `S.liftAt a [e a]_h`.  Their defining
  properties are the lemmas `rho_chart`, `chart_fst`, `eq_chart_of_rho_eq`,
  `rho_centredLift`, `centredLift_fst`, `eq_centredLift_of_rho_eq`.
* The set `R = {0, …, e-1} × ℤ/mℤ` of `lem:rho`(c) is the type `S.Rep = Fin S.e × ZMod S.m`,
  embedded into the strip by `S.repEmb`; the decomposition `g = ϱ + q σ` is
  `g = S.repEmb (S.rep g) + S.quot g • S.σ` with `S.quot g = ⌊g.1 / e⌋`.
-/

namespace DembowskiOstrom

/-- The strip `Σ = ℤ × ℤ/mℤ` (write-up: `def:stripdatum`, strip.tex). -/
abbrev Strip (m : ℕ) : Type := ℤ × ZMod m

/-- **Strip datum** (write-up: `def:stripdatum`, strip.tex).  A strip datum for `n` is a
quintuple `(h, m, e, α, γ)` of integers with `h, m, e > 0`, `n = h m` and
`e α + h γ = 1`.  (The factors `h` and `m` need not be coprime.) -/
structure StripDatum (n : ℕ) where
  /-- The first factor `h` of `n = h m`. -/
  h : ℕ
  /-- The second factor `m` of `n = h m`; the strip is `ℤ × ℤ/mℤ`. -/
  m : ℕ
  /-- The multiplier `e`. -/
  e : ℕ
  /-- The Bézout coefficient `α` (with `e α + h γ = 1`). -/
  α : ℤ
  /-- The Bézout coefficient `γ` (with `e α + h γ = 1`). -/
  γ : ℤ
  h_pos : 0 < h
  m_pos : 0 < m
  e_pos : 0 < e
  n_eq : n = h * m
  bezout : (e : ℤ) * α + (h : ℤ) * γ = 1

namespace StripDatum

variable {n : ℕ} (S : StripDatum n)

instance neZero_m : NeZero S.m := ⟨S.m_pos.ne'⟩

include S in
/-- `n ≥ 1` for a strip datum for `n`. -/
theorem n_pos : 0 < n := by
  rw [S.n_eq]; exact Nat.mul_pos S.h_pos S.m_pos

/-- `gcd(e, h) = 1` (write-up: consequence of `e α + h γ = 1`, after `def:stripdatum`). -/
theorem isCoprime_e_h : IsCoprime (S.e : ℤ) (S.h : ℤ) :=
  ⟨S.α, S.γ, by rw [mul_comm S.α, mul_comm S.γ]; exact S.bezout⟩

/-- `gcd(α, h) = 1` (write-up: consequence of `e α + h γ = 1`, after `def:stripdatum`). -/
theorem isCoprime_alpha_h : IsCoprime S.α (S.h : ℤ) :=
  ⟨S.e, S.γ, by rw [mul_comm S.γ]; exact S.bezout⟩

/-- The element `σ = (e, γ)` of the strip (write-up: `def:stripdatum`). -/
def σ : Strip S.m := ((S.e : ℤ), (S.γ : ZMod S.m))

/-- The homomorphism `ρ : Σ → ℤ/nℤ`, `ρ(u, v) = α u + h v` (write-up: `def:stripdatum`).
The term `h v` is the class of `h ṽ` modulo `n` for any integer `ṽ` in the class `v`; it is
well defined because `n = h m`. -/
def ρ : Strip S.m →+ ZMod n :=
  (AddMonoidHom.mulLeft (S.α : ZMod n)).comp
      ((Int.castAddHom (ZMod n)).comp (AddMonoidHom.fst ℤ (ZMod S.m))) +
    (ZMod.lift S.m ⟨(AddMonoidHom.mulLeft (S.h : ZMod n)).comp (Int.castAddHom (ZMod n)),
      by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
          Int.cast_natCast, AddMonoidHom.coe_mulLeft]
        rw [← Nat.cast_mul, ← S.n_eq, ZMod.natCast_self]⟩).comp
      (AddMonoidHom.snd ℤ (ZMod S.m))

/-- The formula `ρ(u, v) = α u + h ⟨v⟩` (write-up: `def:stripdatum`). -/
theorem rho_apply (u : ℤ) (v : ZMod S.m) :
    S.ρ (u, v) = (S.α : ZMod n) * (u : ZMod n) + (S.h : ZMod n) * (v.val : ZMod n) := by
  have hv : v = ((v.val : ℤ) : ZMod S.m) := by simp
  simp only [ρ, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
  conv_lhs => rw [hv]
  rw [ZMod.lift_coe]
  simp

/-- `h ⟨x mod m⟩ = h x` in `ℤ/nℤ` (well-definedness of `h v`, write-up: after
`def:stripdatum`). -/
theorem h_mul_val_intCast (x : ℤ) :
    (S.h : ZMod n) * (((x : ZMod S.m).val : ℕ) : ZMod n) = (S.h : ZMod n) * (x : ZMod n) := by
  have h1 : (((x : ZMod S.m).val : ℕ) : ℤ) = x % S.m := ZMod.val_intCast x
  have h2 : (((x : ZMod S.m).val : ℕ) : ZMod n) = ((x % S.m : ℤ) : ZMod n) := by
    rw [← h1]; simp
  have h3 : (S.h : ZMod n) * (S.m : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ← S.n_eq, ZMod.natCast_self]
  rw [h2, Int.emod_def]
  push_cast
  rw [mul_sub, ← mul_assoc, h3, zero_mul, sub_zero]

/-- The point `(u, (⟨a⟩ - α u)/h mod m)` of the strip.  If `u ≡ e a (mod h)` it is the unique
point of `ρ⁻¹(a)` with first coordinate `u` (write-up: `lem:rho`(b)). -/
def liftAt (a : ZMod n) (u : ℤ) : Strip S.m :=
  (u, (((((a.val : ℤ) - S.α * u) / (S.h : ℤ)) : ℤ) : ZMod S.m))

/-- `r(a) ∈ {0, …, h-1}`: the first coordinate of the chart `κ(a)`; it is the residue of
`e a` modulo `h` (write-up: `def:chart`). -/
def r (a : ZMod n) : ℤ := ((S.e : ℤ) * (a.val : ℤ)) % (S.h : ℤ)

/-- **The chart** `κ(a)` (write-up: `def:chart`): the element of `ρ⁻¹(a)` whose first
coordinate lies in `{0, …, h-1}`. -/
def chart (a : ZMod n) : Strip S.m := S.liftAt a (S.r a)

/-- **The centred lift** `a*` (write-up: `def:chart`): the element of `ρ⁻¹(a)` whose first
coordinate is `[e a]_h`. -/
def centredLift (a : ZMod n) : Strip S.m :=
  S.liftAt a (centredResidue S.h ((S.e : ℤ) * (a.val : ℤ)))

/-- The set `R = {0, …, e-1} × ℤ/mℤ` of `lem:rho`(c), as a type. -/
abbrev Rep : Type := Fin S.e × ZMod S.m

/-- The embedding of `R` into the strip (write-up: `lem:rho`(c)). -/
def repEmb (ϱ : S.Rep) : Strip S.m := (((ϱ.1 : ℕ) : ℤ), ϱ.2)

/-- The integer `q = ⌊u / e⌋` in the decomposition `g = ϱ + q σ` of `g = (u, v)`
(write-up: `lem:rho`(c)). -/
def quot (g : Strip S.m) : ℤ := g.1 / (S.e : ℤ)

/-- The element `ϱ = g - q σ ∈ R` in the decomposition `g = ϱ + q σ`
(write-up: `lem:rho`(c)). -/
def rep (g : Strip S.m) : S.Rep :=
  (⟨(g.1 % (S.e : ℤ)).toNat, by
      have he : (0 : ℤ) < (S.e : ℤ) := by exact_mod_cast S.e_pos
      have h1 := Int.emod_lt_of_pos g.1 he
      have h2 := Int.emod_nonneg g.1 he.ne'
      omega⟩,
    g.2 - (S.quot g : ZMod S.m) * (S.γ : ZMod S.m))

/-! ### `lem:rho` -/

/-- **`ρ(σ) = 1`** (write-up: `lem:rho`(a)). -/
theorem rho_sigma : S.ρ S.σ = 1 := by
  have hb := congrArg (fun z : ℤ => (z : ZMod n)) S.bezout
  push_cast at hb
  rw [σ, rho_apply, h_mul_val_intCast]
  push_cast
  rw [mul_comm (S.α : ZMod n)]
  exact hb

/-- **`ρ` is surjective** (write-up: `lem:rho`(a)). -/
theorem rho_surjective : Function.Surjective S.ρ := by
  intro a
  have : NeZero n := ⟨S.n_pos.ne'⟩
  refine ⟨a.val • S.σ, ?_⟩
  rw [map_nsmul, rho_sigma, nsmul_one, ZMod.natCast_zmod_val]

/-- **Uniqueness in a fibre of `ρ`** (write-up: `lem:rho`(b)): a point of `ρ⁻¹(a)` is
determined by its first coordinate. -/
theorem rho_fiber_unique {u : ℤ} {v v' : ZMod S.m} (hv : S.ρ (u, v) = S.ρ (u, v')) :
    v = v' := by
  rw [rho_apply, rho_apply, add_right_inj] at hv
  have hv' : (((S.h : ℤ) * (v.val : ℤ) : ℤ) : ZMod n) = (((S.h : ℤ) * (v'.val : ℤ) : ℤ) : ZMod n) := by
    push_cast
    exact hv
  have hn : ((n : ℕ) : ℤ) = (S.h : ℤ) * (S.m : ℤ) := by exact_mod_cast S.n_eq
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hn] at hv'
  have hh : (S.h : ℤ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have hm : (S.m : ℤ) ∣ (v'.val : ℤ) - (v.val : ℤ) := by
    refine Int.dvd_of_mul_dvd_mul_left hh ?_
    rw [mul_sub]
    exact hv'
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (v.val : ℤ) (v'.val : ℤ) S.m).2 hm
  simpa using this

/-- `S.liftAt a u ∈ ρ⁻¹(a)` when `u ≡ e a (mod h)` (write-up: `lem:rho`(b)). -/
theorem rho_liftAt (a : ZMod n) {u : ℤ} (hu : (S.h : ℤ) ∣ u - (S.e : ℤ) * (a.val : ℤ)) :
    S.ρ (S.liftAt a u) = a := by
  obtain ⟨t, ht⟩ := hu
  have hdiv : (a.val : ℤ) - S.α * u = S.h * ((a.val : ℤ) * S.γ - S.α * t) := by
    have hu' : u = S.h * t + S.e * a.val := eq_add_of_sub_eq ht
    rw [hu']
    linear_combination (-(a.val : ℤ)) * S.bezout
  have hh : (S.h : ℤ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  rw [liftAt, rho_apply, h_mul_val_intCast, hdiv, Int.mul_ediv_cancel_left _ hh]
  have hc := congrArg (fun z : ℤ => (z : ZMod n)) hdiv
  push_cast at hc ⊢
  rw [← hc]
  have : NeZero n := ⟨S.n_pos.ne'⟩
  simp

/-- **First coordinates of a fibre of `ρ`** (write-up: `lem:rho`(b)).  An integer `u` is the
first coordinate of a point of `ρ⁻¹(a)` iff `u ≡ e a (mod h)`. -/
theorem exists_rho_eq_iff (a : ZMod n) (u : ℤ) :
    (∃ v : ZMod S.m, S.ρ (u, v) = a) ↔ (S.h : ℤ) ∣ u - (S.e : ℤ) * (a.val : ℤ) := by
  constructor
  · rintro ⟨v, hv⟩
    have : NeZero n := ⟨S.n_pos.ne'⟩
    rw [rho_apply] at hv
    have hv' : (((S.α * u + (S.h : ℤ) * (v.val : ℤ) : ℤ)) : ZMod n) = ((a.val : ℤ) : ZMod n) := by
      push_cast
      rw [hv, ZMod.natCast_zmod_val]
    have hn : ((n : ℕ) : ℤ) = (S.h : ℤ) * (S.m : ℤ) := by exact_mod_cast S.n_eq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hn] at hv'
    have hh : (S.h : ℤ) ∣ (a.val : ℤ) - (S.α * u + (S.h : ℤ) * (v.val : ℤ)) :=
      Dvd.dvd.trans ⟨(S.m : ℤ), rfl⟩ hv'
    have : u - (S.e : ℤ) * (a.val : ℤ) =
        (S.e : ℤ) * ((a.val : ℤ) - (S.α * u + (S.h : ℤ) * (v.val : ℤ))) * (-1) +
          (S.h : ℤ) * (S.γ * u - S.e * v.val) := by
      linear_combination (-u) * S.bezout
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left hh _) _) (Dvd.intro _ rfl)
  · intro hu
    exact ⟨(S.liftAt a u).2, S.rho_liftAt a hu⟩

/-- **The kernel of `ρ`** is the infinite cyclic group generated by `(h, -α)`
(write-up: `lem:rho`(a)). -/
theorem rho_eq_zero_iff (g : Strip S.m) :
    S.ρ g = 0 ↔ ∃ k : ℤ, g = k • ((S.h : ℤ), (-(S.α : ZMod S.m))) := by
  have hker : S.ρ ((S.h : ℤ), (-(S.α : ZMod S.m))) = 0 := by
    have : (-(S.α : ZMod S.m)) = ((-S.α : ℤ) : ZMod S.m) := by push_cast; rfl
    rw [rho_apply, this, h_mul_val_intCast]
    push_cast
    ring
  constructor
  · intro hg
    obtain ⟨u, v⟩ := g
    have hu : (S.h : ℤ) ∣ u := by
      have := (S.exists_rho_eq_iff 0 u).1 ⟨v, hg⟩
      simpa using this
    obtain ⟨k, rfl⟩ := hu
    refine ⟨k, ?_⟩
    have h1 : S.ρ ((S.h : ℤ) * k, v) = S.ρ (k • ((S.h : ℤ), (-(S.α : ZMod S.m)))) := by
      rw [map_zsmul, hker, smul_zero, hg]
    have h2 : k • ((S.h : ℤ), (-(S.α : ZMod S.m))) =
        ((S.h : ℤ) * k, (k • ((S.h : ℤ), (-(S.α : ZMod S.m)))).2) := by
      ext
      · simp [mul_comm]
      · rfl
    rw [h2] at h1 ⊢
    rw [S.rho_fiber_unique h1]
  · rintro ⟨k, rfl⟩
    rw [map_zsmul, hker, smul_zero]

/-- Every point of `ρ⁻¹(a)` is `S.liftAt a u` for its first coordinate `u`
(write-up: `lem:rho`(b)). -/
theorem eq_liftAt_of_rho_eq {a : ZMod n} {g : Strip S.m} (hg : S.ρ g = a) :
    g = S.liftAt a g.1 := by
  obtain ⟨u, v⟩ := g
  have hu := (S.exists_rho_eq_iff a u).1 ⟨v, hg⟩
  have h1 := S.rho_liftAt a hu
  refine Prod.ext rfl (S.rho_fiber_unique (u := u) ?_)
  rw [hg]
  exact h1.symm

/-- **Decomposition `g = ϱ + q σ`**, existence (write-up: `lem:rho`(c)). -/
theorem repEmb_rep_add_quot_smul (g : Strip S.m) :
    S.repEmb (S.rep g) + S.quot g • S.σ = g := by
  have he : (0 : ℤ) < (S.e : ℤ) := by exact_mod_cast S.e_pos
  have h2 := Int.emod_nonneg g.1 he.ne'
  ext
  · simp only [repEmb, rep, quot, σ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [Int.toNat_of_nonneg h2]
    exact Int.emod_add_ediv_mul g.1 S.e
  · simp only [repEmb, rep, quot, σ, Prod.snd_add, Prod.smul_mk, zsmul_eq_mul]
    ring

/-- **Decomposition `g = ϱ + q σ`**, uniqueness (write-up: `lem:rho`(c)). -/
theorem rep_eq_and_quot_eq {g : Strip S.m} {ϱ : S.Rep} {q : ℤ}
    (hg : S.repEmb ϱ + q • S.σ = g) : S.rep g = ϱ ∧ S.quot g = q := by
  subst hg
  have he : (0 : ℤ) < (S.e : ℤ) := by exact_mod_cast S.e_pos
  have hlt : ((ϱ.1 : ℕ) : ℤ) < S.e := by exact_mod_cast ϱ.1.isLt
  have h0 : (0 : ℤ) ≤ ((ϱ.1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hfst : (S.repEmb ϱ + q • S.σ).1 = ((ϱ.1 : ℕ) : ℤ) + q * S.e := by
    simp [repEmb, σ]
  have hq : S.quot (S.repEmb ϱ + q • S.σ) = q := by
    rw [quot, hfst, Int.add_mul_ediv_right _ _ he.ne', Int.ediv_eq_zero_of_lt h0 hlt, zero_add]
  refine ⟨?_, hq⟩
  have hr : ((S.repEmb ϱ + q • S.σ).1 % (S.e : ℤ)).toNat = (ϱ.1 : ℕ) := by
    rw [hfst, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 hlt]
    simp
  ext
  · simp only [rep]
    exact hr
  · simp only [rep]
    rw [hq]
    simp only [repEmb, σ, Prod.snd_add, Prod.smul_mk, zsmul_eq_mul]
    ring

/-- **`q ≥ 0` iff the first coordinate is nonnegative** (write-up: `lem:rho`(c)). -/
theorem quot_nonneg_iff (g : Strip S.m) : 0 ≤ S.quot g ↔ 0 ≤ g.1 :=
  Int.ediv_nonneg_iff_of_pos (by exact_mod_cast S.e_pos)

/-! ### Properties of the chart and the centred lift (`def:chart`) -/

/-- `r(a) ≡ e a (mod h)` (write-up: after `def:chart`). -/
theorem h_dvd_r_sub (a : ZMod n) : (S.h : ℤ) ∣ S.r a - (S.e : ℤ) * (a.val : ℤ) := by
  rw [r, Int.emod_def]
  exact ⟨-((S.e : ℤ) * (a.val : ℤ) / S.h), by ring⟩

/-- `[x]_h ≡ x (mod h)`. -/
theorem dvd_centredResidue_sub (h : ℕ) (x : ℤ) : (h : ℤ) ∣ centredResidue h x - x := by
  unfold centredResidue
  split_ifs
  · exact ⟨-(x / h) - 1, by rw [Int.emod_def]; ring⟩
  · exact ⟨-(x / h), by rw [Int.emod_def]; ring⟩

/-- `ρ(κ(a)) = a` (write-up: `def:chart`, via `lem:rho`(b)). -/
theorem rho_chart (a : ZMod n) : S.ρ (S.chart a) = a :=
  S.rho_liftAt a (S.h_dvd_r_sub a)

/-- The first coordinate of `κ(a)` is `r(a)` (write-up: `def:chart`). -/
theorem chart_fst (a : ZMod n) : (S.chart a).1 = S.r a := rfl

/-- `0 ≤ r(a)` (write-up: `def:chart`). -/
theorem r_nonneg (a : ZMod n) : 0 ≤ S.r a :=
  Int.emod_nonneg _ (by exact_mod_cast S.h_pos.ne')

/-- `r(a) < h` (write-up: `def:chart`). -/
theorem r_lt (a : ZMod n) : S.r a < S.h :=
  Int.emod_lt_of_pos _ (by exact_mod_cast S.h_pos)

/-- **Uniqueness of the chart** (write-up: `def:chart`, via `lem:rho`(b)): a point of
`ρ⁻¹(a)` with first coordinate in `{0, …, h-1}` is `κ(a)`. -/
theorem eq_chart_of_rho_eq {a : ZMod n} {g : Strip S.m} (hg : S.ρ g = a) (h0 : 0 ≤ g.1)
    (h1 : g.1 < S.h) : g = S.chart a := by
  rw [S.eq_liftAt_of_rho_eq hg, chart]
  congr 1
  obtain ⟨v, hv⟩ : ∃ v, S.ρ (g.1, v) = a := ⟨g.2, hg⟩
  have hu := (S.exists_rho_eq_iff a g.1).1 ⟨v, hv⟩
  have hmod : Int.ModEq S.h ((S.e : ℤ) * (a.val : ℤ)) g.1 := Int.modEq_iff_dvd.2 hu
  rw [r, hmod, Int.emod_eq_of_lt h0 h1]

/-- `ρ(a*) = a` (write-up: `def:chart`, via `lem:rho`(b)). -/
theorem rho_centredLift (a : ZMod n) : S.ρ (S.centredLift a) = a :=
  S.rho_liftAt a (dvd_centredResidue_sub S.h _)

/-- The first coordinate of `a*` is `[e a]_h` (write-up: `def:chart`). -/
theorem centredLift_fst (a : ZMod n) :
    (S.centredLift a).1 = centredResidue S.h ((S.e : ℤ) * (a.val : ℤ)) := rfl

/-- **Uniqueness of the centred lift** (write-up: `def:chart`, via
`lem:rho`(b)): a point of `ρ⁻¹(a)` with first coordinate `[e a]_h` is `a*`.  (Used in
smallradical.tex, `lem:liftproduct` and `lem:liftF`.) -/
theorem eq_centredLift_of_rho_eq {a : ZMod n} {g : Strip S.m} (hg : S.ρ g = a)
    (h1 : g.1 = centredResidue S.h ((S.e : ℤ) * (a.val : ℤ))) : g = S.centredLift a := by
  rw [S.eq_liftAt_of_rho_eq hg, centredLift, h1]

/-- The centred lift of `0` is `0` (write-up: after `def:chart`). -/
theorem centredLift_zero : S.centredLift 0 = 0 :=
  (S.eq_centredLift_of_rho_eq (g := 0) (map_zero _) (by simp [centredResidue])).symm

/-! ### `lem:chart` -/

/-- **Chart and translation** (write-up: `lem:chart`(a)).  If `k ≥ 0` and
`0 ≤ r(a) + [e b]_h + e k ≤ h - 1`, then `κ(a + b + k) = κ(a) + b* + k σ`. -/
theorem chart_add_add (a b : ZMod n) (k : ℕ)
    (h0 : 0 ≤ S.r a + centredResidue S.h ((S.e : ℤ) * (b.val : ℤ)) + (S.e : ℤ) * k)
    (h1 : S.r a + centredResidue S.h ((S.e : ℤ) * (b.val : ℤ)) + (S.e : ℤ) * k ≤ S.h - 1) :
    S.chart (a + b + (k : ZMod n)) = S.chart a + S.centredLift b + (k : ℤ) • S.σ := by
  symm
  refine S.eq_chart_of_rho_eq ?_ ?_ ?_
  · rw [map_add, map_add, map_zsmul, rho_chart, rho_centredLift, rho_sigma]
    simp
  · simpa [chart_fst, centredLift_fst, σ, mul_comm] using h0
  · have : S.r a + centredResidue S.h ((S.e : ℤ) * (b.val : ℤ)) + (S.e : ℤ) * k < S.h := by
      omega
    simpa [chart_fst, centredLift_fst, σ, mul_comm] using this

/-- **Fibres of `r`** (write-up: `lem:chart`(b)).  For `0 ≤ r ≤ h - 1` there are exactly `m`
elements `a ∈ ℤ/nℤ` with `r(a) = r`. -/
theorem card_r_eq (r : ℤ) (h0 : 0 ≤ r) (h1 : r < S.h) :
    Nat.card {a : ZMod n // S.r a = r} = S.m := by
  have hchart : ∀ v : ZMod S.m, S.chart (S.ρ (r, v)) = (r, v) := fun v =>
    (S.eq_chart_of_rho_eq rfl h0 h1).symm
  let f : {a : ZMod n // S.r a = r} ≃ ZMod S.m :=
    { toFun := fun a => (S.chart a.1).2
      invFun := fun v => ⟨S.ρ (r, v), by rw [← chart_fst, hchart]⟩
      left_inv := fun a => by
        apply Subtype.ext
        have : ((r, (S.chart a.1).2) : Strip S.m) = S.chart a.1 := by
          ext
          · rw [chart_fst, a.2]
          · rfl
        simp only
        rw [this, rho_chart]
      right_inv := fun v => by simp only; rw [hchart] }
  rw [Nat.card_congr f, Nat.card_zmod]

/-- **The case `α ≡ 0 (mod m)`**, first part (write-up: `lem:chart`(c)):
`h γ ≡ 1 (mod m)`. -/
theorem h_mul_gamma_eq_one_of_dvd_alpha (hα : (S.m : ℤ) ∣ S.α) :
    (S.h : ZMod S.m) * (S.γ : ZMod S.m) = 1 := by
  have hb := congrArg (fun z : ℤ => (z : ZMod S.m)) S.bezout
  have hα0 : (S.α : ZMod S.m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hα
  push_cast at hb
  rw [hα0, mul_zero, zero_add] at hb
  exact hb

/-- **The case `α ≡ 0 (mod m)`**, second part (write-up: `lem:chart`(c)):
`κ(a) = (r(a), γ a)`. -/
theorem chart_eq_of_dvd_alpha (hα : (S.m : ℤ) ∣ S.α) (a : ZMod n) :
    S.chart a = (S.r a, ((S.γ * (a.val : ℤ) : ℤ) : ZMod S.m)) := by
  have hdiv : (S.h : ℤ) ∣ (a.val : ℤ) - S.α * S.r a := by
    obtain ⟨t, ht⟩ := S.h_dvd_r_sub a
    exact ⟨(a.val : ℤ) * S.γ - S.α * t, by linear_combination (-(a.val : ℤ)) * S.bezout - S.α * ht⟩
  have hα0 : (S.α : ZMod S.m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hα
  have hw := Int.ediv_mul_cancel hdiv
  have hw' := congrArg (fun z : ℤ => (z : ZMod S.m)) hw
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, hα0, zero_mul, sub_zero] at hw'
  rw [chart, liftAt]
  congr 1
  calc (((((a.val : ℤ) - S.α * S.r a) / (S.h : ℤ)) : ℤ) : ZMod S.m)
      = ((((a.val : ℤ) - S.α * S.r a) / (S.h : ℤ) : ℤ) : ZMod S.m) *
          ((S.h : ZMod S.m) * (S.γ : ZMod S.m)) := by
        rw [S.h_mul_gamma_eq_one_of_dvd_alpha hα, mul_one]
    _ = ((S.γ * (a.val : ℤ) : ℤ) : ZMod S.m) := by
        push_cast
        rw [← mul_assoc, hw']
        ring

end StripDatum

end DembowskiOstrom
