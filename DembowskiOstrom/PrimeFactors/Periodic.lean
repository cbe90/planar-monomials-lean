module

public import DembowskiOstrom.Basic.CyclicPolyAPI
public import DembowskiOstrom.Configurations.Cyclic
public import DembowskiOstrom.Configurations.DigitsCyclic
public import DembowskiOstrom.Configurations.Heights
public import DembowskiOstrom.Fourier.ThreeLemmas

@[expose] public section

/-!
# Elements with periodic digits

Write-up: `primefactors.tex`, Section "Proof of Proposition `prop:primefactors`"
(`sec:primefactorsproof`), `lem:periodic` and its proof, split into:

* sums over `ℤ/nℤ` of functions of the residue modulo `h` (each residue class has `q`
  elements), which gives `|𝒢_i| ≤ 2q`;
* `eq:mui`: `μ_i = μ(p^i) = ∑_{j̄ = i} p^j`, where `μ = inflate p n h`;
* the computation of `d z'` for `z' = Ξ'(p)`, `Ξ' = ∑_j t_{j̄} X^j`, and `eq:carryfree`;
* the digit sum of a carry-free sum `∑_j c_j p^j` (digits `c_j ≤ p - 1`, not all `p - 1`);
* `‖Ξ + Ξ'‖₁ = ‖Ξ‖₁ + q ∑_i t_i`;
* the lemma (inequality `eq:periodic`, doubled to stay in `ℕ`).

Modelling choices.

* `n = q h`, places `j ∈ ℤ/nℤ`, residues `j̄ = (j.val : ZMod h) ∈ ℤ/hℤ`.
* The DO representation `p^a + p^b` of the image of `d` in `ℤ/N_hℤ` is given by natural
  numbers `a, b` (representatives of the classes in `ℤ/hℤ`), as in `criterion`.
* `𝒢_i` is `periodicPlaces n h a b i`; `t_i` is `periodicIndicator p n h a b y i ∈ {0, 1}`;
  `Ξ'` is `periodicPoly n h t`.
-/

namespace DembowskiOstrom

open CyclicPoly

/-- `𝒢_i`: the places `j ∈ ℤ/nℤ` whose residue modulo `h` is `i + a` or `i + b`
(write-up: `lem:periodic`). -/
def periodicPlaces (n h : ℕ) [NeZero n] (a b : ℕ) (i : ZMod h) : Finset (ZMod n) :=
  Finset.univ.filter fun j : ZMod n => (j.val : ZMod h) = i + a ∨ (j.val : ZMod h) = i + b

/-- `t_i ∈ {0, 1}`: `1` if the digits `y_j` are at most `p - 4` for all `j ∈ 𝒢_i`, and `0`
otherwise (write-up: `lem:periodic`). -/
def periodicIndicator (p n h : ℕ) [NeZero n] (a b : ℕ) (y : ZMod (p ^ n - 1)) (i : ZMod h) :
    ℕ :=
  if ∀ j ∈ periodicPlaces n h a b i, residueDigit p n y j ≤ p - 4 then 1 else 0

/-- `Ξ' = ∑_{j ∈ ℤ/nℤ} t_{j̄} X^j ∈ ℛ_n^+`, the element with `h`-periodic coefficients
`t : ℤ/hℤ → ℕ` (write-up: proof of `lem:periodic`). -/
noncomputable def periodicPoly (n h : ℕ) [NeZero n] (t : ZMod h → ℕ) : CyclicPoly n :=
  ∑ j : ZMod n, monomial j (t (j.val : ZMod h))

variable {p n : ℕ}

/-- `∑_{m < qh} f(m̄) = q ∑_{m < h} f(m̄)` for `f` on `ℤ/hℤ`. -/
theorem sum_range_mul_comp_cast {M : Type*} [AddCommMonoid M] (q h : ℕ) (f : ZMod h → M) :
    ∑ m ∈ Finset.range (q * h), f (m : ZMod h) = q • ∑ m ∈ Finset.range h, f (m : ZMod h) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]

/-- **Sums of `h`-periodic functions** (write-up: proof of `lem:periodic`, "Every element
of `ℤ/hℤ` is the residue of exactly `q` elements of `ℤ/nℤ`").  For `n = q h`:
`∑_{j ∈ ℤ/nℤ} f(j̄) = q ∑_{i ∈ ℤ/hℤ} f(i)`. -/
theorem sum_comp_val_cast_eq [NeZero n] {q h : ℕ} [NeZero h] (hn : n = q * h)
    {M : Type*} [AddCommMonoid M] (f : ZMod h → M) :
    ∑ j : ZMod n, f (j.val : ZMod h) = q • ∑ i : ZMod h, f i := by
  have e1 := sum_zmod_val_eq_sum_range (n := n) (fun m => f (m : ZMod h))
  have e2 := sum_zmod_val_eq_sum_range (n := h) (fun m => f (m : ZMod h))
  simp only [ZMod.natCast_zmod_val] at e1 e2
  rw [e1, e2, show Finset.range n = Finset.range (q * h) by rw [hn], sum_range_mul_comp_cast]

/-- **`|𝒢_i| ≤ 2q`** (write-up: `lem:periodic`, first assertion). -/
theorem card_periodicPlaces_le [NeZero n] {q h : ℕ} (hn : n = q * h) (a b : ℕ)
    (i : ZMod h) : (periodicPlaces n h a b i).card ≤ 2 * q := by
  have : NeZero h := ⟨by rintro rfl; exact NeZero.ne n (by rw [hn, mul_zero])⟩
  have hfib : ∀ c : ZMod h,
      (Finset.univ.filter fun j : ZMod n => (j.val : ZMod h) = c).card = q := by
    intro c
    rw [Finset.card_filter]
    have e := sum_comp_val_cast_eq hn (M := ℕ) (fun x => if x = c then 1 else 0)
    rw [e]
    simp
  unfold periodicPlaces
  rw [Finset.filter_or]
  calc _ ≤ _ := Finset.card_union_le _ _
    _ = 2 * q := by rw [hfib, hfib]; ring

/-- `∑_{m < qh, m ≡ i (h)} x^m = ∑_{l < q} x^{i + lh}` for `i < h`. -/
theorem sum_range_mul_ite_pow {R : Type*} [CommSemiring R] (x : R) {h i : ℕ} (hi : i < h)
    (q : ℕ) :
    ∑ m ∈ Finset.range (q * h), (if (m : ZMod h) = (i : ZMod h) then x ^ m else 0) =
      ∑ l ∈ Finset.range q, x ^ (i + l * h) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have hcast : ∀ y : ℕ, ((q * h + y : ℕ) : ZMod h) = (y : ZMod h) := by
      intro y; push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
    simp_rw [hcast]
    rw [Finset.sum_eq_single i]
    · split_ifs with hc
      · rw [add_comm]
      · exact absurd rfl hc
    · intro y hy hyi
      rw [ite_eq_right_iff]
      intro hc
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp hy),
        Nat.mod_eq_of_lt hi] at hc
      exact absurd hc hyi
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'

/-- **The elements `μ_i`** (write-up: `eq:mui`, first formula).  For `n = q h`:
`μ(p^i) = ∑_{j ∈ ℤ/nℤ, j̄ = ī} p^j` in `ℤ/N_nℤ`, where `μ = inflate p n h`. -/
theorem inflate_pow_eq_sum [NeZero n] (hp : 2 ≤ p) {q h : ℕ} [NeZero h] (hn : n = q * h)
    (i : ℕ) :
    inflate p n h ((p : ZMod (p ^ h - 1)) ^ i) =
      ∑ j ∈ Finset.univ.filter (fun j : ZMod n => (j.val : ZMod h) = (i : ZMod h)),
        (p : ZMod (p ^ n - 1)) ^ j.val := by
  have hh : 0 < h := NeZero.pos h
  have hdvd : h ∣ n := ⟨q, by rw [hn, mul_comm]⟩
  rw [← pow_mod_eq_pow_zmod (by omega) h i, ← ZMod.natCast_mod i h]
  have hi : i % h < h := Nat.mod_lt _ hh
  generalize i % h = i' at hi ⊢
  have hph : 2 ≤ p ^ h := le_trans hp (Nat.le_self_pow hh.ne' p)
  have hM : (p ^ n - 1) / (p ^ h - 1) = ∑ l ∈ Finset.range q, (p ^ h) ^ l := by
    have h1 := geom_sum_mul_sub_one (p := p ^ h) (by omega) q
    rw [← pow_mul, mul_comm h q, ← hn] at h1
    exact Nat.div_eq_of_eq_mul_left (by omega) h1.symm
  have hL : inflate p n h ((p : ZMod (p ^ h - 1)) ^ i') =
      ∑ l ∈ Finset.range q, (p : ZMod (p ^ n - 1)) ^ (i' + l * h) := by
    unfold inflate
    have hv : ((p : ZMod (p ^ h - 1)) ^ i').val = p ^ i' % (p ^ h - 1) := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    rw [hv, cast_mod_mul_inflate hdvd, hM]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hR : ∑ j ∈ Finset.univ.filter (fun j : ZMod n => (j.val : ZMod h) = (i' : ZMod h)),
      (p : ZMod (p ^ n - 1)) ^ j.val =
      ∑ l ∈ Finset.range q, (p : ZMod (p ^ n - 1)) ^ (i' + l * h) := by
    rw [Finset.sum_filter]
    have e := sum_zmod_val_eq_sum_range (n := n)
      (fun m => if (m : ZMod h) = (i' : ZMod h) then (p : ZMod (p ^ n - 1)) ^ m else 0)
    rw [e, show Finset.range n = Finset.range (q * h) by rw [hn]]
    exact sum_range_mul_ite_pow _ hi q
  rw [hL, hR]

/-- Grouping by residues modulo `h`: `∑_{j ∈ ℤ/nℤ} g(j̄) p^j = ∑_{i ∈ ℤ/hℤ} g(i) μ(p^i)`. -/
theorem sum_comp_val_cast_mul_pow_eq [NeZero n] (hp : 2 ≤ p) {q h : ℕ} [NeZero h]
    (hn : n = q * h) (g : ZMod h → ZMod (p ^ n - 1)) :
    ∑ j : ZMod n, g (j.val : ZMod h) * (p : ZMod (p ^ n - 1)) ^ j.val =
      ∑ i : ZMod h, g i * inflate p n h ((p : ZMod (p ^ h - 1)) ^ i.val) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j : ZMod n => (j.val : ZMod h))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inflate_pow_eq_sum hp hn, ZMod.natCast_zmod_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

/-- **`d z'` for periodic `z'`** (write-up: proof of `lem:periodic`, `eq:mui` second formula
and the computation of `dz'`).  If `n = q h` and the image of `d` in `ℤ/N_hℤ` is
`p^a + p^b`, then for every `t : ℤ/hℤ → ℕ`, with `s_i = t_{i-a} + t_{i-b}`:
`d Ξ'(p) = ∑_{j ∈ ℤ/nℤ} s_{j̄} p^j`. -/
theorem mul_evalAtP_periodicPoly [NeZero n] (hp : 2 ≤ p) {q h : ℕ} [NeZero h]
    (hn : n = q * h) {d : ZMod (p ^ n - 1)} {a b : ℕ}
    (hab : reduceExponent p n h d = (p : ZMod (p ^ h - 1)) ^ a + (p : ZMod (p ^ h - 1)) ^ b)
    (t : ZMod h → ℕ) :
    d * evalAtP p n (periodicPoly n h t) =
      ∑ j : ZMod n, ((t ((j.val : ZMod h) - a) + t ((j.val : ZMod h) - b) : ℕ) :
        ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ j.val := by
  have hdvd : h ∣ n := ⟨q, by rw [hn, mul_comm]⟩
  have hm : ∀ k : ℕ, inflate p n h ((p : ZMod (p ^ h - 1)) ^ k) =
      inflate p n h ((p : ZMod (p ^ h - 1)) ^ ((k : ZMod h).val)) := by
    intro k
    rw [ZMod.val_natCast, pow_mod_eq_pow_zmod (by omega)]
  have hdm : ∀ c : ZMod h, d * inflate p n h ((p : ZMod (p ^ h - 1)) ^ c.val) =
      inflate p n h ((p : ZMod (p ^ h - 1)) ^ (c + a).val) +
        inflate p n h ((p : ZMod (p ^ h - 1)) ^ (c + b).val) := by
    intro c
    rw [← inflate_reduceExponent_mul hp hdvd, hab, add_mul, ← pow_add, ← pow_add,
      inflate_add hp hdvd, hm (a + c.val), hm (b + c.val)]
    push_cast
    rw [ZMod.natCast_zmod_val, add_comm (a : ZMod h) c, add_comm (b : ZMod h) c]
  have hev : evalAtP p n (periodicPoly n h t) =
      ∑ j : ZMod n, ((t (j.val : ZMod h) : ℕ) : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ j.val := by
    unfold periodicPoly
    rw [evalAtP_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalAtP_monomial]
    push_cast
    rfl
  have e1 := sum_comp_val_cast_mul_pow_eq hp hn (fun c => ((t c : ℕ) : ZMod (p ^ n - 1)))
  have e2 := sum_comp_val_cast_mul_pow_eq hp hn
    (fun c => ((t (c - a) + t (c - b) : ℕ) : ZMod (p ^ n - 1)))
  rw [hev, e1, e2, Finset.mul_sum]
  simp_rw [mul_left_comm d, hdm, mul_add, Finset.sum_add_distrib, Nat.cast_add, add_mul]
  have r : ∀ x : ZMod h, ∑ i : ZMod h, ((t i : ℕ) : ZMod (p ^ n - 1)) *
      inflate p n h ((p : ZMod (p ^ h - 1)) ^ (i + x).val) =
      ∑ i : ZMod h, ((t (i - x) : ℕ) : ZMod (p ^ n - 1)) *
        inflate p n h ((p : ZMod (p ^ h - 1)) ^ i.val) := by
    intro x
    symm
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    simp
  rw [r, r, Finset.sum_add_distrib]

/-- `w(x + p y) = x + w(y)` for a digit `x < p`. -/
theorem digits_sum_add_mul (hp : 2 ≤ p) {x : ℕ} (hx : x < p) (y : ℕ) :
    (Nat.digits p (x + p * y)).sum = x + (Nat.digits p y).sum := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy; simp
  · rw [Nat.digits_add p (by omega) x y hx (not_and_or.mp hxy), List.sum_cons]

/-- `w(∑_{i<m} c_i p^i) = ∑_{i<m} c_i` for digits `c_i < p`. -/
theorem digits_sum_sum_range_mul_pow (hp : 2 ≤ p) (m : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < p) :
    (Nat.digits p (∑ i ∈ Finset.range m, c i * p ^ i)).sum = ∑ i ∈ Finset.range m, c i := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range m, c (i + 1) * p ^ (i + 1) + c 0 * p ^ 0 =
        c 0 + p * ∑ i ∈ Finset.range m, c (i + 1) * p ^ i := by
      rw [Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, digits_sum_add_mul hp (hc 0), ih (fun i => c (i + 1)) (fun i => hc _), add_comm]

/-- `∑_{i<m} (p-1) p^i = p^m - 1`. -/
theorem sum_range_pred_mul_pow (hp : 1 ≤ p) (m : ℕ) :
    ∑ i ∈ Finset.range m, (p - 1) * p ^ i = p ^ m - 1 := by
  rw [← Finset.mul_sum, mul_comm, geom_sum_mul_sub_one hp]

/-- **Digit sum of a carry-free sum** (write-up: proof of `lem:periodic`, "By the claim,
the integer `∑_j (y_j + s_{j̄}) p^j` lies between `0` and `N - 1`, and its digits are the
integers `y_j + s_{j̄}`").  If `c_j ≤ p - 1` for all `j` and not all `c_j` equal `p - 1`, then
`w(∑_j c_j p^j) = ∑_j c_j`. -/
theorem digitSum_sum_mul_pow_eq [NeZero n] (hp : 2 ≤ p) (c : ZMod n → ℕ)
    (hc : ∀ j, c j ≤ p - 1) (hne : ∃ j, c j ≠ p - 1) :
    digitSum p n (∑ j : ZMod n, (c j : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ j.val) =
      ∑ j, c j := by
  have hv := sum_zmod_val_eq_sum_range (n := n) (fun m => c (m : ZMod n) * p ^ m)
  have hs := sum_zmod_val_eq_sum_range (n := n) (fun m => c (m : ZMod n))
  simp only [ZMod.natCast_zmod_val] at hv hs
  have hvlt : ∑ m ∈ Finset.range n, c (m : ZMod n) * p ^ m < p ^ n - 1 := by
    rw [← sum_range_pred_mul_pow (by omega) n]
    obtain ⟨j, hj⟩ := hne
    apply Finset.sum_lt_sum
    · intro m _; exact Nat.mul_le_mul_right _ (hc _)
    · refine ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ?_⟩
      rw [ZMod.natCast_zmod_val]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hc j) hj) (by positivity)
  have : NeZero (p ^ n - 1) := ⟨by omega⟩
  have hz : (∑ j : ZMod n, (c j : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ j.val) =
      ((∑ m ∈ Finset.range n, c (m : ZMod n) * p ^ m : ℕ) : ZMod (p ^ n - 1)) := by
    rw [← hv]; push_cast; rfl
  rw [hz, hs]
  unfold digitSum
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hvlt]
  exact digits_sum_sum_range_mul_pow hp n _ (fun m => by have := hc (m : ZMod n); omega)

/-- **The digit sum of `d (z + z')`** (write-up: proof of `lem:periodic`, from
`eq:carryfree` to `w(d(z + z')) = w(y) + 2q ∑_i t_i`).  With `t_i` the indicators of
`lem:periodic` for `y = d Ξ(p)` and `Ξ'` the corresponding periodic element, adding
`dΞ'(p)` to `y` produces no carries. -/
theorem digitSum_mul_add_periodicPoly [NeZero n] (hp : 5 ≤ p) {q h : ℕ} [NeZero h]
    (hn : n = q * h) {d : ZMod (p ^ n - 1)} {a b : ℕ}
    (hab : reduceExponent p n h d = (p : ZMod (p ^ h - 1)) ^ a + (p : ZMod (p ^ h - 1)) ^ b)
    (Ξ : CyclicPoly n) :
    digitSum p n (d * (evalAtP p n Ξ +
        evalAtP p n (periodicPoly n h (periodicIndicator p n h a b (d * evalAtP p n Ξ))))) =
      digitSum p n (d * evalAtP p n Ξ) +
        2 * q * ∑ i : ZMod h, periodicIndicator p n h a b (d * evalAtP p n Ξ) i := by
  have hp2 : 2 ≤ p := by omega
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos_of_neZero (n := n) hp2).ne'⟩
  set y := d * evalAtP p n Ξ with hy
  set t := periodicIndicator p n h a b y with ht
  have ht1 : ∀ i, t i ≤ 1 := fun i => by
    simp only [ht, periodicIndicator]; split_ifs <;> omega
  have hdig : ∀ j, residueDigit p n y j < p := residueDigit_lt hp2 y
  -- a place `j` with `t_{j̄-a} = 1` or `t_{j̄-b} = 1` has `y_j ≤ p - 4`
  have hlow : ∀ j : ZMod n, ∀ x : ℕ, (x = a ∨ x = b) → t ((j.val : ZMod h) - x) = 1 →
      residueDigit p n y j ≤ p - 4 := by
    intro j x hx htx
    simp only [ht, periodicIndicator] at htx
    split_ifs at htx with hall
    · refine hall j ?_
      simp only [periodicPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · left; ring
      · right; ring
  set c : ZMod n → ℕ := fun j =>
    residueDigit p n y j + (t ((j.val : ZMod h) - a) + t ((j.val : ZMod h) - b)) with hcdef
  have hpos : ∀ j, t ((j.val : ZMod h) - a) + t ((j.val : ZMod h) - b) ≠ 0 → c j ≤ p - 2 := by
    intro j hj
    have h4 : residueDigit p n y j ≤ p - 4 := by
      by_cases hta : t ((j.val : ZMod h) - a) = 0
      · exact hlow j b (Or.inr rfl) (by have := ht1 ((j.val : ZMod h) - b); omega)
      · exact hlow j a (Or.inl rfl) (by have := ht1 ((j.val : ZMod h) - a); omega)
    have h1 := ht1 ((j.val : ZMod h) - a)
    have h2 := ht1 ((j.val : ZMod h) - b)
    simp only [hcdef]
    omega
  have hcle : ∀ j, c j ≤ p - 1 := by
    intro j
    by_cases hs0 : t ((j.val : ZMod h) - a) + t ((j.val : ZMod h) - b) = 0
    · simp only [hcdef, hs0, add_zero]; have := hdig j; omega
    · have := hpos j hs0; omega
  have hcne : ∃ j, c j ≠ p - 1 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hdall : ∀ j, residueDigit p n y j = p - 1 := by
      intro j
      by_cases hs0 : t ((j.val : ZMod h) - a) + t ((j.val : ZMod h) - b) = 0
      · have := hall j; simp only [hcdef, hs0, add_zero] at this; exact this
      · have := hpos j hs0; have := hall j; omega
    have hval := val_eq_sum_residueDigit hp2 y
    simp only [hdall] at hval
    have e := sum_zmod_val_eq_sum_range (n := n) (fun m => (p - 1) * p ^ m)
    rw [e, sum_range_pred_mul_pow (by omega)] at hval
    have := ZMod.val_lt y
    omega
  -- `d (z + z') = ∑_j c_j p^j`
  have hysum : y = ∑ j : ZMod n, (residueDigit p n y j : ZMod (p ^ n - 1)) *
      (p : ZMod (p ^ n - 1)) ^ j.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y, val_eq_sum_residueDigit hp2 y]
    push_cast
    rfl
  have heq : d * (evalAtP p n Ξ + evalAtP p n (periodicPoly n h t)) =
      ∑ j : ZMod n, (c j : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ j.val := by
    rw [mul_add, ← hy, mul_evalAtP_periodicPoly hp2 hn hab t]
    conv_lhs => rw [hysum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hcdef]
    push_cast
    ring
  rw [heq, digitSum_sum_mul_pow_eq hp2 c hcle hcne]
  simp only [hcdef]
  rw [Finset.sum_add_distrib, sum_residueDigit hp2,
    sum_comp_val_cast_eq hn (fun x => t (x - a) + t (x - b)), Finset.sum_add_distrib,
    smul_eq_mul]
  have r : ∀ x : ZMod h, ∑ i : ZMod h, t (i - x) = ∑ i : ZMod h, t i := fun x =>
    Equiv.sum_comp (Equiv.subRight x) t
  rw [r, r]
  ring

/-- The coefficients of `Ξ'`: `Ξ'_a = t_{ā}`. -/
theorem coeff_periodicPoly [NeZero n] {h : ℕ} (t : ZMod h → ℕ) (a : ZMod n) :
    (periodicPoly n h t).coeff a = t (a.val : ZMod h) := by
  unfold periodicPoly monomial
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- **The norm of `Ξ + Ξ'`** (write-up: proof of `lem:periodic`):
`‖Ξ + Ξ'‖₁ = ‖Ξ‖₁ + q ∑_i t_i` for `Ξ ∈ ℛ_n^+`. -/
theorem l1Norm_add_periodicPoly [NeZero n] {q h : ℕ} [NeZero h] (hn : n = q * h)
    {Ξ : CyclicPoly n} (hΞ : Ξ.IsNonneg) (t : ZMod h → ℕ) :
    l1Norm (Ξ + periodicPoly n h t) = l1Norm Ξ + q * ∑ i : ZMod h, t i := by
  rw [l1Norm_eq_sum_fintype, l1Norm_eq_sum_fintype, ← smul_eq_mul,
    ← sum_comp_val_cast_eq hn t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_periodicPoly,
    Int.natAbs_add_of_nonneg (hΞ a) (Nat.cast_nonneg _), Int.natAbs_natCast]

/-- **Elements with periodic digits** (write-up: `lem:periodic`, inequality
`eq:periodic`, doubled).  Let `p ≥ 5`, `n = q h`, let `d ∈ ℤ/N_nℤ` satisfy `eq:upper` and have
image `p^a + p^b` in `ℤ/N_hℤ`, let `Ξ ∈ ℛ_n^+` and `y = dΞ(p)`.  Then
`2 w(y) + 2q ∑_{i ∈ ℤ/hℤ} t_i ≤ n(p-1) + 2 ‖Ξ‖₁`. -/
theorem two_mul_digitSum_add_le [NeZero n] (hp : 5 ≤ p) {q h : ℕ} [NeZero h]
    (hn : n = q * h) {d : ZMod (p ^ n - 1)} (hd : SatisfiesUpperBound p n d) {a b : ℕ}
    (hab : reduceExponent p n h d = (p : ZMod (p ^ h - 1)) ^ a + (p : ZMod (p ^ h - 1)) ^ b)
    {Ξ : CyclicPoly n} (hΞ : Ξ.IsNonneg) :
    2 * digitSum p n (d * evalAtP p n Ξ) +
        2 * q * ∑ i : ZMod h, periodicIndicator p n h a b (d * evalAtP p n Ξ) i ≤
      n * (p - 1) + 2 * l1Norm Ξ := by
  set t := periodicIndicator p n h a b (d * evalAtP p n Ξ) with ht
  have h1 := digitSum_mul_add_periodicPoly hp hn hab Ξ
  rw [← ht] at h1
  have h2 := hd (evalAtP p n Ξ + evalAtP p n (periodicPoly n h t))
  have hnn : (Ξ + periodicPoly n h t).IsNonneg := fun a => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_periodicPoly]
    have := hΞ a
    positivity
  have h3 := digitSum_evalAtP_le_l1Norm (by omega : 3 ≤ p) hnn
  rw [evalAtP_add] at h3
  have h4 := l1Norm_add_periodicPoly hn hΞ t
  rw [h1] at h2
  rw [h4] at h3
  nlinarith

end DembowskiOstrom
