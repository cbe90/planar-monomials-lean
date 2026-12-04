module

public import Mathlib.Data.Nat.Digits.Lemmas
public import PlanarDegreeBound.Planar
public import PlanarDegreeBound.FiniteField.Basic

@[expose] public section

/-!
# Bounded character exponents

The common exponent modulus and digit weight are `Planar.exponentModulus` and
`Planar.digitWeight`.  This module adds the bounded interval and the endpoint
convention for inverse multiplicative-character exponents.
-/

namespace PlanarDegreeBound

/-- Membership in the bounded exponent interval `{0, …, p^n - 1}`. -/
def InExponentRange (p n e : ℕ) : Prop :=
  e ≤ Planar.exponentModulus p n

/-- Exponent of the inverse of a multiplicative-monoid character.  The two
endpoint characters `0` and `q-1` are fixed explicitly. -/
def inverseExponent (p n j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j = Planar.exponentModulus p n then Planar.exponentModulus p n
  else Planar.exponentModulus p n - j

/-- For positive bounded indices, adding the inverse exponent is divisible by
`q - 1` exactly on the diagonal. -/
theorem exponentModulus_dvd_add_inverseExponent_iff
    {p n i j : ℕ} (htop : 0 < Planar.exponentModulus p n)
    (hi : InExponentRange p n i) (hj : InExponentRange p n j)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    Planar.exponentModulus p n ∣ i + inverseExponent p n j ↔ i = j := by
  let N := Planar.exponentModulus p n
  change 0 < N at htop
  change i ≤ N at hi
  change j ≤ N at hj
  change N ∣ i + (if j = 0 then 0 else if j = N then N else N - j) ↔ i = j
  rw [ite_eq_right hj0]
  by_cases hjN : j = N
  · subst j
    rw [ite_eq_left rfl]
    constructor
    · intro hdiv
      have hNi : N ∣ i := (Nat.dvd_add_iff_left (dvd_refl N)).mpr hdiv
      exact le_antisymm hi (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hNi)
    · rintro rfl
      exact dvd_add (dvd_refl N) (dvd_refl N)
  · rw [ite_eq_right hjN]
    have hjlt : j < N := lt_of_le_of_ne hj hjN
    constructor
    · intro hdiv
      have hsumpos : 0 < i + (N - j) := Nat.add_pos_left (Nat.pos_of_ne_zero hi0) _
      have hcomplt : N - j < N := Nat.sub_lt htop (Nat.pos_of_ne_zero hj0)
      have hsumlt : i + (N - j) < N * 2 := by omega
      obtain ⟨k, hk⟩ := hdiv
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := Nat.eq_zero_of_not_pos hk0
        subst k
        simp at hk
        omega
      have hklt : k < 2 := by
        apply (Nat.mul_lt_mul_left htop).mp
        rw [← hk]
        exact hsumlt
      have hkone : k = 1 := by omega
      rw [hkone, mul_one] at hk
      omega
    · rintro rfl
      rw [Nat.add_sub_of_le hj]

theorem inverseExponent_pos
    {p n j : ℕ} (htop : 0 < Planar.exponentModulus p n)
    (hj : InExponentRange p n j) (hj0 : j ≠ 0) :
    0 < inverseExponent p n j := by
  rw [inverseExponent, ite_eq_right hj0]
  by_cases hjtop : j = Planar.exponentModulus p n
  · simpa [hjtop] using htop
  · rw [ite_eq_right hjtop]
    exact Nat.sub_pos_of_lt (lt_of_le_of_ne hj hjtop)

theorem exponentModulus_dvd_inverseExponent_iff
    {p n j : ℕ} (htop : 0 < Planar.exponentModulus p n)
    (hj : InExponentRange p n j) (hj0 : j ≠ 0) :
    Planar.exponentModulus p n ∣ inverseExponent p n j ↔ j = Planar.exponentModulus p n := by
  by_cases hjtop : j = Planar.exponentModulus p n
  · subst j
    simp [inverseExponent, htop.ne']
  · rw [inverseExponent, ite_eq_right hj0, ite_eq_right hjtop]
    constructor
    · intro hdiv
      have hinvpos : 0 < Planar.exponentModulus p n - j :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne hj hjtop)
      have hle := Nat.le_of_dvd hinvpos hdiv
      have hlt := Nat.sub_lt htop (Nat.pos_of_ne_zero hj0)
      omega
    · exact fun h ↦ (hjtop h).elim

private theorem sub_one_add_mul_sub_one
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a - 1) + a * (b - 1) = b * a - 1 := by
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right a hb
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm b a]
  omega

/-- Interpreting `n` copies of `p - 1` in base `p` gives `p^n - 1`. -/
theorem ofDigits_replicate_sub_one
    {p n : ℕ} (hp : 0 < p) :
    Nat.ofDigits p (List.replicate n (p - 1)) = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
      exact sub_one_add_mul_sub_one hp (pow_pos hp n)

/-- The ordinary base-`p` digits of `p^n - 1` are `n` copies of `p - 1`. -/
theorem digits_exponentModulus
    {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    Nat.digits p (Planar.exponentModulus p n) = List.replicate n (p - 1) := by
  have hp : p.Prime := Fact.out
  rw [Planar.exponentModulus, ← ofDigits_replicate_sub_one hp.pos]
  apply Nat.digits_ofDigits p hp.one_lt
  · intro a ha
    have ha' : a = p - 1 := List.eq_of_mem_replicate ha
    rw [ha']
    exact Nat.sub_lt hp.pos one_pos
  · intro hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa only [List.getLast_replicate_succ] using (Nat.sub_pos_of_lt hp.one_lt).ne'

theorem digitWeight_exponentModulus
    {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    Planar.digitWeight p (Planar.exponentModulus p n) = n * (p - 1) := by
  rw [Planar.digitWeight, digits_exponentModulus hn, List.sum_const_nat]

private theorem ofDigits_complement_add
    {p : ℕ} {L : List ℕ} (hp : 0 < p)
    (hL : ∀ a ∈ L, a < p) :
    Nat.ofDigits p (L.map fun a ↦ p - 1 - a) + Nat.ofDigits p L =
      p ^ L.length - 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha : a ≤ p - 1 := by
        exact Nat.le_pred_of_lt (hL a List.mem_cons_self)
      have htail : ∀ b ∈ L, b < p := by
        exact fun b hb ↦ hL b (List.mem_cons_of_mem a hb)
      rw [List.map_cons, Nat.ofDigits_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
      calc
        (p - 1 - a + p * Nat.ofDigits p (L.map fun b ↦ p - 1 - b)) +
            (a + p * Nat.ofDigits p L) =
            (p - 1) + p *
              (Nat.ofDigits p (L.map fun b ↦ p - 1 - b) + Nat.ofDigits p L) := by
              rw [Nat.mul_add]
              omega
        _ = (p - 1) + p * (p ^ L.length - 1) := by rw [ih htail]
        _ = p ^ L.length * p - 1 :=
          sub_one_add_mul_sub_one hp (pow_pos hp L.length)

private theorem sum_complement_add
    {p : ℕ} {L : List ℕ} (hL : ∀ a ∈ L, a < p) :
    (L.map fun a ↦ p - 1 - a).sum + L.sum = L.length * (p - 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha : a ≤ p - 1 := Nat.le_pred_of_lt (hL a List.mem_cons_self)
      have htail : ∀ b ∈ L, b < p := by
        exact fun b hb ↦ hL b (List.mem_cons_of_mem a hb)
      rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
      calc
        (p - 1 - a + (L.map fun b ↦ p - 1 - b).sum) + (a + L.sum) =
            (p - 1) + ((L.map fun b ↦ p - 1 - b).sum + L.sum) := by omega
        _ = (p - 1) + L.length * (p - 1) := by rw [ih htail]
        _ = (L.length + 1) * (p - 1) := by
          rw [Nat.add_mul, one_mul, Nat.add_comm]

theorem digitWeight_inverseExponent
    {p n j : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hj : InExponentRange p n j) (hj0 : j ≠ 0)
    (hjtop : j ≠ Planar.exponentModulus p n) :
    Planar.digitWeight p (inverseExponent p n j) =
      n * (p - 1) - Planar.digitWeight p j := by
  have hp : p.Prime := Fact.out
  have hjpow : j < p ^ n := by
    have hpow : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
    exact lt_of_le_of_lt hj (Nat.sub_lt (Nat.zero_lt_of_lt hpow) one_pos)
  let L := Nat.digitsAppend p n j
  have hLlength : L.length = n := Nat.length_digitsAppend hp.one_lt n hjpow
  have hL : ∀ a ∈ L, a < p := by
    exact fun a ha ↦ Nat.lt_of_mem_digitsAppend hp.one_lt n a ha
  have hvalue :
      Nat.ofDigits p (L.map fun a ↦ p - 1 - a) = Planar.exponentModulus p n - j := by
    have hadd := ofDigits_complement_add hp.pos hL
    have hLj : Nat.ofDigits p L = j :=
      (Nat.setInvOn_digitsAppend_ofDigits hp.one_lt n).2 (show j ∈ {m | m < p ^ n} from hjpow)
    rw [hLlength, hLj] at hadd
    change Nat.ofDigits p (L.map fun a ↦ p - 1 - a) = (p ^ n - 1) - j
    change Nat.ofDigits p (L.map fun a ↦ p - 1 - a) + j = p ^ n - 1 at hadd
    omega
  have hcompRange :
      (L.map fun a ↦ p - 1 - a) ∈
        {M : List ℕ | M.length = n ∧ ∀ a ∈ M, a < p} := by
    refine ⟨by simp [hLlength], ?_⟩
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    have := hL b hb
    omega
  have hcompWeight :
      Planar.digitWeight p (Planar.exponentModulus p n - j) =
        (L.map fun a ↦ p - 1 - a).sum := by
    unfold Planar.digitWeight
    rw [← hvalue, Nat.sum_digits_ofDigits_eq_sum hp.one_lt hcompRange]
  have hLsum : L.sum = Planar.digitWeight p j :=
    Nat.digitsAppend_sum_eq_digits_sum p n j
  have hsum := sum_complement_add hL
  rw [hLlength, hLsum] at hsum
  rw [inverseExponent, ite_eq_right hj0, ite_eq_right hjtop, hcompWeight]
  omega

end PlanarDegreeBound
