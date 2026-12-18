import AmmMath.TickMath

/-! Helpers for `AmmMath.TickMath.sqrtPriceAtTick_strictMono`.

`ratioAtAbsTick a` multiplies a Q64.64 seed by one factor per set bit and floors after each
product. `E a` is the same product with no flooring (unset bits contribute `2^64`), scaled by
`2^(64*18)`. Flooring loses less than one unit per factor, so `r a * Q^18 ≤ E a ≤ (r a + 18) * Q^18`
Going from `a` to `a + 1 = 2^j * (2h + 1)` changes only bits `0..j`; the exact products then differ
by a margin of more than `3800 * Q^18`, checked once per `j < 19`, so the floored ratio strictly
decreases. Positive ticks divide `u128::MAX` by the ratio, which keeps the order strict. -/

namespace B036Aux
open AmmMath.TickMath

/-- Exact product of the factors that `applyBits a` applies; an unset bit contributes `2^64`. -/
def P (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else Q64) * P a rest

/-- Product of all factors of a list. -/
def prodC : List (Nat × Nat) → Nat
  | [] => 1
  | (_, c) :: rest => c * prodC rest

/-- The seed chosen by bit 0. -/
def r0 (a : Nat) : Nat := if a.testBit 0 then BIT0_FACTOR else Q64

/-- Unfloored, scaled ratio. -/
def E (a : Nat) : Nat := r0 a * P a FACTORS

theorem factors_le' : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide

theorem P_append (a : Nat) (l1 l2 : List (Nat × Nat)) : P a (l1 ++ l2) = P a l1 * P a l2 := by
  induction l1 with
  | nil => simp [P]
  | cons p rest ih => obtain ⟨i, c⟩ := p; simp only [List.cons_append, P, ih, Nat.mul_assoc]

theorem P_congr (a b : Nat) (l : List (Nat × Nat)) (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    P a l = P b l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [P]
    rw [h (i, c) (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem P_le (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64) :
    P a l ≤ Q64 ^ l.length := by
  induction l with
  | nil => simp [P]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hf : (if a.testBit i then c else Q64) ≤ Q64 := by split <;> omega
    simp only [P, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (Q64 ^ rest.length)]
    exact Nat.mul_le_mul hf (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))

theorem P_ge (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64) : prodC l ≤ P a l := by
  induction l with
  | nil => simp [P, prodC]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hf : c ≤ (if a.testBit i then c else Q64) := by split <;> omega
    simp only [P, prodC]
    exact Nat.mul_le_mul hf (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))

/-- Flooring error bound for `applyBits`. -/
theorem bound (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) :
    applyBits a l r * Q64 ^ l.length ≤ r * P a l ∧
    r * P a l ≤ (applyBits a l r + l.length) * Q64 ^ l.length := by
  induction l generalizing r with
  | nil => simp [applyBits, P]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hQ : 0 < Q64 := Nat.two_pow_pos 64
    -- one floored step: `r1 * Q ≤ r * f < (r1 + 1) * Q`
    have step : (if a.testBit i then mulShift r c else r) * Q64 ≤
        r * (if a.testBit i then c else Q64) ∧
        r * (if a.testBit i then c else Q64) <
        ((if a.testBit i then mulShift r c else r) + 1) * Q64 := by
      split
      · unfold mulShift
        have h1 := Nat.div_add_mod (r * c) Q64
        have h2 := Nat.mod_lt (r * c) hQ
        refine ⟨Nat.div_mul_le_self _ _, ?_⟩
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r * c / Q64)]
        omega
      · refine ⟨Nat.le_refl _, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
    generalize hr1 : (if a.testBit i then mulShift r c else r) = r1 at step
    generalize hf : (if a.testBit i then c else Q64) = f at step
    have happ : applyBits a ((i, c) :: rest) r = applyBits a rest r1 := by
      simp only [applyBits]; rw [hr1]
    have hP : P a ((i, c) :: rest) = f * P a rest := by simp only [P]; rw [hf]
    rw [happ, hP, List.length_cons, Nat.pow_succ]
    obtain ⟨lo, hi⟩ := ih hrest r1
    generalize applyBits a rest r1 = r' at lo hi
    have hPr := P_le a rest hrest
    generalize P a rest = Pr at lo hi hPr
    generalize Q64 ^ rest.length = M at lo hi hPr
    obtain ⟨s1, s2⟩ := step
    constructor
    · calc r' * (M * Q64) = (r' * M) * Q64 := by rw [Nat.mul_assoc]
      _ ≤ (r1 * Pr) * Q64 := Nat.mul_le_mul_right _ lo
      _ = (r1 * Q64) * Pr := by rw [Nat.mul_assoc, Nat.mul_comm Pr, ← Nat.mul_assoc]
      _ ≤ (r * f) * Pr := Nat.mul_le_mul_right _ s1
      _ = r * (f * Pr) := by rw [Nat.mul_assoc]
    · calc r * (f * Pr) = (r * f) * Pr := by rw [Nat.mul_assoc]
      _ ≤ ((r1 + 1) * Q64) * Pr := Nat.mul_le_mul_right _ (Nat.le_of_lt s2)
      _ = (r1 * Pr) * Q64 + Pr * Q64 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm Q64 Pr,
          ← Nat.mul_assoc]
      _ ≤ ((r' + rest.length) * M) * Q64 + M * Q64 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hPr)
      _ = (r' + (rest.length + 1)) * (M * Q64) := by
        rw [← Nat.add_assoc, Nat.add_mul (r' + rest.length) 1 (M * Q64), Nat.one_mul,
          Nat.mul_assoc (r' + rest.length) M Q64]

theorem ratio_bounds (a : Nat) :
    ratioAtAbsTick a * Q64 ^ 18 ≤ E a ∧ E a ≤ (ratioAtAbsTick a + 18) * Q64 ^ 18 :=
  bound a FACTORS factors_le' (r0 a)

theorem exists_two_pow_mul_odd (n : Nat) (hn : 0 < n) : ∃ j h, n = 2 ^ j * (2 * h + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
    · obtain ⟨j, h, hj⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨j + 1, h, ?_⟩
      have hn2 : n = 2 * (n / 2) := by omega
      rw [hn2, hj, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]

/-- Per-`j` table: where the low/high factors sit, and the exact margin. -/
theorem table : ∀ j < 19,
    (∀ p ∈ FACTORS.take j, p.1 < j + 1) ∧ (∀ p ∈ FACTORS.drop j, j + 1 ≤ p.1) ∧
    r0 (2 ^ j) * P (2 ^ j) (FACTORS.take j) < r0 (2 ^ j - 1) * P (2 ^ j - 1) (FACTORS.take j) ∧
    18 * Q64 ^ 18 <
    (r0 (2 ^ j - 1) * P (2 ^ j - 1) (FACTORS.take j) - r0 (2 ^ j) * P (2 ^ j) (FACTORS.take j)) *
    prodC (FACTORS.drop j) := by
  decide +kernel

theorem E_step (a : Nat) (ha : a + 1 < 2 ^ 19) : E (a + 1) + 18 * Q64 ^ 18 < E a := by
  obtain ⟨j, h, hjh⟩ := exists_two_pow_mul_odd (a + 1) (by omega)
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hj : j < 19 := by
    refine Nat.lt_of_not_le fun hcon => ?_
    have h1 : 2 ^ 19 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hcon
    have h2 : 2 ^ j ≤ a + 1 := by rw [hjh]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsucc : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
  have e1 : a + 1 = 2 ^ (j + 1) * h + 2 ^ j := by
    rw [hjh, hsucc, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have e0 : a = 2 ^ (j + 1) * h + (2 ^ j - 1) := by omega
  have bitsA : ∀ i, a.testBit i = if i < j + 1 then (2 ^ j - 1).testBit i else h.testBit (i - (j + 1)) := by
    intro i; rw [e0]; exact Nat.testBit_two_pow_mul_add h (by omega) i
  have bitsB : ∀ i, (a + 1).testBit i = if i < j + 1 then (2 ^ j).testBit i else h.testBit (i - (j + 1)) := by
    intro i; rw [e1]; exact Nat.testBit_two_pow_mul_add h (by omega) i
  obtain ⟨hlo, hhi, hlt, hmargin⟩ := table j hj
  -- split the factor list at `j`
  have hsplit : FACTORS = FACTORS.take j ++ FACTORS.drop j := (List.take_append_drop j FACTORS).symm
  have hdrop_le : ∀ p ∈ FACTORS.drop j, p.2 ≤ Q64 :=
    fun p hp => factors_le' p (List.mem_of_mem_drop hp)
  have lowA : r0 a * P a (FACTORS.take j) = r0 (2 ^ j - 1) * P (2 ^ j - 1) (FACTORS.take j) := by
    have hb0 : a.testBit 0 = (2 ^ j - 1).testBit 0 := by rw [bitsA 0, ite_eq_left (by omega)]
    rw [show r0 a = r0 (2 ^ j - 1) by unfold r0; rw [hb0]]
    rw [P_congr a (2 ^ j - 1) _ (fun p hp => by rw [bitsA, ite_eq_left (hlo p hp)])]
  have lowB : r0 (a + 1) * P (a + 1) (FACTORS.take j) = r0 (2 ^ j) * P (2 ^ j) (FACTORS.take j) := by
    have hb0 : (a + 1).testBit 0 = (2 ^ j).testBit 0 := by rw [bitsB 0, ite_eq_left (by omega)]
    rw [show r0 (a + 1) = r0 (2 ^ j) by unfold r0; rw [hb0]]
    rw [P_congr (a + 1) (2 ^ j) _ (fun p hp => by rw [bitsB, ite_eq_left (hlo p hp)])]
  have high : P (a + 1) (FACTORS.drop j) = P a (FACTORS.drop j) :=
    P_congr (a + 1) a _ (fun p hp => by
      rw [bitsA, bitsB, ite_eq_right (by have := hhi p hp; omega), ite_eq_right (by have := hhi p hp; omega)])
  have hH := P_ge a (FACTORS.drop j) hdrop_le
  have eA : E a = (r0 (2 ^ j - 1) * P (2 ^ j - 1) (FACTORS.take j)) * P a (FACTORS.drop j) := by
    unfold E; rw [hsplit, P_append, ← Nat.mul_assoc, ← hsplit, lowA]
  have eB : E (a + 1) = (r0 (2 ^ j) * P (2 ^ j) (FACTORS.take j)) * P a (FACTORS.drop j) := by
    unfold E; rw [hsplit, P_append, ← Nat.mul_assoc, ← hsplit, lowB, high]
  rw [eA, eB]
  generalize r0 (2 ^ j - 1) * P (2 ^ j - 1) (FACTORS.take j) = L at hlt hmargin ⊢
  generalize r0 (2 ^ j) * P (2 ^ j) (FACTORS.take j) = L' at hlt hmargin ⊢
  generalize P a (FACTORS.drop j) = H at hH ⊢
  generalize prodC (FACTORS.drop j) = Hm at hH hmargin
  have h1 : (L - L') * Hm ≤ (L - L') * H := Nat.mul_le_mul_left _ hH
  have h2 : (L - L') * H = L * H - L' * H := Nat.sub_mul L L' H
  have h3 : L' * H ≤ L * H := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
  omega

theorem ratio_step (a : Nat) (ha : a + 1 < 2 ^ 19) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨l1, _⟩ := ratio_bounds (a + 1)
  obtain ⟨_, u0⟩ := ratio_bounds a
  have hs := E_step a ha
  rw [Nat.add_mul] at u0
  exact Nat.lt_of_mul_lt_mul_right (a := Q64 ^ 18) (by omega)

theorem ratio_anti (a k : Nat) (hb : a + k + 1 < 2 ^ 19) :
    ratioAtAbsTick (a + k + 1) < ratioAtAbsTick a := by
  induction k with
  | zero => exact ratio_step a (by omega)
  | succ k ih =>
    exact Nat.lt_trans (ratio_step (a + k + 1) (by omega)) (ih (by omega))

theorem ratio_anti' (a b : Nat) (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  exact ratio_anti a k (by omega)

end B036Aux

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  have hQ : Q64 = 18446744073709551616 := rfl
  have hU : U128_MAX = 340282366920938463463374607431768211455 := rfl
  have r0Q : ratioAtAbsTick 0 = Q64 := by decide +kernel
  have wd := sqrt_price_at_tick_well_defined t
  have wd' := sqrt_price_at_tick_well_defined t'
  by_cases ht' : t' ≤ 0
  · -- both ticks non-positive: the price is the ratio at `|t|`, decreasing in `|t|`
    have ht : t ≤ 0 := by omega
    have ha : (t.natAbs : Int) = -t := Int.ofNat_natAbs_of_nonpos ht
    have hb : (t'.natAbs : Int) = -t' := Int.ofNat_natAbs_of_nonpos ht'
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact B036Aux.ratio_anti' _ _ (by omega) (by omega)
  · have ht'0 : 0 < t' := by omega
    have hb : (t'.natAbs : Int) = t' := Int.natAbs_of_nonneg (by omega)
    have rbpos := wd'.1
    by_cases ht : t ≤ 0
    · -- crossing zero: `sqrtPriceAtTick t ≤ 2^64 < u128::MAX / ratio`
      have hle := wd.2.2.2.1 ht
      have hrb : ratioAtAbsTick t'.natAbs < Q64 := by
        rw [← r0Q]; exact B036Aux.ratio_anti' 0 _ (by omega) (by omega)
      have hgt : Q64 + 1 ≤ sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left ht'0]
        apply (Nat.le_div_iff_mul_le rbpos).2
        have : (Q64 + 1) * ratioAtAbsTick t'.natAbs ≤ (Q64 + 1) * (Q64 - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [hU]; rw [hQ] at this ⊢; omega
      omega
    · -- both positive: `u128::MAX / ratio` with a strictly smaller ratio
      have ht0 : 0 < t := by omega
      have ha : (t.natAbs : Int) = t := Int.natAbs_of_nonneg (by omega)
      have hrr : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        B036Aux.ratio_anti' _ _ (by omega) (by omega)
      have hraQ := wd.2.1
      have rapos := wd.1
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht0, ite_eq_left ht'0]
      generalize ratioAtAbsTick t.natAbs = ra at hrr hraQ rapos
      generalize ratioAtAbsTick t'.natAbs = rb at hrr rbpos
      have hq2 : U128_MAX / Q64 = Q64 - 1 := by rw [hU, hQ]
      have hq1 : Q64 - 1 ≤ U128_MAX / ra := by rw [← hq2]; exact Nat.div_le_div_left hraQ rapos
      have hqa : (U128_MAX / ra) * ra ≤ U128_MAX := Nat.div_mul_le_self _ _
      suffices hsuff : (U128_MAX / ra + 1) * rb ≤ U128_MAX by
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le rbpos).2 hsuff)
      generalize U128_MAX / ra = q at hq1 hqa ⊢
      obtain ⟨s, rfl⟩ : ∃ s, ra = s + 1 := ⟨ra - 1, by omega⟩
      have hm : (q + 1) * rb ≤ (q + 1) * s := Nat.mul_le_mul_left _ (by omega)
      have he : (q + 1) * s + q + 1 = q * (s + 1) + (s + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      omega
