import Std

/-!
# The fourth-order recurrence for OEIS A137644

Conjectured by R. J. Mathar, 2026-12-11.
The factorial ratios use exact rational arithmetic.
-/

open Lean.Grind
namespace A137644

def fact : Nat → Rat
  | 0 => 1
  | n+1 => ((n : Rat)+1) * fact n

def choose (n k : Nat) : Rat :=
  if k ≤ n then fact n / (fact k * fact (n-k)) else 0

/-- Zero extension is important when summing shifted rows over 0,...,n. -/
def F (n k : Nat) : Rat :=
  if k ≤ n then choose (n+k) k * choose (n+k) (n-k) else 0

def invFac (n : Nat) : Rat := (fact n)⁻¹

/-- Reciprocal factorial at r-i, using zero for negative arguments. -/
def shifted (r i : Nat) : Rat :=
  if i ≤ r then invFac (r-i) else 0

def G (n k : Nat) : Rat :=
  if k ≤ n then
    fact (n+k-4)^2 * invFac k * invFac (2*k) * invFac (n-2) * invFac (n-k)
  else 0

theorem G_end (n : Nat) : G n (n+1) = 0 := by
  rw [G, if_neg (by omega : ¬ n+1 ≤ n)]

theorem cast_sub {u v : Nat} (hv : v ≤ u) :
    ((u-v : Nat) : Rat) = (u : Rat)-v := by
  have h := congrArg (fun a : Nat => (a : Rat)) (Nat.sub_add_cancel hv)
  change ((u-v+v : Nat) : Rat) = (u : Rat) at h
  rw [Rat.natCast_add] at h
  grind only

theorem inv_down (n : Nat) : invFac n = ((n : Rat)+1) * invFac (n+1) := by
  have h : (n : Rat)+1 ≠ 0 := by
    have := Rat.natCast_nonneg (a:=n)
    grind only
  unfold invFac
  rw [fact, Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm ((n : Rat)+1),
      Rat.mul_assoc, Rat.mul_inv_cancel _ h, Rat.mul_one]

theorem inv_pred {u : Nat} (hu : 1 ≤ u) :
    invFac (u-1) = (u : Rat) * invFac u := by
  obtain ⟨v,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
  rw [Nat.add_sub_cancel, inv_down v]
  grind

theorem fact_pred {u : Nat} (hu : 1 ≤ u) :
    fact u = (u : Rat) * fact (u-1) := by
  obtain ⟨v,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
  rw [Nat.add_sub_cancel, fact]
  grind

theorem shift_zero (r : Nat) : shifted r 0 = invFac r := by
  simp [shifted]

theorem shift_succ (r i : Nat) :
    shifted r (i+1) = ((r : Rat)-i) * shifted r i := by
  by_cases h : i+1 ≤ r
  · simp only [shifted, if_pos h, if_pos (show i ≤ r by omega)]
    rw [← Nat.sub_sub, inv_pred (by omega : 1 ≤ r-i), cast_sub (by omega : i ≤ r)]
  by_cases h' : i ≤ r
  · have : r = i := by omega
    subst r
    rw [shifted, if_neg h]
    grind only
  · rw [shifted, if_neg h, shifted, if_neg h']
    grind only

theorem inv_pair (a b : Nat) :
    (fact a * fact b)⁻¹ = invFac a * invFac b := by
  unfold invFac
  rw [Rat.inv_mul_rev, Rat.mul_comm]

theorem F_ratio {n k : Nat} (hk : k ≤ n) :
    F n k = fact (n+k)^2 * invFac k * invFac (2*k) * invFac n * invFac (n-k) := by
  simp only [F, if_pos hk, choose, if_pos (show k ≤ n+k by omega),
    if_pos (show n-k ≤ n+k by omega), Nat.add_sub_cancel,
    show n+k-(n-k) = 2*k by omega, Field.div_eq_mul_inv, inv_pair]
  grind only

theorem F_shift {n k : Nat} (hk : k ≤ n) (i : Nat) (hi : i ≤ n) :
    F (n-i) k =
    fact (n+k-i)^2 * invFac k * invFac (2*k) * invFac (n-i) * shifted (n-k) i := by
  by_cases h : k ≤ n-i
  · rw [F_ratio h, shifted, if_pos (by omega : i ≤ n-k),
        show n-i+k = n+k-i by omega, show n-i-k = n-k-i by omega]
  · rw [F, if_neg h, shifted, if_neg (by omega : ¬ i ≤ n-k)]
    grind only

theorem fact_at {n k i : Nat} (hi : i < n+k) :
    fact (n+k-i) = ((n : Rat)+k-i) * fact (n+k-(i+1)) := by
  rw [fact_pred (by omega : 1 ≤ n+k-i), Nat.sub_sub, cast_sub (by omega : i ≤ n+k), Rat.natCast_add]

theorem inv_at {n i : Nat} (hi : i < n) :
    invFac (n-(i+1)) = ((n : Rat)-i) * invFac (n-i) := by
  rw [← Nat.sub_sub, inv_pred (by omega : 1 ≤ n-i), cast_sub (by omega : i ≤ n)]

theorem shift_at {n k : Nat} (hk : k ≤ n) (i : Nat) :
    shifted (n-k) (i+1) = ((n : Rat)-k-i) * shifted (n-k) i := by
  rw [shift_succ, cast_sub hk]

/-- The normalized kernel cancels the forward factorial ratio in k. -/
theorem G_step {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    2*((k:Rat)+1)^2*(2*(k:Rat)+1) * G n (k+1) =
    ((n:Rat)+k-3)^2*((n:Rat)-k) * G n k := by
  by_cases h : k = n
  · subst k
    rw [G_end]
    grind only
  have hk' : k+1 ≤ n := by omega
  have ht : fact (n+(k+1)-4) = ((n:Rat)+k-3) * fact (n+k-4) := by
    rw [show n+(k+1)-4 = n+k-3 by omega]
    exact fact_at (by omega : 3 < n+k)
  have hs : invFac (n-(k+1)) = ((n:Rat)-k) * invFac (n-k) := inv_at hk'
  rw [G, if_pos hk', G, if_pos hk, ht, hs, show 2*(k+1) = 2*k+1+1 by omega,
      inv_down k, inv_down (2*k), inv_down (2*k+1)]
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  grind only

/-- Clear the factorial ratios for the five successive rows. -/
theorem F0 {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    (n:Rat)*((n:Rat)-1)*F n k =
    (((n:Rat)+k)*((n:Rat)+k-1)*((n:Rat)+k-2)*((n:Rat)+k-3))^2 * G n k := by
  rw [F_ratio hk, G, if_pos hk,
      fact_pred (by omega : 1 ≤ n+k), Rat.natCast_add, fact_at (by omega : 1 < n+k),
      fact_at (by omega : 2 < n+k), fact_at (by omega : 3 < n+k),
      inv_at (by omega : 1 < n), inv_at (by omega : 0 < n)]
  grind only

theorem F1 {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    ((n:Rat)-1)*F (n-1) k =
    ((n:Rat)-k)*(((n:Rat)+k-1)*((n:Rat)+k-2)*((n:Rat)+k-3))^2 * G n k := by
  rw [F_shift hk 1 (by omega), G, if_pos hk,
      fact_at (by omega : 1 < n+k), fact_at (by omega : 2 < n+k),
      fact_at (by omega : 3 < n+k), inv_at (by omega : 1 < n),
      shift_at hk 0, shift_zero]
  grind only

theorem F2 {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    F (n-2) k =
    ((n:Rat)-k)*((n:Rat)-k-1)*(((n:Rat)+k-2)*((n:Rat)+k-3))^2 * G n k := by
  rw [F_shift hk 2 (by omega), G, if_pos hk,
      fact_at (by omega : 2 < n+k), fact_at (by omega : 3 < n+k),
      shift_at hk 1, shift_at hk 0, shift_zero]
  grind only

theorem F3 {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    F (n-3) k =
    ((n:Rat)-2)*((n:Rat)-k)*((n:Rat)-k-1)*((n:Rat)-k-2)*((n:Rat)+k-3)^2 * G n k := by
  rw [F_shift hk 3 (by omega), G, if_pos hk,
      fact_at (by omega : 3 < n+k), inv_at (by omega : 2 < n),
      shift_at hk 2, shift_at hk 1, shift_at hk 0, shift_zero]
  grind only

theorem F4 {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    F (n-4) k =
    ((n:Rat)-2)*((n:Rat)-3)*((n:Rat)-k)*((n:Rat)-k-1)*((n:Rat)-k-2)*((n:Rat)-k-3) * G n k := by
  rw [F_shift hk 4 (by omega), G, if_pos hk,
      inv_at (by omega : 3 < n), inv_at (by omega : 2 < n),
      shift_at hk 3, shift_at hk 2, shift_at hk 1, shift_at hk 0, shift_zero]
  grind

end A137644

namespace A137644

/-- Summation on 0 ≤ k ≤ n. -/
def total (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | k+1 => total f k + f (k+1)

/-- The OEIS definition, using the exact factorial quotient above. -/
def a (n : Nat) := total (F n) n

/-- The certificate is a degree-five polynomial in k. -/
def P (n k : Rat) : Rat :=
  (n-2)*(n-3)*(540-2015*n+1628*n^2-341*n^3) +
  (-2490+12746*n-14731*n^2+6228*n^3-881*n^4)*k +
  (1791-6215*n+4682*n^2-982*n^3)*k^2 +
  (-693+1468*n-534*n^2)*k^3 + (129-133*n)*k^4 - 9*k^5

/-- The coefficients still needed after F0 and F1 absorb n(n-1) and n-1. -/
def combine (n b0 b1 b2 b3 b4 : Rat) : Rat :=
  45*b0 - 2*(157*n-66)*b1 + 12*(-3*n^2+21*n-26)*b2 -
  2*(14*n+3)*(n-2)*b3 - 4*(2*n-5)*(n-3)*b4

def rowCombination (n a0 a1 a2 a3 a4 : Rat) : Rat :=
  combine n (n*(n-1)*a0) ((n-1)*a1) a2 a3 a4

def Q (n k : Rat) : Rat :=
  let m := n+k
  let r := n-k
  combine n
    ((m*(m-1)*(m-2)*(m-3))^2)
    (r*((m-1)*(m-2)*(m-3))^2)
    (r*(r-1)*((m-2)*(m-3))^2)
    ((n-2)*r*(r-1)*(r-2)*(m-3)^2)
    ((n-2)*(n-3)*r*(r-1)*(r-2)*(r-3))

set_option maxHeartbeats 1800000 in
theorem certificate (n k : Rat) :
    Q n k = (n+k-3)^2*(n-k)*P n (k+1) - 2*k^2*(2*k-1)*P n k := by
  unfold Q combine P
  grind only

def H (n k : Nat) : Rat :=
  (2*(k:Rat)^2*(2*(k:Rat)-1) * G n k) * P n k

def summand (n k : Nat) : Rat :=
  rowCombination n (F n k) (F (n-1) k) (F (n-2) k) (F (n-3) k) (F (n-4) k)

theorem scale_combine (n b0 b1 b2 b3 b4 g : Rat) :
    combine n (b0*g) (b1*g) (b2*g) (b3*g) (b4*g) =
    combine n b0 b1 b2 b3 b4 * g := by
  unfold combine
  grind only

theorem normalize {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    summand n k = Q n k * G n k := by
  unfold summand rowCombination Q
  rw [F0 hn hk, F1 hn hk, F2 hn hk, F3 hn hk, F4 hn hk]
  exact scale_combine _ _ _ _ _ _ _

theorem difference {n k : Nat} (hn : 4 ≤ n) (hk : k ≤ n) :
    summand n k = H n (k+1) - H n k := by
  rw [normalize hn hk, certificate, H, H, Rat.natCast_add, Rat.natCast_ofNat,
      show 2*((k:Rat)+1)-1 = 2*(k:Rat)+1 by grind only, G_step hn hk]
  grind only

theorem telescope {n t : Nat} (hn : 4 ≤ n) (ht : t ≤ n) :
    total (summand n) t = H n (t+1) := by
  induction t with
  | zero =>
    have hz : H n 0 = 0 := by
      rw [H]
      simp
      grind only
    rw [total, difference hn ht, hz]
    grind only
  | succ t ih =>
    rw [total, ih (by omega), difference hn ht]
    grind only

theorem row_zero {m k : Nat} (h : m < k) : F m k = 0 := by
  simp only [F, if_neg (Nat.not_le.mpr h)]

theorem sum_row {m n : Nat} (h : m ≤ n) :
    total (F m) n = a m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    rfl
  | succ t ih =>
    by_cases hm : m = t+1
    · subst m
      rfl
    rw [total, ih (by omega), row_zero (by omega : m < t+1)]
    grind only

theorem add_rows (n b c d e f u v w x y : Rat) :
    rowCombination n (b+u) (c+v) (d+w) (e+x) (f+y) =
      rowCombination n b c d e f + rowCombination n u v w x y := by
  unfold rowCombination combine
  grind only

theorem linearity (n t : Nat) :
    total (summand n) t =
      rowCombination n (total (F n) t) (total (F (n-1)) t)
        (total (F (n-2)) t) (total (F (n-3)) t) (total (F (n-4)) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [total, ih]
    rw [add_rows]
    rfl

/-- R. J. Mathar's five-term recurrence on https://oeis.org/A137644. -/
theorem recurrence (n : Nat) (hn : 4 ≤ n) :
    45*(n:Rat)*((n:Rat)-1)*a n
    - 2*(157*(n:Rat)-66)*((n:Rat)-1)*a (n-1)
    + 12*(-3*(n:Rat)^2+21*(n:Rat)-26)*a (n-2)
    - 2*(14*(n:Rat)+3)*((n:Rat)-2)*a (n-3)
    - 4*(2*(n:Rat)-5)*((n:Rat)-3)*a (n-4) = 0 := by
  have h := telescope hn (Nat.le_refl n)
  rw [linearity, sum_row (Nat.le_refl n), sum_row (by omega : n-1 ≤ n),
      sum_row (by omega : n-2 ≤ n), sum_row (by omega : n-3 ≤ n),
      sum_row (by omega : n-4 ≤ n), H, G_end] at h
  unfold rowCombination combine at h
  grind only

end A137644

#print axioms A137644.certificate
#print axioms A137644.difference
#print axioms A137644.recurrence

