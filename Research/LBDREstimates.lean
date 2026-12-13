import Std

/-!
The interval and affine estimates in Case 2 of LBDR.md, in any linearly
ordered commutative ring. All divisions have been cleared.
The intervals represent earlier jobs contributing positive excess on
one machine. Equilibrium and the assignment of intervals to machines
are handled in the written proof.
-/

open Lean.Grind

namespace LBDREstimates

variable {F : Type} [CommRing F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F]

def potential (r x : F) : F := (2*r-1)*x + 2*(r-1)*x*(1-x)

theorem cancel {x y : F} (hx : 0 < x) (hxy : 0 ≤ x*y) : 0 ≤ y := by
  by_cases hy : y < 0
  · have := OrderedRing.mul_neg_of_pos_of_neg hx hy
    grind only
  · grind only

theorem rising (r x y : F) (hr : 1 < r) (hxy : x ≤ y) (hy : y ≤ 1) :
    potential r x ≤ potential r y := by
  have h := OrderedRing.mul_nonneg (show 0 ≤ r-1 by grind only)
    (show 0 ≤ 2-x-y by grind only)
  have := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind only)
    (show 0 ≤ 1 + 2*(r-1)*(2-x-y) by grind only)
  unfold potential
  grind only

/-- p is the actual length and D the excess over its optimal length.
    The second input inequality follows from the Lipschitz property
    and the ratio order. -/
theorem local_bound (r s p D C B : F)
    (hC : C = s+p) (hp : 0 ≤ p) (hB : B ≤ 1)
    (h : D*(r-s) ≤ p*(B-C+D)) : D*(r-C) ≤ (C-s)*(1-C) := by
  subst C
  have := OrderedRing.mul_nonneg hp (show 0 ≤ 1-B by grind only)
  grind only

theorem increment (r s t D : F) (hr : 1 < r) (hst : s ≤ t) (ht : t ≤ 1)
    (excess : D*(r-t) ≤ (t-s)*(1-t)) :
    (2*r-1)^2 * D ≤ potential r t - potential r s := by
  have htime : 0 ≤ t-s := by grind only
  have hgap : 0 < r-t := by grind only
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ r-1 by grind only) htime
  have h2 := OrderedRing.mul_nonneg htime (show 0 ≤ r-t by grind only)
  have h3 := OrderedRing.sq_nonneg (a := 1-2*t)
  have hrem := OrderedRing.mul_nonneg h1
    (show 0 ≤ (1-2*t)^2 + 2*((t-s)*(r-t)) by grind only)
  have hD := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := 2*r-1))
    (show 0 ≤ (t-s)*(1-t) - D*(r-t) by grind only)
  have eq : (r-t)*(potential r t - potential r s - (2*r-1)^2 * D) =
      (r-1)*(t-s)*((1-2*t)^2 + 2*((t-s)*(r-t))) +
      (2*r-1)^2 * ((t-s)*(1-t) - D*(r-t)) := by
    unfold potential
    grind only
  have := cancel hgap (show 0 ≤ (r-t)*(potential r t - potential r s - (2*r-1)^2 * D)
    by rw [eq]; grind only)
  grind only

/-- An arbitrary finite sequence of ordered intervals in [0,1],
    accumulated through time t, with total excess E. -/
inductive Intervals (r : F) : F → F → Prop where
  | empty : Intervals r 0 0
  | add {x E s t D : F} (prev : Intervals r x E)
      (gap : x ≤ s) (step : s ≤ t) (bound : t ≤ 1)
      (cost : D*(r-t) ≤ (t-s)*(1-t)) : Intervals r t (E+D)

theorem cumulative (r t E : F) (hr : 1 < r) (seq : Intervals r t E) :
    (2*r-1)^2 * E ≤ potential r t ∧ t ≤ 1 := by
  induction seq with
  | empty => unfold potential; grind only
  | @add x F₀ s t D prev gap step bound cost ih =>
    have := rising r x s hr gap (by grind only)
    have := increment r s t D hr step bound cost
    grind only

theorem one_machine (r t E : F) (hr : 1 < r) (seq : Intervals r t E) :
    (2*r-1)*E ≤ 1 := by
  obtain ⟨h,ht⟩ := cumulative r t E hr seq
  have hi := rising r t 1 hr ht (by grind only)
  have endval : potential r 1 = 2*r-1 := by unfold potential; grind only
  have := cancel (show 0 < 2*r-1 by grind only)
    (show 0 ≤ (2*r-1)*(1-(2*r-1)*E) by grind only)
  grind only

/-- Here h = 2 - 1/m, z = q*, and d = 1/(2r-1). -/
theorem affine (r h d z C : F) (hh : 3 ≤ 2*h) (hr : h < r)
    (hd : d*(2*r-1) = 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (bound : (r-1)*C ≤ (r-1)*(1+d) + z*((r-h)-(r-1)*(2-h))) :
    C ≤ h := by
  have hpos : 0 < r-1 := by grind only
  have hdn := cancel (show 0 < 2*r-1 by grind only)
    (show 0 ≤ (2*r-1)*d by grind only)
  have hd2 := OrderedRing.mul_nonneg hdn (show 0 ≤ 2*r-3 by grind only)
  have left := OrderedRing.mul_nonneg (show 0 ≤ r-1 by grind only)
    (show 0 ≤ h-1-d by grind only)
  have hl := OrderedRing.mul_nonneg (show 0 ≤ 1-z by grind only) left
  have hu := OrderedRing.mul_nonneg hz (show 0 ≤ h-1-d*(r-1) by grind only)
  have := cancel hpos (show 0 ≤ (r-1)*(h-C) by grind only)
  grind only

#print axioms local_bound
#print axioms increment
#print axioms one_machine
#print axioms affine

end LBDREstimates
