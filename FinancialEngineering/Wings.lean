import Std

/-!
Algebraic certificates for strict and saturated SVI wings.

The dot in Wings.md denotes differentiation with respect to log N.
Here dp and dq stand for those derivatives of p and q. The derivative
identities are explicit hypotheses. This file works in an ordered ring
after clearing positive denominators, without an analysis library.
-/

open Lean.Grind

namespace SVIWing
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

private theorem cancel_pos {x y : R} (hx : 0 < x) (h : 0 < x*y) : 0 < y := by
  by_cases hle : y ≤ 0
  · have := OrderedRing.mul_nonneg (show 0 ≤ x by grind only)
      (show 0 ≤ -y by grind only)
    grind only
  · grind only

/-- First case of (1), under the geometric lower bound on p. -/
theorem geometric_small {p d2 B D w : R} (hd : 0 < d2) (hD : D ≤ 1)
    (hB : B^2 < p*d2) (hw : w*d2 = 2*B*D) : w*B < 2*p := by
  have hs := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := B))
    (show 0 ≤ 1-D by grind only)
  have hid : w*d2*B = 2*B*D*B := by rw [hw]
  have hp := cancel_pos hd (show 0 < d2*(2*p-w*B) by grind only)
  grind only

/-- Second case of (1). -/
theorem geometric_large {p B w : R} (hp : 1 ≤ p) (hw : w < 1)
    (hB : 0 < B) (hu : B < 1+p) : w*B < 2*p := by
  have := OrderedRing.mul_pos (show 0 < 1-w by grind only) hB
  grind only

theorem growth {p g w q : R} (hg : 0 < g) (hw : 0 < w) (hp : 0 < p)
    (hq : 2*g*q = g*w+3*w*p) : w < 2*q := by
  have := OrderedRing.mul_pos hw hp
  have := cancel_pos hg (show 0 < g*(2*q-w) by grind only)
  grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Four times g squared times C, substituting the equations for q and dq. -/
theorem remainder_identity {g w p B q dp dq : R}
    (hg : g = 1-w) (hq : 2*g*q = g*w+3*w*p)
    (hdp : 2*dp = g^2-2*w*p-p^2+2*w*B)
    (hdq : 2*g*dq = -g^2*q+3*w*dp-3*p*q) :
    2*g^2*(4*q-w*(1+q)-2*dq) =
      (g*w)^2 + 6*g*w*p + 3*w*(4-w)*p^2 + 6*g*w*(2*p-w*B) := by
  calc
    _ = (g*(4-w)+g^2+3*p)*(2*g*q)-2*w*g^2-3*w*g*(2*dp) := by
      have hh := congrArg (fun t => 2*g*t) hdq
      grind only
    _ = _ := by
      rw [hq, hdp, hg]
      grind only

/-- Strict positivity of the remainder in (4). -/
theorem remainder_pos {g w p B q dp dq : R}
    (hg : g = 1-w) (h0 : 0 < w) (h1 : w < 1) (hp : 0 < p) (hB : w*B < 2*p)
    (hq : 2*g*q = g*w+3*w*p)
    (hdp : 2*dp = g^2-2*w*p-p^2+2*w*B)
    (hdq : 2*g*dq = -g^2*q+3*w*dp-3*p*q) :
    0 < 4*q-w*(1+q)-2*dq := by
  have hg0 : 0 < g := by grind only
  have hgw := OrderedRing.mul_pos hg0 h0
  have hs := OrderedRing.sq_nonneg (a := g*w)
  have hmid := OrderedRing.mul_pos hgw hp
  have hw4 := OrderedRing.mul_pos h0 (show 0 < 4-w by grind only)
  have ht := OrderedRing.mul_nonneg (show 0 ≤ w*(4-w) by grind only)
    (OrderedRing.sq_nonneg (a := p))
  have he := OrderedRing.mul_pos hgw (show 0 < 2*p-w*B by grind only)
  have hgg := OrderedRing.mul_pos hg0 hg0
  apply cancel_pos (show 0 < 2*g^2 by grind only)
  rw [remainder_identity hg hq hdp hdq]
  grind only

/-- Twice the derivative of H divided by x after imposing H = 0. -/
def crossing (q w h dq : R) : R :=
  (1+q+(1-q)*h)*(2*q-w)-2*(1-h)*dq-(1+q-(1-q)*h)*(q-1)*(1-h)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem crossing_identity (q w h dq : R) :
    crossing q w h dq =
      (1-h)*(4*q-w*(1+q)-2*dq) + ((1-h)*(1-q))^2 + 2*h*(2*q-w) := by
  unfold crossing
  grind only

theorem crossing_pos {q w h dq : R} (h0 : 0 < h) (h1 : h < 1)
    (hC : 0 < 4*q-w*(1+q)-2*dq) (hq : w < 2*q) :
    0 < crossing q w h dq := by
  rw [crossing_identity]
  have := OrderedRing.mul_pos (show 0 < 1-h by grind only) hC
  have := OrderedRing.sq_nonneg (a := (1-h)*(1-q))
  have := OrderedRing.mul_pos h0 (show 0 < 2*q-w by grind only)
  grind only

/-- The sign of x*H for a saturated slope. -/
theorem saturated {j x q : R} (hj : j < 1) (hx : 1 < x) (hq : 0 < q) :
    2*j*x-(1+q)*x^2-(1-q) < 0 := by
  have := OrderedRing.mul_pos (show 0 < 1-j by grind only) (show 0 < x by grind only)
  have := OrderedRing.sq_nonneg (a := x-1)
  have h := OrderedRing.mul_pos (show 0 < x-1 by grind only) (show 0 < x+1 by grind only)
  have := OrderedRing.mul_pos hq (show 0 < x^2-1 by grind only)
  grind only

#print axioms geometric_small
#print axioms geometric_large
#print axioms growth
#print axioms remainder_identity
#print axioms remainder_pos
#print axioms crossing_identity
#print axioms crossing_pos
#print axioms saturated
end SVIWing
