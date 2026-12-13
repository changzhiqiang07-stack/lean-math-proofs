import Std

/-!
# Two fixed markets with a dependent binary return process

Algebraic certificates for Markov.md. All denominators are cleared.
L is any function with the two specified bounds of the natural logarithm.
The interpretation of L as the real logarithm and the probabilistic
interpretation of the four joint masses are in the written proof.
-/

open Lean.Grind

namespace KellyMarkov

variable {F : Type} [CommRing F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F]

/-- The two bounds ln z ≤ z−1 and z ln z ≥ z−1 for z>0. -/
structure LogBounds (L : F → F) : Prop where
  upper : ∀ z, 0 < z → L z ≤ z-1
  lower : ∀ z, 0 < z → z-1 ≤ z * L z

variable {L : F → F}

theorem quadratic (hL : LogBounds L) (x : F) (hx : -1 ≤ 4*x) :
    3*x - 4*x^2 ≤ 3*L (1+x) := by
  have hpos : 0 < 1+x := by grind only
  have h := hL.lower (1+x) hpos
  have hrem := OrderedRing.mul_nonneg (show 0 ≤ 1+4*x by grind only)
    (OrderedRing.sq_nonneg (a := x))
  by_cases bad : 3*L (1+x) < 3*x-4*x^2
  · have := OrderedRing.mul_neg_of_pos_of_neg hpos
      (show 3*L (1+x) - (3*x-4*x^2) < 0 by grind only)
    grind only
  · grind only

/-- v is half the cash fraction. This is twice the one-period
    expected log gain relative to the pure risky position. -/
def first (L : F → F) (v : F) := L (1+v) + L (1-v)

theorem one_period (hL : LogBounds L) (v : F) (h₀ : 0 ≤ v) (h₁ : 2*v ≤ 1) :
    first L v ≤ 0 ∧ first L 0 = 0 := by
  have hplus := hL.upper (1+v) (by grind only)
  have hminus := hL.upper (1-v) (by grind only)
  have hu := hL.upper 1 (by grind only)
  have hl := hL.lower 1 (by grind only)
  unfold first
  grind only

/-- u is one quarter of the cash fraction. This is eight times the
    two-period *per-period* log gain over the pure risky position.
    The two mixed paths have the same payoff. -/
def second (L : F → F) (r u : F) :=
  (1+r)*(L (1+5*u) + L (1 + (-3*u))) + 2*(1-r)*L (1 + (-u))

theorem two_period (hL : LogBounds L) (r u : F)
    (hr : 0 < r) (hr' : r < 1) (hu : 64*u = r) :
    0 < 4*u ∧ 4*u < 1 ∧ 39*r^2 ≤ 1024*second L r u := by
  subst r
  have ha := quadratic hL (5*u) (by grind only)
  have hb := quadratic hL (-3*u) (by grind only)
  have hc := quadratic hL (-u) (by grind only)
  have hplus := OrderedRing.mul_le_mul_of_nonneg_left
    (show 6*u - 136*u^2 ≤ 3*(L (1+5*u) + L (1 + (-3*u))) by grind only)
    (show 0 ≤ 1+64*u by grind only)
  have hminus := OrderedRing.mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 2*(1-64*u) by grind only)
  have hs := OrderedRing.sq_nonneg (a := u)
  have hrem := OrderedRing.mul_nonneg (show 0 ≤ 1-64*u by grind only) hs
  unfold second
  grind only

/-- A strict two-period improvement over *every* admissible
    one-period cash fraction, in the same normalization as above. -/
theorem strict_reversal (hL : LogBounds L) (r u v : F)
    (hr : 0 < r) (hr' : r < 1) (hu : 64*u = r)
    (hv : 0 ≤ v) (hv' : 2*v ≤ 1) :
    4*first L v < second L r u := by
  have h1 := (one_period hL v hv hv').1
  have h2 := (two_period hL r u hr hr' hu).2.2
  have hp := OrderedRing.mul_pos hr hr
  grind only

/-- For 0 ≤ r ≤ 1/4 the three weights (1−4r, 2r, 2r) form a portfolio. -/
theorem feasible (r : F) (hr : 0 ≤ r) (hr' : 4*r ≤ 1) :
    0 ≤ 1-4*r ∧ 0 ≤ 2*r ∧ (1-4*r)+2*r+2*r = 1 := by
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Wealth times four. For signs s,t equal to ±1, the risky
    one-period gross returns are (2+s)/2 and (2−s)/2. -/
theorem density_identity (r s t : F) :
    4*(1-4*r) + 2*r*(2+s)*(2+t) + 2*r*(2-s)*(2-t) =
      4*(1 + r*s*t) := by
  grind only

#print axioms one_period
#print axioms two_period
#print axioms strict_reversal
#print axioms feasible
#print axioms density_identity

end KellyMarkov
