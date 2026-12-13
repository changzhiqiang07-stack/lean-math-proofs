import Std

/-!
Algebraic certificates for CIRMean.md and CIRUniform.md.
All fractions are cleared. The transform, probabilistic interpretation,
uniform asymptotics, continuity and convex-order applications are written
arguments. No claim of formal verification of those steps is made.
-/

open Lean.Grind

namespace CIRMean

section Algebra
variable {R : Type} [CommRing R]

/-- The pointwise identity behind the nonnegative Jensen remainder.
    After division by p+k and averaging, the linear part has mean p+m. -/
theorem square_remainder (p k m : R) :
    (p + m)^2 = (p + k)*(p + 2*m - k) + (k - m)^2 := by
  grind only

/-- D = C + h*S. This checks the numerator of the centered and rescaled
    multiplier in Section 1 of CIRUniform, after multiplication by D^2. -/
theorem compact_multiplier {p v h S C B : R}
    (hb : B*(C + h*S)^2 = p*S*(C + h*S) + v) :
    ((1+h)^2 * B - p*(1+h))*(C + h*S)^2 =
      p*(S - C)*(1+h)*(C + h*S) + v*(1+h)^2 := by
  have step := congrArg (fun t => (1+h)^2 * t) hb
  grind only

/-- Z^2 = 1+w, with w = i*sqrt(x)*y. This checks the quadratic phase
    in Section 4 of CIRUniform after clearing 4*x*(1+Z)^2. -/
theorem saddle_phase {Z w x y : R} (root : Z^2 = 1+w)
    (axis : w^2 = -(x*y^2)) (A : R) :
    (1+Z)^2 * (A^2 * (Z^2 - 2*Z) + A^2) = -(A^2*x*y^2) := by
  have eq : (1+Z)^2 * (A^2 * (Z^2 - 2*Z) + A^2) =
      A^2 * (Z^2 - 1)^2 := by grind only
  rw [eq, root]
  grind only

/-- Set a = z0+h, c = z0*Z+h and d = c+(z0*Z-h)*E.
    The numerator of B is p*(1-E)*d + 4*v*z0^2*Z^2*E, over d^2.
    Multiply the identity for B - p/a in Section 4 of CIRUniform by
    c*a*d^2. The three terms on the right correspond to those of R. -/
theorem saddle_multiplier (p v h z0 Z E : R) :
    let a := z0 + h
    let c := z0*Z + h
    let d := c + (z0*Z - h)*E
    c*(a*(p*(1-E)*d + 4*v*z0^2*Z^2*E) - p*d^2) =
      -p*z0*(Z-1)*d^2 - 2*p*z0*Z*E*a*d + 4*v*z0^2*Z^2*E*c*a := by
  dsimp
  grind only
end Algebra

section Order
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

/-- For the first mode put z = ell*x, m = E K, V = Var K and
    J = E[(K-m)^2/(p+K)]. The two moment identities are hypotheses. -/
theorem variance_bound {z p m V J : R}
    (hp : 0 < p) (hm : 0 ≤ m) (hz : 0 ≤ z) (hj : 0 ≤ J)
    (moment : V + m*(p+m-1) = z)
    (remainder : (p+m)^2 * m = z*(p+m+J)) : V ≤ m := by
  have h := congrArg (fun s => s*(p+m)) moment
  have eq : (p+m)*(m-V) = z*J := by grind only
  have nonneg := OrderedRing.mul_nonneg hz hj
  by_cases bad : m < V
  · have negative := OrderedRing.mul_neg_of_pos_of_neg
      (show 0 < p+m by grind only) (show m-V < 0 by grind only)
    grind only
  · grind only
end Order

#print axioms square_remainder
#print axioms compact_multiplier
#print axioms saddle_phase
#print axioms saddle_multiplier
#print axioms variance_bound

end CIRMean
