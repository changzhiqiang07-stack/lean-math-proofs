import Std

/-!
Algebraic certificates for AMM.md, checked with Lean 4.28.0 and Std.
Two equal groups and three asset ratios already exhibit the obstruction.
The scalar bounds below start after projecting the mean shift onto its
unit direction. Measure theory, norm geometry and topology are in AMM.md.
-/

open Lean.Grind

namespace AMM

section Pairs
variable {R : Type} [CommRing R]

/-- F, G, K take two bloc reports for pairs (1,2), (2,3), (1,3).
    In the cocycle, set the second pair's report to zero, and vice versa.
    Equal-size bloc exchange and unanimity then force the midpoint. -/
theorem midpoint (F G K : R → R → R)
    (cocycle : ∀ x y u v, F x y + G u v = K (x + u) (y + v))
    (f0 : F 0 0 = 0) (g0 : G 0 0 = 0)
    (symm : ∀ x y, K x y = K y x) (diag : ∀ x, K x x = x)
    (x y : R) : 2 * K x y = x + y := by
  have h1 := cocycle x y 0 0
  have h2 := cocycle 0 0 y x
  have h3 := cocycle x y y x
  rw [g0, Semiring.add_zero, Semiring.add_zero, Semiring.add_zero] at h1
  have left0 : ∀ a : R, 0 + a = a := by intro; grind only
  rw [f0, left0, left0, left0] at h2
  rw [Semiring.add_comm y x, diag, h1, h2, ← symm x y] at h3
  grind only

/-- A homogeneous population share t has ideal point (2t-1)B.
    Outsiders choose -B. Reporting B moves the mean to the ideal point. -/
theorem distance_witness (t B : R) :
    let x := (2*t-1)*B
    let a := t*x + (1-t)*(-B)
    let b := t*B + (1-t)*(-B)
    b = x ∧ x - a = 2*t*(1-t)*B := by
  dsimp
  grind only

/-- For squared distance the maximizing ideal point x satisfies
    (2-t)x=tB. The displayed difference is the actual squared gain. -/
theorem square_witness (t B x : R) (hx : (2-t)*x = t*B) :
    let a := t*x + (1-t)*(-B)
    let b := t*B + (1-t)*(-B)
    (2-t)*((x-a)^2 - (x-b)^2) = 4*t*(1-t)^2*B^2 := by
  dsimp
  grind

/-- A symmetric form annihilating the radius and nonpositive on
    tangent vectors is nonpositive in all directions whenever tangent
    projection along the radius exists. -/
theorem tangent_form {V : Type} [SMul R V] [Sub V] [LE R]
    (H : V → V → R) (r : V) (tangent : V → Prop)
    (symm : ∀ v w, H v w = H w v)
    (linear : ∀ v w a, H (v-a • r) w = H v w - a * H r w)
    (radial : ∀ w, H r w = 0)
    (projection : ∀ v, ∃ a : R, tangent (v-a • r))
    (restricted : ∀ w, tangent w → H w w ≤ 0) (v : V) : H v v ≤ 0 := by
  obtain ⟨a, ha⟩ := projection v
  have eq : ∀ w, H (v-a • r) w = H v w := by
    intro w
    rw [linear, radial]
    grind only
  have h := restricted _ ha
  rw [eq, symm v _, eq] at h
  exact h

end Pairs

section Bounds
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

/-- For a guaranteed distance gain g we have g ≤ h (mean displacement)
    and g ≤ (1-t)(x-z) (mean true projection relative to the initial output).
    x, y, z are coalition truth, coalition report, and outsider projections. -/
theorem distance_bound (t B g h x y z : R)
    (ht : 0 < t) (ht' : t < 1) (hy : y ≤ B) (hz : -B ≤ z)
    (move : h = t*(y-x)) (speed : g ≤ h) (projection : g ≤ (1-t)*(x-z)) :
    g ≤ 2*t*(1-t)*B := by
  have tn : 0 ≤ t := by grind only
  have on : 0 ≤ 1-t := by grind only
  have h1 := OrderedRing.mul_nonneg tn
    (show 0 ≤ (1-t)*(x-z)-g by grind only)
  have h2 := OrderedRing.mul_nonneg on (show 0 ≤ t*(y-x)-g by grind only)
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg tn on)
    (show 0 ≤ 2*B-y+z by grind only)
  grind only

/-- Upper bound for the mean squared gain. No positivity of the gain
    itself is required. -/
theorem square_bound (t B g h x y z : R)
    (ht : 0 < t) (ht' : t < 1) (hy : y ≤ B) (hz : -B ≤ z) (hh : 0 ≤ h)
    (move : h = t*(y-x)) (avg : g ≤ 2*h*(1-t)*(x-z)-h^2) :
    (2-t)*g ≤ 4*t*(1-t)^2*B^2 := by
  have tn : 0 ≤ t := by grind only
  have on : 0 ≤ 1-t := by grind only
  have h1 := OrderedRing.mul_nonneg tn
    (show 0 ≤ 2*h*(1-t)*(x-z)-h^2-g by grind only)
  have h2 := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg on hh)
    (show 0 ≤ t*(2*B-y+z) by
      exact OrderedRing.mul_nonneg tn (by grind only))
  have aux : t*g ≤ 4*t*(1-t)*B*h-(2-t)*h^2 := by
    have h3 : h^2 = h*t*(y-x) := by rw [move]; grind only
    have h4 : t*h^2 = t*h*t*(y-x) := by rw [move]; grind only
    grind only
  have step := OrderedRing.mul_nonneg (show 0 ≤ 2-t by grind only)
    (show 0 ≤ 4*t*(1-t)*B*h-(2-t)*h^2-t*g by grind only)
  have sq := OrderedRing.sq_nonneg (a := (2-t)*h - 2*t*(1-t)*B)
  by_cases bad : 4*t*(1-t)^2*B^2-(2-t)*g < 0
  · have := OrderedRing.mul_neg_of_pos_of_neg ht bad
    grind only
  · grind only
end Bounds

#print axioms midpoint
#print axioms distance_witness
#print axioms square_witness
#print axioms tangent_form
#print axioms distance_bound
#print axioms square_bound

end AMM
