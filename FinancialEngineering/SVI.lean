import Std

/-!
A quantitative lower bound for the SVI Fukasawa threshold.
See SVI.md for the normalization and the financial interpretation.

We work over an ordered field. A point is represented by homogeneous
coordinates d > 0, x = d*l and y = d*sqrt(1+l^2). This removes divisions
and the square root from the two derivative inequalities.
-/

open Lean.Grind

namespace SVI
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

/-- The two Fukasawa inequalities at all points in homogeneous coordinates. -/
def Pass (b p a m : R) : Prop :=
  ∀ d x y : R, 0 < d → 0 < y → y^2 = d^2 + x^2 →
    let w := d*a + b*(p*x + y)
    0 < w ∧
    b*(p*y + x)*(2*(x + d*m) + w) < 4*y*w ∧
    b*(p*y + x)*(2*(x + d*m) - w) < 4*y*w

/-- F is the greatest lower bound over normalized intercepts
    for which some horizontal translation works. -/
def Threshold (b p F : R) : Prop :=
  (∀ a m : R, Pass b p a m → F ≤ a) ∧
  ∀ u : R, (∀ a m : R, Pass b p a m → u ≤ a) → u ≤ F

/-- Standard SVI parameter assumptions and the normalized curvature B. -/
structure Shape (b p h B : R) : Prop where
  slope : 0 < b
  left : -1 < p
  right : p < 1
  leftWing : b*(1-p) ≤ 2
  rightWing : b*(1+p) ≤ 2
  root : h^2 = 1-p^2
  pos : 0 < h
  scale : B = b*h^2

theorem scale_bounds {b p h B : R} (s : Shape b p h B) : 0 < B ∧ B ≤ 2 := by
  have hb := s.slope
  have hl := s.leftWing
  have hr := s.rightWing
  have hp := OrderedRing.mul_pos hb (OrderedRing.mul_pos s.pos s.pos)
  have hn := OrderedRing.mul_nonneg (show 0 ≤ b by grind only)
    (OrderedRing.sq_nonneg (a := p))
  rw [s.scale]
  constructor
  · grind only
  · rw [s.root]
    grind only

theorem constants {B : R} (lo : 0 < B) (hi : B ≤ 2) :
    0 < 64-9*B^2 ∧ 0 < 64-3*B^2 ∧ 48*B < 64+9*B^2 ∧ 0 < 54*B^5 := by
  have u := OrderedRing.mul_nonneg (show 0 ≤ 2-B by grind only)
    (show 0 ≤ 2+B by grind only)
  have v := OrderedRing.mul_pos (show 0 < 8-3*B by grind only)
    (show 0 < 8-3*B by grind only)
  have p2 := OrderedRing.mul_pos lo lo
  have p5 := OrderedRing.mul_pos lo (OrderedRing.mul_pos p2 p2)
  grind only

/-- The two sample points are obtained by using S and -S. -/
theorem sample {b p h B C D S : R} (s : Shape b p h B)
    (curve : C^2 = D^2 + S^2) (cs : S < C) (cn : -S < C) (a : R) :
    let x := S-p*C
    let y := C-p*S
    0 < y ∧ y^2 = (h*D)^2 + x^2 ∧
    h*D*a + b*(p*x + y) = h*D*a + B*C ∧
    b*(p*y+x) = B*S := by
  dsimp
  have hp := s.left
  have hq := s.right
  have h1 := OrderedRing.mul_pos (show 0 < C-S by grind only)
    (show 0 < 1+p by grind only)
  have h2 := OrderedRing.mul_pos (show 0 < C+S by grind only)
    (show 0 < 1-p by grind only)
  refine ⟨by grind only, ?_, ?_, ?_⟩
  · rw [show (h*D)^2 = h^2*D^2 by grind only, s.root,
        show D^2 = C^2-S^2 by grind only]
    grind only
  · rw [s.scale, s.root]
    grind only
  · rw [s.scale, s.root]
    grind only

/-- Summing the two derivative inequalities eliminates the shift m. -/
theorem two_points {b p h B C D S a m : R} (s : Shape b p h B)
    (test : Pass b p a m) (curve : C^2 = D^2 + S^2)
    (cs : S < C) (cn : -S < C) (hd : 0 < D) :
    2*B*S^2 < (4*C-B*S)*(h*D*a+B*C) := by
  have dpos := OrderedRing.mul_pos s.pos hd
  obtain ⟨yp,eqp,wp,rp⟩ := sample s curve cs cn a
  have curve' : C^2 = D^2 + (-S)^2 := by grind only
  obtain ⟨yn,eqn,wn,rn⟩ := sample s curve' cn (by grind only) a
  have right := (test _ _ _ dpos yp eqp).2.1
  have left := (test _ _ _ dpos yn eqn).2.2
  rw [wp,rp] at right
  rw [wn,rn] at left
  grind only

/-- Take t=3B/8 in the rational parametrization of the hyperbola. -/
theorem gap {b p h B a m : R} (s : Shape b p h B) (test : Pass b p a m) :
    54*B^5 < h*(64-9*B^2)*(64-3*B^2)*(a+b*h) := by
  obtain ⟨lo,hi⟩ := scale_bounds s
  obtain ⟨hd,_,cs,_⟩ := constants lo hi
  have curve : (64+9*B^2)^2 = (64-9*B^2)^2 + (48*B)^2 := by grind only
  have bound := two_points s test curve cs (by grind only) hd
  have split : h*(64-9*B^2)*(64-3*B^2)*(a+b*h) =
      (64-3*B^2)*(h*(64-9*B^2)*a+B*(64-9*B^2)) := by
    rw [s.scale]
    grind only
  rw [split]
  grind only

theorem lower_bound {b p h B F : R} (s : Shape b p h B) (glb : Threshold b p F) :
    54*B^5 ≤ h*(64-9*B^2)*(64-3*B^2)*(F+b*h) := by
  obtain ⟨lo,hi⟩ := scale_bounds s
  obtain ⟨hd,he,_,_⟩ := constants lo hi
  let c := h*(64-9*B^2)*(64-3*B^2)
  have hc : 0 < c := OrderedRing.mul_pos (OrderedRing.mul_pos s.pos hd) he
  let u := 54*B^5 * c⁻¹ - b*h
  have eq : c*(u+b*h) = 54*B^5 := by
    have h1 : c*(u+b*h) = 54*B^5*(c*c⁻¹) := by unfold u; grind only
    rw [h1, Field.mul_inv_cancel (show c ≠ 0 by grind only)]
    grind only
  have le : u ≤ F := by
    apply glb.2
    intro a m test
    have bound : 54*B^5 < c*(a+b*h) := gap s test
    by_cases neg : a < u
    · have := OrderedRing.mul_pos hc (show 0 < u-a by grind only)
      grind only
    · grind only
  have step := OrderedRing.mul_nonneg (show 0 ≤ c by grind only)
    (show 0 ≤ F-u by grind only)
  change 54*B^5 ≤ c*(F+b*h)
  grind only

/-- Strict separation asked for in Remark 5.8. -/
theorem strict_threshold {b p h B F : R} (s : Shape b p h B)
    (glb : Threshold b p F) : -(b*h) < F := by
  obtain ⟨lo,hi⟩ := scale_bounds s
  obtain ⟨hd,he,_,pos⟩ := constants lo hi
  have den := OrderedRing.mul_pos (OrderedRing.mul_pos s.pos hd) he
  have bound := lower_bound s glb
  by_cases neg : F ≤ -(b*h)
  · have := OrderedRing.mul_nonneg
      (show 0 ≤ h*(64-9*B^2)*(64-3*B^2) by grind only)
      (show 0 ≤ -(F+b*h) by grind only)
    grind only
  · grind only

#print axioms scale_bounds
#print axioms constants
#print axioms sample
#print axioms two_points
#print axioms gap
#print axioms lower_bound
#print axioms strict_threshold
end SVI