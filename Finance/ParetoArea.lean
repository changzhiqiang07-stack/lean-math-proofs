import Std

/-!
Two-agent Pareto(1/2) comparison via lower rectangles.
In normalized inverse-square-root coordinates the event lies under a
curve h(q). On 0 ≤ q ≤ √2 the height is q. Above √2 it is q/√(q²-1).
This file needs no logarithms, square roots or analytic library.
An exact area is specified by the least-upper-bound property of the
lower sums on partitions refined at √2. See Mixtures.md for the measure
interpretation, strict pool comparison, and the random-scale extension.
-/

open Lean.Grind

namespace ParetoArea
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

theorem cancel {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  by_cases hneg : y < 0
  · have := OrderedRing.mul_neg_of_pos_of_neg hx hneg
    grind only
  · grind only

theorem sq_mono {a b : R} (ha : 0 ≤ a) (hb : a ≤ b) : a^2 ≤ b^2 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind only)
    (show 0 ≤ b+a by grind only)
  grind only

theorem sq_reflect {a b : R} (hb : 0 ≤ b) (h : a^2 ≤ b^2) :
    a ≤ b := by
  by_cases ht : b < a
  · have := OrderedRing.mul_pos (show 0 < a-b by grind only)
      (show 0 < a+b by grind only)
    grind only
  · grind only

/-- v is the value of the piecewise primitive at q. -/
def Graph (q v : R) : Prop :=
  0 ≤ q ∧ 0 ≤ v ∧ ((q^2 ≤ 2 ∧ 2*v = q^2) ∨ (2 ≤ q^2 ∧ v^2 = q^2-1))

theorem strict_cap {q v : R} (hq : 0 < q) (g : Graph q v) : v < q := by
  obtain ⟨_,hv,low|high⟩ := g
  · by_cases h : v < q
    · exact h
    · have hq1 : q ≤ 1 := by grind only
      have := OrderedRing.mul_nonneg (show 0 ≤ q by grind only)
        (show 0 ≤ 1-q by grind only)
      grind only
  · by_cases h : v < q
    · exact h
    · have := sq_mono (show 0 ≤ q by grind only) (show q ≤ v by grind only)
      grind only

/-- On a low interval a lower rectangle's height z is at most l. -/
theorem low_step {l r u v z : R} (hl : 2*u = l^2) (hr : 2*v = r^2)
    (ord : l ≤ r) (height : z ≤ l) : z*(r-l) ≤ v-u := by
  have := OrderedRing.mul_nonneg (show 0 ≤ r-l by grind only)
    (show 0 ≤ r+l-2*z by grind only)
  grind only

/-- On a high interval, z is at most the right endpoint height r/v. -/
theorem high_step {l r u v z : R} (hl : u^2 = l^2-1) (hr : v^2 = r^2-1)
    (hl0 : 0 ≤ l) (ord : l ≤ r) (hv : 0 < v)
    (height : z*v ≤ r) : z*(r-l) ≤ v-u := by
  have nonneg : 0 ≤ r*l-1 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ r-l by grind only) hl0
    have := OrderedRing.sq_nonneg (a := u)
    grind only
  have sq : (v*u)^2 ≤ (r*l-1)^2 := by
    rw [show (v*u)^2 = v^2*u^2 by grind only, hr, hl]
    have := OrderedRing.sq_nonneg (a := r-l)
    grind only
  have cross := sq_reflect nonneg sq
  have step := OrderedRing.mul_nonneg (show 0 ≤ r-l by grind only)
    (show 0 ≤ r-z*v by grind only)
  have h := cancel hv (show 0 ≤ v * ((v-u)-z*(r-l)) by grind only)
  grind only

/-- Refined lower sums. Each interval is in one branch of the graph.
    P caps the available width of the incumbent's coordinate. -/
inductive Lower (P : R) : R → R → R → Prop where
  | start : Lower P 0 0 0
  | lo {l u area r v z : R} (prev : Lower P l u area)
      (ord : l ≤ r) (branch : r^2 ≤ 2) (left : 2*u = l^2) (right : 2*v = r^2)
      (height : z ≤ l) (bottom : 0 ≤ z) (cap : z ≤ P) :
      Lower P r v (area + z*(r-l))
  | hi {l u area r v z : R} (prev : Lower P l u area)
      (ord : l ≤ r) (branch : 2 ≤ l^2)
      (left : u^2 = l^2-1) (right : v^2 = r^2-1) (pos : 0 < v)
      (height : z*v ≤ r) (bottom : 0 ≤ z) (cap : z ≤ P) :
      Lower P r v (area + z*(r-l))

theorem lower_bound {P q v area : R} (tiles : Lower P q v area) :
    Graph q v ∧ area ≤ v := by
  induction tiles with
  | start => unfold Graph; grind only
  | @lo l u area r v z prev ord branch left right height bottom cap ih =>
    have h := low_step left right ord height
    obtain ⟨⟨_,_,_⟩,_⟩ := ih
    have := OrderedRing.sq_nonneg (a := r)
    unfold Graph
    grind only
  | @hi l u area r v z prev ord branch left right pos height bottom cap ih =>
    obtain ⟨⟨hl,_,_⟩,_⟩ := ih
    have h := high_step left right hl ord pos height
    have := sq_mono hl ord
    unfold Graph
    grind only

/-- Normalized probability p has area p*P*Q, the supremum of lower
    rectangle areas. The primitive at Q is denoted by v. -/
def FromArea (P Q v p : R) : Prop :=
  (∀ A, Lower P Q v A → A ≤ p*P*Q) ∧
  (∀ B, (∀ A, Lower P Q v A → A ≤ B) → p*P*Q ≤ B)

/-- For x ≥ the incumbent's scale, P = √(x/a) and tail = 1/P.
    The tail of the bill is at most v/(P Q), strictly below tail. -/
theorem pair_bound (P Q v p tail : R) (hp : 0 < P) (hq : 0 < Q)
    (endpt : Graph Q v) (size : FromArea P Q v p) (ht : tail * P = 1) :
    p*P*Q ≤ v ∧ p < tail := by
  have bound := size.2 v (fun _ tiles => (lower_bound tiles).2)
  have strict := strict_cap hq endpt
  refine ⟨bound, ?_⟩
  by_cases h : p < tail
  · exact h
  · have h1 := OrderedRing.mul_nonneg (show 0 ≤ p-tail by grind only)
      (show 0 ≤ P by grind only)
    have h2 := OrderedRing.mul_nonneg (show 0 ≤ p*P-1 by grind only)
      (show 0 ≤ Q by grind only)
    grind only

#print axioms low_step
#print axioms high_step
#print axioms lower_bound
#print axioms strict_cap
#print axioms pair_bound
end ParetoArea
