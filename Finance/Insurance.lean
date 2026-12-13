import Std

/-!
# One pays for all: the reduction from a finite pool to pairs

Reference: Shneer, arXiv:2612.09081v1, Section 6.4, Conjecture 1.

This file proves an abstract inequality for iterated independent
averaging operators, given one inequality per prospective pair.
It does not formalize probability measures, the identification with
the loss-payment event, or the Pareto integration. See Insurance.md.
-/

open Lean.Grind

namespace Insurance

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

/-- Larger of two thresholds. -/
def higher (u v : R) := if u ≤ v then v else u

/-- Abstract expectation. For a probability law, use the upper integral
of the function clipped to [0,1]. This agrees with ordinary expectation
on measurable functions with values in [0,1]. -/
structure Average (R : Type) [CommRing R] [LE R] where
  eval : (R → R) → R
  mono : ∀ f g, (∀ y, f y ≤ g y) → eval f ≤ eval g
  fixed : ∀ c, 0 ≤ c → c ≤ 1 → eval (fun _ => c) = c

/-- A nonincreasing survival function with values in [0,1]. -/
structure Tail (R : Type) [CommRing R] [LE R] where
  p : R → R
  bounds : ∀ r, 0 ≤ p r ∧ p r ≤ 1
  anti : ∀ u v, u ≤ v → p v ≤ p u

omit [DecidableLE R] in
private theorem chain {u v w : R} (huv : u ≤ v) (hvw : v ≤ w) : u ≤ w := by
  grind only

/-- Ordered pair condition for a fixed incumbent and a new entrant. -/
def Pair (f : Tail R) (a : Average R) : Prop :=
  ∀ r : R, a.eval (fun y => f.p (higher y (r-y))) ≤ f.p r

/-- M is the maximum already observed, r is the amount still needed
for the sum to exceed the target. The remainder r may be negative. -/
def pool (f : Tail R) : List (Average R) → R → R → R
  | [], M, r => f.p (higher M r)
  | a :: rest, M, r =>
    a.eval (fun y => pool f rest (higher M y) (r-y))

theorem one_step (f : Tail R) (a : Average R) (good : Pair f a) (M r : R) :
    a.eval (fun y => f.p (higher (higher M y) (r-y))) ≤ f.p (higher M r) := by
  by_cases h : M ≤ r
  · rw [show higher M r = r by simp [higher, h]]
    refine chain ?_ (good r)
    refine a.mono _ _ (fun y => f.anti _ _ ?_)
    unfold higher
    grind only
  · have hc := a.fixed _ (f.bounds M).1 (f.bounds M).2
    rw [show higher M r = M by simp [higher, h]]
    refine chain ?_ (show a.eval (fun _ => f.p M) ≤ f.p M by rw [hc]; grind only)
    refine a.mono _ _ (fun y => f.anti _ _ ?_)
    unfold higher
    grind only

/-- Add any finite sequence of entrants, each satisfying the
two-person inequality with the same incumbent. -/
theorem finite_pool (f : Tail R) (xs : List (Average R))
    (good : ∀ a ∈ xs, Pair f a) (M r : R) :
    pool f xs M r ≤ f.p (higher M r) := by
  induction xs generalizing M r with
  | nil => rw [pool]; grind only
  | cons a xs ih =>
    rw [pool]
    refine chain ?_ (one_step f a (good a (by simp)) M r)
    exact a.mono _ _ (fun y => ih (fun b hb => good b (by simp [hb])) _ _)

/-- Pool enlargement never increases the incumbent's tail. Only the
entrants need to satisfy the pair condition with this incumbent. -/
theorem enlargement (f : Tail R) (old entrants : List (Average R))
    (good : ∀ a ∈ entrants, Pair f a) (M r : R) :
    pool f (old ++ entrants) M r ≤ pool f old M r := by
  induction old generalizing M r with
  | nil => exact finite_pool f entrants good M r
  | cons a xs ih =>
    rw [List.cons_append, pool, pool]
    exact a.mono _ _ (fun y => ih _ _)

theorem incumbent (f : Tail R) (xs : List (Average R))
    (good : ∀ a ∈ xs, Pair f a) (x : R) (hx : 0 ≤ x) :
    pool f xs 0 x ≤ f.p x := by
  have h := finite_pool f xs good 0 x
  simpa [higher, hx] using h

omit [DecidableLE R] in
/-- The cleared algebraic comparison b/(1-b) ≤ 1/(a+b)
used after integrating the two Pareto densities. -/
theorem exponent_bound (a b : R) (hb : 0 ≤ b) (ha : 2*a ≤ 1) (hb' : 2*b ≤ 1) :
    b*(a+b) ≤ 1-b := by
  have := OrderedRing.mul_nonneg hb (show 0 ≤ 1-a-b by grind only)
  grind only

#print axioms one_step
#print axioms finite_pool
#print axioms enlargement
#print axioms incumbent
#print axioms exponent_bound

end Insurance
