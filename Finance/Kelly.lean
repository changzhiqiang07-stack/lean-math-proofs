import Std

/-!
Information-gap identities for Kelly.md. Use a k for the k-th mutual
information increment (indices start at one). Variational optimality,
the information chain rule and Pinsker's inequality are inputs from
the written argument. See Markov.lean for the two explicit markets.
-/
open Lean.Grind

namespace KellyGap

variable {R : Type} [CommRing R]

def total (n : Nat) (a : Nat → R) : R :=
  match n with
  | 0 => 0
  | k+1 => total k a + a (k+1)

def index : Nat → R
  | 0 => 0
  | n+1 => index n + 1

def curvature (a : Nat → R) (k : Nat) : R :=
  (index k : R) * (a (k+1) - a k)

/-- Abel summation for consecutive horizons. -/
theorem abel (n : Nat) (a : Nat → R) :
    total n (curvature a) = (index n : R)*a (n+1) - total n a := by
  induction n with
  | zero => simp only [total, index]; grind only
  | succ n ih =>
    rw [total, total, ih]
    unfold curvature
    rw [index]
    grind only

/-- If V and W are optimal expected log wealth over n and n+1 periods,
    respectively, gap is n(n+1) times the difference of per-period values. -/
def gap (n : Nat) (V W : R) := ((index n : R)+1)*V - (index n : R)*W

theorem decompose (n : Nat) (a : Nat → R) (b V W slack : R)
    (short : V = (index n : R)*b - total n a + slack)
    (long : W = ((index n : R)+1)*b - total (n+1) a) :
    gap n V W = ((index n : R)+1)*slack + total n (curvature a) := by
  unfold gap
  rw [short, long, total, abel]
  grind only

/-- Split the curvatures into conditional and unconditional terms.
    With dependent observations this gives a correction of either sign. -/
theorem split (n : Nat) (a c d : Nat → R)
    (identity : ∀ k, 0 < k → k ≤ n → a (k+1) - a k = c k - d k) :
    total n (curvature a) =
      total n (fun k => (index k : R)*c k) - total n (fun k => (index k : R)*d k) := by
  induction n with
  | zero => simp only [total]; grind only
  | succ n ih =>
    have step := ih (fun k hk hk' => identity k hk (by omega))
    rw [total, step, total, total, curvature, identity (n+1) (by omega) (by omega)]
    grind only

section Ordered

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem nat_nonneg (n : Nat) : (0 : R) ≤ (index n : R) := by
  induction n with
  | zero => rw [index]; grind only
  | succ n ih => rw [index]; grind only

theorem first_increment (n : Nat) (a : Nat → R) (hn : 1 ≤ n)
    (mono : ∀ k, 1 ≤ k → k ≤ n → a k ≤ a (k+1)) :
    a 2 - a 1 ≤ total n (curvature a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [total, curvature, index]
      grind only
    | succ m =>
      have prev := ih (by omega) (fun k hk hk' => mono k hk (by omega))
      have hstep := mono (m+1+1) (by omega) (by omega)
      have last := OrderedRing.mul_nonneg (nat_nonneg (R := R) (m+1+1))
        (show 0 ≤ a (m+1+1+1) - a (m+1+1) by grind only)
      rw [total, curvature]
      grind only

theorem lower_bound (n : Nat) (a : Nat → R) (b V W slack : R)
    (short : V = (index n : R)*b - total n a + slack)
    (long : W = ((index n : R)+1)*b - total (n+1) a)
    (hs : 0 ≤ slack) (hn : 1 ≤ n)
    (mono : ∀ k, 1 ≤ k → k ≤ n → a k ≤ a (k+1)) :
    0 ≤ a 2 - a 1 ∧ a 2 - a 1 ≤ gap n V W := by
  rw [decompose n a b V W slack short long]
  have := mono 1 (by omega) hn
  have := first_increment n a hn mono
  have := OrderedRing.mul_nonneg (nat_nonneg (R := R) n) hs
  grind only

end Ordered
#print axioms abel
#print axioms decompose
#print axioms split
#print axioms first_increment
#print axioms lower_bound
end KellyGap
