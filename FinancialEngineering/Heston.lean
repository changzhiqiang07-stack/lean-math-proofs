import Std

/-!
Algebraic steps for Heston.md. Work over an arbitrary linearly ordered
commutative ring, with denominators cleared. The spectral representation,
integration, convergence and stochastic comparison are written arguments.
-/

open Lean.Grind

namespace Heston
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

/-- In the example, r = exp(-1), mean = 1/5 and
    variance = (-1+4*r-r^2)/5. A nonnegative log-concave law
    would require variance ≤ mean^2. -/
theorem example_fails {r mean variance : R} (hl : 1 ≤ 3*r) (hr : r ≤ 1)
    (hm : 5*mean = 1) (hv : 5*variance = -1 + 4*r - r^2) :
    mean^2 < variance := by
  have bound := OrderedRing.mul_nonneg (show 0 ≤ 3*r-1 by grind only)
    (show 0 ≤ 11-3*r by grind only)
  have sq : 25*mean^2 = 1 := by
    rw [show 25*mean^2 = (5*mean)^2 by grind only, hm]
    grind only
  grind only

def index (R : Type) [CommRing R] : Nat → R
  | 0 => 0
  | n+1 => index R n + 1

theorem index_nonneg (n : Nat) : 0 ≤ index R n := by
  induction n with
  | zero => rw [index]; grind only
  | succ k hk => rw [index]; grind only

/-- The symbol a is p+x. Index n starts at zero in this version of
    (n+1) c[n+1] = (2n+a) c[n] - (n+p-1) c[n-1] for n ≥ 1. -/
def Laguerre (p a : R) (c : Nat → R) : Prop :=
  c 0 = 1 ∧ c 1 = a ∧ ∀ n : Nat,
    ((index R n)+2) * c (n+2) =
      (2*(index R n)+2+a)*c (n+1) - ((index R n)+p)*c n

theorem cancel {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  by_cases bad : y < 0
  · have := OrderedRing.mul_neg_of_pos_of_neg hx bad
    grind only
  · grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- A Turán difference at index n+1 has the sign of the sum below. -/
theorem turan_identity {n p a b u v w : R}
    (first : (n+1)*v = (2*n+a)*u - (n+p-1)*b)
    (second : (n+2)*w = (2*n+2+a)*v - (n+p)*u) :
    (n+2)*(v^2-u*w) = (v-u)^2 + (n+p-1)*(u^2-b*v) := by
  have g := congrArg (fun y => y*v) first
  have h := congrArg (fun y => y*u) second
  grind only

/-- Exact all-index criterion. The first Turán inequality already
    forces every subsequent one. Coefficient positivity is unnecessary. -/
theorem turan_iff {p a : R} {c : Nat → R} (hp : 0 < p) (recurrence : Laguerre p a c) :
    (∀ n : Nat, c n * c (n+2) ≤ c (n+1)^2) ↔ 1-p ≤ (a-1)^2 := by
  obtain ⟨c0,c1,recn⟩ := recurrence
  have b := recn 0
  rw [index, c0, c1] at b
  constructor
  · intro h
    have z := h 0
    rw [c0,c1] at z
    grind only
  · intro h n
    induction n with
    | zero => rw [c0,c1]; grind only
    | succ n ih =>
      have hn := index_nonneg (R := R) n
      have step := recn (n+1)
      rw [index] at step
      have eq := turan_identity (n := (index R n)+1) (p := p) (a := a)
        (b := c n) (u := c (n+1)) (v := c (n+2)) (w := c (n+3))
        (by have := recn n; grind only) (by grind only)
      have term := OrderedRing.mul_nonneg (show 0 ≤ (index R n)+1+p-1 by grind only)
        (show 0 ≤ c (n+1)^2-c n*c (n+2) by grind only)
      have sq := OrderedRing.sq_nonneg (a := c (n+2)-c (n+1))
      have claim := cancel (show 0 < (index R n)+1+2 by grind only)
        (y := c (n+2)^2-c (n+1)*c (n+3)) (by grind only)
      exact show c (n+1)*c (n+3) ≤ c (n+2)^2 by grind only

/-- From x ≥ 1-p+sqrt(1-p) to the exact coefficient criterion. -/
theorem block_factor {p x s : R} {c : Nat → R} (hp : 0 < p)
    (hs : 0 ≤ s) (root : s^2 = 1-p) (cut : 1-p+s ≤ x)
    (recurrence : Laguerre p (p+x) c) :
    ∀ n : Nat, c n * c (n+2) ≤ c (n+1)^2 := by
  apply (turan_iff hp recurrence).mpr
  have := OrderedRing.mul_nonneg (show 0 ≤ p+x-1-s by grind only)
    (show 0 ≤ p+x-1+s by grind only)
  grind only

/-- For a positive sequence, the extra factor at the larger argument
    increases along the sequence, while its adjacent ratio decreases.
    The cross term is nonnegative after pairing two indices. -/
theorem paired {a b r s u v : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ord : 0 ≤ (r-s)*(v-u)) :
    0 ≤ a*r*(b*v) + b*s*(a*u) - a*r*u*b - b*s*v*a := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) ord
  grind only

def total (L : List Nat) (f : Nat → R) : R :=
  match L with
  | [] => 0
  | i :: tail => f i + total tail f

/-- Sum all pairings between index i and the remaining indices. -/
theorem row (a r u : Nat → R) (i : Nat) (L : List Nat)
    (ha : ∀ k, 0 ≤ a k)
    (opposite : ∀ j k, 0 ≤ (r j-r k)*(u k-u j)) :
    0 ≤ a i*r i*total L (fun j => a j*u j) +
      total L (fun j => a j*r j)*(a i*u i) -
      a i*r i*u i*total L a - total L (fun j => a j*r j*u j)*a i := by
  induction L with
  | nil => simp only [total]; grind only
  | cons j tail ih =>
    simp only [total]
    have h := paired (ha i) (ha j) (opposite i j)
    grind only

/-- The weighted ratio in (4) cannot increase under a change of
    weights from a to a*u. The conclusion clears the denominators. -/
theorem average (a r u : Nat → R) (L : List Nat)
    (ha : ∀ k, 0 ≤ a k)
    (opposite : ∀ j k, 0 ≤ (r j-r k)*(u k-u j)) :
    total L (fun j => a j*r j*u j) * total L a ≤
    total L (fun j => a j*r j) * total L (fun j => a j*u j) := by
  induction L with
  | nil => simp only [total]; grind only
  | cons i tail ih =>
    have h := row a r u i tail ha opposite
    simp only [total]
    grind only

/-- The uniform spectral comparison. V = v0/(ct), tN is t*N_j^2,
    q = omega_e/omega_j, and x = ell_j/(beta_e-beta_j). -/
theorem uniform_cut {V tN q x m L : R}
    (hv : 0 ≤ V) (hl : 0 ≤ L) (norm : 3 ≤ 2*tN)
    (freq : 1 < q) (bound : q ≤ 2*m)
    (formula : x*(q^2-1) = V*tN) (start : 2*(4*m^2-1)*L ≤ 3*V) :
    L ≤ x := by
  have qdiff := OrderedRing.mul_pos (show 0 < q-1 by grind only)
    (show 0 < q+1 by grind only)
  have limit := OrderedRing.mul_nonneg (show 0 ≤ 2*m-q by grind only)
    (show 0 ≤ 2*m+q by grind only)
  have h₁ := OrderedRing.mul_nonneg hl (show 0 ≤ 4*m^2-q^2 by grind only)
  have h₂ := OrderedRing.mul_nonneg hv (show 0 ≤ 2*tN-3 by grind only)
  have h₃ := cancel (show 0 < q^2-1 by grind only) (y := x-L) (by grind only)
  grind only

#print axioms index_nonneg
#print axioms cancel
#print axioms paired
#print axioms row
#print axioms average
#print axioms uniform_cut
#print axioms example_fails
#print axioms turan_identity
#print axioms turan_iff
#print axioms block_factor

end Heston
