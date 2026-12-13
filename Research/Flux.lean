import Std

/-!
Algebraic ingredients for Transport.md, Lean 4.28.0.
This file treats scalar identities. It does not formalize Lie algebras,
the stochastic model, operator spectra or the diffusion limit.
-/

open Lean.Grind

namespace Flux

variable {R : Type} [CommRing R]

def total (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | j+1 => total j f + f j

/-- The total of the candidate phases c rᵢ is c times the sum of reciprocal rates rᵢ. -/
theorem normalization (n : Nat) (r : Nat → R) (c : R) :
    total n (fun i => c * r i) = c * total n r := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

/-- The cross term on any finite path with constant weighted phase. -/
theorem energy_path (g a b : Nat → R) (c : R) (n : Nat)
    (flow : ∀ i, i < n → g i * b i = c) :
    total n (fun i => g i * (a i)^2) =
      total n (fun i => g i * (a i - b i)^2) +
      c * (2 * total n a - total n b) := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih =>
    have h := ih (fun i hi => flow i (by omega))
    have hb := flow n (by omega)
    simp only [total, h]
    grind

theorem energy_ring (g a b : Nat → R) (c : R) (n : Nat)
    (flow : ∀ i, i < n → g i * b i = c)
    (ha : total n a = 1) (hb : total n b = 1) :
    total n (fun i => g i * (a i)^2) =
      c + total n (fun i => g i * (a i - b i)^2) := by
  rw [energy_path g a b c n flow, ha, hb]
  grind

/-- Scalar component of the zero-current equation on a ring. -/
theorem circulation (g b x : Nat → R) (c : R) (n : Nat)
    (flow : ∀ i, i < n → g i * b i = c) :
    total n (fun i => g i * b i * (x (i+1) - x i)) = c * (x n - x 0) := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih =>
    have h := ih (fun i hi => flow i (by omega))
    rw [total, h, flow n (by omega)]
    grind

theorem closed_current (g b x : Nat → R) (c : R) (n : Nat)
    (flow : ∀ i, i < n → g i * b i = c) (closed : x n = x 0) :
    total n (fun i => g i * b i * (x (i+1) - x i)) = 0 := by
  rw [circulation g b x c n flow, closed]
  grind

/-- Cubic difference identity with the Gaudin denominator cleared. -/
theorem cubic (u v : R) :
    (u-v)^2 * (u-v) = 3*(u^2+v^2)*(u-v) - 2*(u^3-v^3) := by
  grind

/-- The three fractions in the commutator have common denominator
    (u-v)(v-w)(u-w). The variables a,b,c denote the three reciprocals. -/
theorem commuting_coefficient (u v w a b c : R)
    (ha : (u-v)*a = 1) (hb : (v-w)*b = 1) (hc : (u-w)*c = 1) :
    a*b - a*c - c*b = 0 := by
  calc
    _ = a*b*((u-w)*c) - a*c*((v-w)*b) - c*b*((u-v)*a) := by
      rw [hc, hb, ha]
      grind
    _ = 0 := by grind

section Bounds
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem energy_lower (g a b : Nat → R) (c : R) (n : Nat)
    (pos : ∀ i, i < n → 0 ≤ g i)
    (flow : ∀ i, i < n → g i * b i = c)
    (ha : total n a = 1) (hb : total n b = 1) :
    c ≤ total n (fun i => g i * (a i)^2) := by
  have nn : ∀ k, k ≤ n → 0 ≤ total k (fun i => g i * (a i - b i)^2) := by
    intro k
    induction k with
    | zero => intro; rw [total]; grind only
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have term := OrderedRing.mul_nonneg (pos k hk)
        (OrderedRing.sq_nonneg (a := a k - b k))
      rw [total]
      grind only
  have h := nn n (by omega)
  rw [energy_ring g a b c n flow ha hb]
  grind only

end Bounds

#print axioms normalization
#print axioms energy_ring
#print axioms closed_current
#print axioms cubic
#print axioms commuting_coefficient
#print axioms energy_lower

end Flux
