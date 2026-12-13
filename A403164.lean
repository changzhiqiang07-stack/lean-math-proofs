import Std

/-!
# Structural restrictions and final algebra for OEIS A403164

The full combinatorial argument is in A403164.md. The first section rules
out longer increasing cycles and three distinct increasing 3-cycles.
The second section checks how the three generating functions combine.
The counting bijections between those steps are not formalized.
-/

namespace A403164

/- Use labels 0,...,n-1. No assumption on values outside this interval. -/
def Avoids123 (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j k, i < j → j < k → k < n → f i < f j → f j < f k → False

def Cycle3 (n : Nat) (f : Nat → Nat) (a b c : Nat) : Prop :=
  a < b ∧ b < c ∧ c < n ∧ f a = b ∧ f b = c ∧ f c = a

section Cycles
variable {n : Nat} {f : Nat → Nat}
variable {a b c d e g u v w : Nat}

/-- The first three arrows of any longer increasing cycle suffice. -/
theorem no_long_cycle (avoid : Avoids123 n f) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < n) (ha : f a = b) (hb : f b = c) (hc : f c = d) :
    False :=
  avoid a b c hab hbc (by omega) (by omega) (by omega)

/-- Two increasing 3-cycles with distinct minima must interleave this way. -/
theorem interleave (avoid : Avoids123 n f)
    (h1 : Cycle3 n f a b c) (h2 : Cycle3 n f d e g) (had : a < d) :
    a < d ∧ d < e ∧ e < b ∧ b < c ∧ c < g := by
  obtain ⟨hab,hbc,hcn,ha,hb,hc⟩ := h1
  obtain ⟨hde,heg,hgn,hd,he,hg⟩ := h2
  have hcg : c ≠ g := by
    intro eq
    rw [eq] at hc
    omega
  have hbe : b ≠ e := by
    intro eq
    rw [eq] at hb
    omega
  have heb : e < b := by
    by_cases h : b < e
    · exact False.elim (avoid a d e had hde (by omega) (by omega) (by omega))
    · omega
  have hlt : c < g := by
    by_cases h : g < c
    · exact False.elim (avoid d e b hde heb (by omega) (by omega) (by omega))
    · omega
  exact ⟨had,hde,heb,hbc,hlt⟩

/-- Order the cycles by their least elements. Their three closing arrows
would give an increasing subsequence of length three. -/
theorem no_three_cycles (avoid : Avoids123 n f)
    (h1 : Cycle3 n f a b c) (h2 : Cycle3 n f d e g) (h3 : Cycle3 n f u v w)
    (had : a < d) (hdu : d < u) : False := by
  have hcg := (interleave avoid h1 h2 had).2.2.2.2
  have hgw := (interleave avoid h2 h3 hdu).2.2.2.2
  unfold Cycle3 at h1 h2 h3
  exact avoid c g w hcg hgw (by omega) (by omega) (by omega)

end Cycles
end A403164

/-!
In the application x is the formal variable, W = x^2 C, h = 1-2W,
C = 1 + x^2 C^2, and I, S, T count zero, one, two 3-cycles.
The factor 1-x-W has constant term 1 and hence has an inverse v.
-/

open Lean.Grind
namespace A403164
variable {R : Type} [CommRing R]

def p (x : R) : R := 1 + 3*x - 2*x^2 - 7*x^3
def q (x : R) : R := 1 + x + 2*x^2 - 3*x^3

def numerator (x w h : R) : R :=
  (1-x-w) * (2*x*(1-x)^2*(1+2*x) - 2*(1-x)^2*w*h +
    2*x*w^3 - p x + q x*h) + 2*x^2*w*h*(1-x+w)

theorem polynomial_identity (x w : R) :
    numerator x w (1-2*w) =
      (w^2-w+x^2)*(4-6*x+6*x^2-4*x^3-4*w+8*x*w-10*x^2*w-2*x*w^2) := by
  unfold numerator p q
  grind only

theorem cancel_unit (a b z v : R) (hv : z*v = 1) (hz : z*(a-b) = 0) : a = b := by
  calc
    a = b + (z*(a-b))*v := by rw [hz]; grind only
    _ = b + (z*v)*(a-b) := by grind only
    _ = b := by rw [hv]; grind only

theorem catalan_relation (x c : R) (hc : c = 1 + x^2*c^2) :
    (x^2*c)^2 - x^2*c + x^2 = 0 := by
  calc
    _ = x^2*(1 + x^2*c^2) - x^2*c := by grind only
    _ = 0 := by rw [← hc]; grind only

theorem combine (x c w h v I S T : R)
    (hc : c = 1 + x^2*c^2)
    (hw : w = x^2*c)
    (hh : h = 1-2*w)
    (hv : (1-x-w)*v = 1)
    (hi : h*I = 1+2*x-x*c*h)
    (hs : (1-x)^2*(1-x-w)*S = x^3*c*(1-x+w))
    (ht : (1-x)^2*h*T = x^6*c^3) :
    2*x*(1-x)^2*h*(I+S+T) = p x - q x*h := by
  have hw2 : w^2 - w + x^2 = 0 := by
    rw [hw]
    exact catalan_relation x c hc
  have hz : numerator x w h = 0 := by
    rw [hh, polynomial_identity, hw2]
    grind only
  have he :
      (1-x-w)*(2*x*(1-x)^2*h*(I+S+T) - (p x - q x*h)) =
      (1-x-w)*(2*x*(1-x)^2*(h*I) + 2*x*((1-x)^2*h*T) - p x + q x*h)
       + 2*x*h*((1-x)^2*(1-x-w)*S) := by
    grind only
  rw [hi, ht, hs] at he
  have hz' : (1-x-w)*(2*x*(1-x)^2*h*(I+S+T) - (p x - q x*h)) = 0 := by
    rw [he, ← hz, numerator, hw]
    grind only
  exact cancel_unit _ _ _ _ hv hz'

end A403164

#print axioms A403164.polynomial_identity
#print axioms A403164.combine

#print axioms A403164.no_long_cycle
#print axioms A403164.interleave
#print axioms A403164.no_three_cycles

