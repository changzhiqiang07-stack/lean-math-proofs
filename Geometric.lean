import Std

/-!
# The equal-coefficient case of the two-variable polynomial inequality

Source: https://math.stackexchange.com/a/4871725
For every degree n, f n z = 1 + z + ... + z^n. The original conjecture
for arbitrary decreasing coefficients is false. This proof treats all
coefficients equal to 1, as suggested by the question's author.

Lean 4.28.0, standard library only. The target statements are in the
last section. The algebraic lemmas work over any commutative ring.
The inequalities hold over any linearly ordered field in the hierarchy
of Lean.Grind, in particular with the usual laws of the real numbers.
-/

open Lean.Grind

namespace Geometric

variable {R : Type} [CommRing R]

/-- Inclusive sum, from index zero to index n. -/
def total (f : Nat → R) : Nat → R
  | 0 => f 0
  | n + 1 => total f n + f (n + 1)

/-- The anti-diagonal i+j = n, taken from (0,n) to (n,0). -/
def diag (f : Nat → Nat → R) : Nat → R
  | 0 => f 0 0
  | n + 1 => f 0 (n + 1) + diag (fun i j => f (i + 1) j) n

/-- The points with i+j < n. -/
def low (f : Nat → Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => low f n + diag f n

/-- The points of the square 0 ≤ i,j ≤ n with i+j ≥ n. -/
def high (f : Nat → Nat → R) : Nat → R
  | 0 => f 0 0
  | n + 1 => diag f (n + 1) + high (fun i j => f (i + 1) (j + 1)) n

theorem total_add (f g : Nat → R) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_mul_left (c : R) (f : Nat → R) (n : Nat) :
    total (fun i => c * f i) n = c * total f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_mul_right (f : Nat → R) (c : R) (n : Nat) :
    total (fun i => f i * c) n = total f n * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_first (f : Nat → R) (n : Nat) :
    total f (n + 1) = f 0 + total (fun i => f (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih, total]
    grind

theorem diag_last (f : Nat → Nat → R) (n : Nat) :
    diag f (n + 1) = diag (fun i j => f i (j + 1)) n + f (n + 1) 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [diag, ih, diag]
    grind

theorem low_first_row (f : Nat → Nat → R) (n : Nat) :
    low f (n + 1) = total (f 0) n + low (fun i j => f (i + 1) j) n := by
  induction n with
  | zero => simp only [low, total, diag]; grind
  | succ n ih =>
    rw [low, ih, diag, total, low]
    grind

theorem low_first_col (f : Nat → Nat → R) (n : Nat) :
    low f (n + 1) = total (fun i => f i 0) n + low (fun i j => f i (j + 1)) n := by
  induction n with
  | zero => simp only [low, total, diag]; grind
  | succ n ih =>
    rw [low, ih, diag_last, total, low]
    grind

/-- Remove the first row and column on each side, then shift both indices. -/
theorem split_square (f : Nat → Nat → R) (n : Nat) :
    total (fun i => total (fun j => f i j) n) n = low f n + high f n := by
  induction n generalizing f with
  | zero => simp only [low, high, total]; grind
  | succ n ih =>
    have h := low_first_row f (n + 1)
    rw [low, low_first_col (fun i j => f (i + 1) j)] at h
    rw [total_first] at h
    rw [total_first]
    simp only [total_first (n := n)]
    rw [total_add, ih (fun i j => f (i + 1) (j + 1)), high]
    grind



/- The endpoints are x = p+d and y = p-d. Write q = p+e and p*e = d^2.
   No division is needed for the identities in this section. -/
def M (p d : R) (j : Nat) : R := (p+d)^j + (p-d)^j

def G (p d : R) : Nat → R
  | 0 => 0
  | j+1 => M p d j + p * G p d j

def L (p q : R) : Nat → R
  | 0 => 0
  | i+1 => q^i + p * L p q i

def F (p d q : R) (i j : Nat) : R :=
  L p q i * M p d j - p^i * G p d j

def remTerm (p d q : R) (i j : Nat) : R :=
  p * (L p q i * M p d j + L p q (i+1) * G p d j)

def B (p d q : R) (n : Nat) : R :=
  diag (fun i j => q^i * M p d j) n

def K (p d q : R) : Nat → R
  | 0 => 0
  | n+1 => p * K p d q n + B p d q n

def J (p d q : R) : Nat → R
  | 0 => 0
  | n+1 => p * J p d q n + K p d q n

def lowerCert (p d q : R) : Nat → R
  | 0 => 0
  | n+1 => lowerCert p d q n + J p d q n

def upperCert (p d q : R) : Nat → R
  | 0 => 0
  | n+1 => J p d q (n+1) + p^2 * upperCert p d q n + high (remTerm p d q) n

def cert (p d q : R) (n : Nat) : R :=
  lowerCert p d q n + upperCert p d q n

section Algebra
variable (p d q e : R)

theorem G_mul (j : Nat) :
    d * G p d j = (p+d)^j - (p-d)^j := by
  induction j with
  | zero => simp only [G, Semiring.pow_zero]; grind only
  | succ j ih =>
    rw [G, M, Semiring.pow_succ, Semiring.pow_succ (p-d)]
    grind only

theorem M_step (he : p*e = d^2) (j : Nat) :
    M p d (j+1) = p * M p d j + p*e * G p d j := by
  unfold M
  rw [Semiring.pow_succ, Semiring.pow_succ (p-d)]
  have hh := G_mul p d j
  grind only

theorem L_mul (hq : q = p+e) (i : Nat) :
    e * L p q i = q^i - p^i := by
  induction i with
  | zero => simp only [L, Semiring.pow_zero]; grind only
  | succ i ih =>
    rw [L, Semiring.pow_succ, Semiring.pow_succ p]
    grind only

theorem F_step (he : p*e = d^2) (hq : q = p+e) (i j : Nat) :
    F p d q (i+1) (j+1) = p^2 * F p d q i j + e * remTerm p d q i j := by
  unfold F remTerm
  rw [M_step p d e he, G, Semiring.pow_succ p, L]
  have hl := L_mul p q e hq i
  grind only

theorem diag_lin (f g : Nat → Nat → R) (a b : R) (n : Nat) :
    diag (fun i j => a * f i j + b * g i j) n = a * diag f n + b * diag g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [diag]
    rw [ih (fun i j => f (i+1) j) (fun i j => g (i+1) j)]
    grind only

theorem diag_scale (f : Nat → Nat → R) (a : R) (n : Nat) :
    diag (fun i j => a * f i j) n = a * diag f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [diag]
    rw [ih (fun i j => f (i+1) j)]
    grind only

theorem high_lin (f g : Nat → Nat → R) (a b : R) (n : Nat) :
    high (fun i j => a * f i j + b * g i j) n = a * high f n + b * high g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [high]
    rw [diag_lin f g, ih (fun i j => f (i+1) (j+1)) (fun i j => g (i+1) (j+1))]
    grind only

theorem B_step (n : Nat) :
    B p d q (n+1) = M p d (n+1) + q * B p d q n := by
  have shift : (fun i j => q^(i+1) * M p d j) =
      (fun i j => q * (q^i * M p d j)) := by
    funext i j
    rw [Semiring.pow_succ]
    grind only
  unfold B
  rw [diag, shift, diag_scale (fun i j => q^i * M p d j), Semiring.pow_zero]
  grind only

theorem K_eq (hq : q = p+e) (n : Nat) :
    B p d q n - G p d (n+1) = e * K p d q n := by
  induction n with
  | zero => simp only [B, diag, G, K, Semiring.pow_zero]; grind only
  | succ n ih =>
    rw [B_step, G, K]
    grind only

theorem diag_F (hq : q = p+e) (n : Nat) :
    diag (F p d q) n = e * J p d q n := by
  induction n with
  | zero => simp only [diag, F, G, L, J]; grind only
  | succ n ih =>
    have shift : (fun i j => F p d q (i+1) j) =
        (fun i j => p * F p d q i j + 1 * (q^i * M p d j)) := by
      funext i j
      unfold F
      rw [L, Semiring.pow_succ]
      grind only
    have edge : F p d q 0 (n+1) = -G p d (n+1) := by
      rw [F, L, Semiring.pow_zero]
      grind only
    rw [diag, edge, shift, diag_lin (F p d q) (fun i j => q^i * M p d j), ih, J]
    have hh := K_eq p d q e hq n
    unfold B at hh
    grind only

theorem low_F (hq : q = p+e) (n : Nat) :
    low (F p d q) n = e * lowerCert p d q n := by
  induction n with
  | zero => rw [low, lowerCert]; grind only
  | succ n ih =>
    rw [low, lowerCert, diag_F p d q e hq, ih]
    grind only

theorem high_F (he : p*e = d^2) (hq : q = p+e) (n : Nat) :
    high (F p d q) n = e * upperCert p d q n := by
  induction n with
  | zero => simp only [high, F, G, L, upperCert]; grind only
  | succ n ih =>
    have shift := funext fun i => funext fun j => F_step p d q e he hq i j
    rw [high, shift, high_lin (F p d q) (remTerm p d q),
        diag_F p d q e hq, ih, upperCert]
    grind only
end Algebra


def f (n : Nat) (z : R) : R := total (fun k => z^k) n

def gap (x y p q : R) (n : Nat) : R :=
  (x+y)*f n q*(f n x + f n y) - 2*(x*f n x + y*f n y)*f n p

theorem total_sub (f g : Nat → R) (n : Nat) :
    total (fun i => f i - g i) n = total f n - total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind only

theorem total_F (p d q : R) (n : Nat) :
    total (fun i => total (fun j => F p d q i j) n) n =
    total (L p q) n * total (M p d) n - f n p * total (G p d) n := by
  unfold F f
  simp only [total_sub, total_mul_left, total_mul_right]

theorem gap_eq (p d q e : R) (he : p*e = d^2) (hq : q = p+e) (n : Nat) :
    gap (p+d) (p-d) p q n = 2*p*e^2 * cert p d q n := by
  have hF := split_square (F p d q) n
  rw [total_F, low_F p d q e hq, high_F p d q e he hq] at hF
  have hM : total (M p d) n = f n (p+d) + f n (p-d) := by
    unfold M f
    rw [total_add]
  have hG : d * total (G p d) n = f n (p+d) - f n (p-d) := by
    rw [← total_mul_left]
    simp only [G_mul, total_sub, f]
  have hL : e * total (L p q) n = f n q - f n p := by
    rw [← total_mul_left]
    simp only [L_mul p q e hq, total_sub, f]
  unfold cert gap
  rw [hM] at hF
  have hg : d * (f n (p+d) - f n (p-d)) = p*e * total (G p d) n := by
    rw [← hG, he]
    grind only
  rw [show f n q = e * total (L p q) n + f n p by grind only]
  have hC : total (L p q) n * (f n (p+d) + f n (p-d)) - f n p * total (G p d) n =
      e * (lowerCert p d q n + upperCert p d q n) := by rw [hF]; grind only
  calc
    _ = 2*p*e * (total (L p q) n * (f n (p+d) + f n (p-d)) -
      f n p * total (G p d) n) := by grind only
    _ = _ := by rw [hC]; grind only

theorem fourth_power (x y p d q : R) (hx : x = p+d) (hy : y = p-d)
    (h2 : p*(q-p) = d^2) (n : Nat) :
    4*(x+y) * gap x y p q n = (x-y)^4 * cert p d q n := by
  rw [hx, hy, gap_eq p d q (q-p) h2 (by grind only)]
  grind only


/- A positive construction uses only sums and products of 0, 1, x, y, p, p*q.
   Since p=(x+y)/2 and p*q=(x^2+y^2)/2, all coefficients are nonnegative. -/
inductive Built (p d q : R) : R → Prop where
  | zero : Built p d q 0
  | one : Built p d q 1
  | left : Built p d q (p+d)
  | right : Built p d q (p-d)
  | mid : Built p d q p
  | weighted : Built p d q (p*q)
  | add {a b : R} : Built p d q a → Built p d q b → Built p d q (a+b)
  | mul {a b : R} : Built p d q a → Built p d q b → Built p d q (a*b)

def Fits (p d q : R) (k : Nat) (z : R) : Prop := Built p d q (p^k * z)

section PositiveConstruction
variable {p d q a b : R} {k m : Nat}

theorem Built.power (ha : Built p d q a) (n : Nat) : Built p d q (a^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact .one
  | succ n ih => rw [Semiring.pow_succ]; exact .mul ih ha

theorem Built.fit (ha : Built p d q a) (n : Nat) : Fits p d q n a :=
  Built.mul (Built.mid.power n) ha

theorem Fits.add (ha : Fits p d q k a) (hb : Fits p d q k b) : Fits p d q k (a+b) := by
  unfold Fits
  rw [show p^k * (a+b) = p^k*a + p^k*b by grind only]
  exact .add ha hb

theorem Fits.times (ha : Fits p d q k a) (hb : Built p d q b) : Fits p d q k (a*b) := by
  unfold Fits
  rw [show p^k * (a*b) = (p^k*a) * b by grind only]
  exact .mul ha hb

theorem Fits.leftMul (hb : Built p d q b) (ha : Fits p d q k a) : Fits p d q k (b*a) := by
  rw [show b*a = a*b by grind only]
  exact ha.times hb

theorem Fits.step (ha : Fits p d q (k+1) a) : Fits p d q k (p*a) := by
  unfold Fits at *
  rw [Semiring.pow_succ] at ha
  rwa [show p^k * (p*a) = (p^k*p) * a by grind only]

theorem Fits.raise (ha : Fits p d q k a) (h : k ≤ m) : Fits p d q m a := by
  induction m with
  | zero => have : k = 0 := by omega
            subst k
            exact ha
  | succ l ih =>
    by_cases eq : k = l+1
    · subst k; exact ha
    have prev := ih (by omega)
    unfold Fits
    rw [Semiring.pow_succ, show p^l*p*a = p*(p^l*a) by grind only]
    exact .mul .mid prev

theorem Fits.qpow (h : m ≤ k) : Fits p d q k (q^m) := by
  suffices h0 : Fits p d q m (q^m) from h0.raise h
  unfold Fits
  have hx : p^m * q^m = (p*q)^m := by
    clear h
    induction m with
    | zero => simp only [Semiring.pow_zero]; grind only
    | succ i ih => rw [Semiring.pow_succ, Semiring.pow_succ q, Semiring.pow_succ (p*q)]; grind only
  rw [hx]
  exact Built.weighted.power m

theorem fits_diag (f : Nat → Nat → R) (n : Nat)
    (hf : ∀ i j, i+j = n → Fits p d q k (f i j)) : Fits p d q k (diag f n) := by
  induction n generalizing f with
  | zero => exact hf 0 0 rfl
  | succ n ih =>
    rw [diag]
    exact .add (hf 0 _ (by omega)) (ih (fun i j => f (i+1) j)
      (fun i j h => hf _ _ (by omega)))

theorem fits_high (f : Nat → Nat → R) (n : Nat)
    (hf : ∀ i j, i ≤ n → j ≤ n → Fits p d q k (f i j)) : Fits p d q k (high f n) := by
  induction n generalizing f with
  | zero => exact hf 0 0 (by omega) (by omega)
  | succ n ih =>
    rw [high]
    exact .add (fits_diag f _ (fun i j h => hf i j (by omega) (by omega)))
      (ih (fun i j => f (i+1) (j+1)) (fun i j hi hj => hf _ _ (by omega) (by omega)))

theorem built_M (j : Nat) : Built p d q (M p d j) :=
  .add (Built.left.power j) (Built.right.power j)

theorem built_G (j : Nat) : Built p d q (G p d j) := by
  induction j with
  | zero => exact .zero
  | succ j ih => rw [G]; exact .add (built_M j) (.mul .mid ih)

theorem fits_L (i : Nat) (h : i ≤ k+1) : Fits p d q k (L p q i) := by
  induction i with
  | zero => exact Built.zero.fit k
  | succ i ih =>
    rw [L]
    exact .add (.qpow (by omega)) (.leftMul .mid (ih (by omega)))

theorem fits_B (n : Nat) (h : n ≤ k) : Fits p d q k (B p d q n) :=
  fits_diag _ _ (fun i j hij => Fits.times (.qpow (by omega)) (built_M j))

theorem fits_K (n : Nat) (h : n ≤ k+1) : Fits p d q k (K p d q n) := by
  induction n with
  | zero => exact Built.zero.fit k
  | succ n ih =>
    rw [K]
    exact .add (.leftMul .mid (ih (by omega))) (fits_B n (by omega))

theorem fits_J (n : Nat) (h : n ≤ k+2) : Fits p d q k (J p d q n) := by
  induction n with
  | zero => exact Built.zero.fit k
  | succ n ih =>
    rw [J]
    exact .add (.leftMul .mid (ih (by omega))) (fits_K n (by omega))

theorem fits_rem (i j : Nat) (h : i ≤ k+1) : Fits p d q k (remTerm p d q i j) :=
  Fits.step (.add (.times (fits_L i (by omega)) (built_M j))
    (.times (fits_L (i+1) (by omega)) (built_G j)))

theorem fits_lower (n : Nat) (h : n ≤ k+2) : Fits p d q k (lowerCert p d q n) := by
  induction n with
  | zero => exact Built.zero.fit k
  | succ n ih =>
    rw [lowerCert]
    exact .add (ih (by omega)) (fits_J n (by omega))

theorem fits_upper (n : Nat) (h : n ≤ k+2) : Fits p d q k (upperCert p d q n) := by
  induction n with
  | zero => exact Built.zero.fit k
  | succ n ih =>
    rw [upperCert]
    exact .add (.add (fits_J _ h) (.leftMul (Built.mid.power 2) (ih (by omega))))
      (fits_high _ _ (fun i j hi _ => fits_rem i j (by omega)))

theorem polynomial_certificate (p d q : R) (n : Nat) :
    Built p d q (p^(n-2) * cert p d q n) :=
  Fits.add (fits_lower n (by omega)) (fits_upper n (by omega))

end PositiveConstruction


section Sharp
variable {p d q : R} {k : Nat}

theorem J_two (p d q : R) : J p d q 2 = 2 := by
  simp only [J, K, B, diag, M, Semiring.pow_zero]
  grind only

theorem fits_tail (n : Nat) (h : n+1 ≤ k) :
    Fits p d q k (lowerCert p d q (n+3) - 2) := by
  induction n with
  | zero =>
    rw [lowerCert, J_two, show lowerCert p d q 2 + 2 - 2 = lowerCert p d q 2 by grind only]
    exact fits_lower 2 (by omega)
  | succ n ih =>
    rw [lowerCert, show lowerCert p d q (n+3) + J p d q (n+3) - 2 =
      lowerCert p d q (n+3) - 2 + J p d q (n+3) by grind only]
    exact .add (ih (by omega)) (fits_J _ (by omega))

theorem sharp_certificate (p d q : R) (k : Nat) :
    Built p d q (p^k * (cert p d q (k+2) - 2)) := by
  change Fits p d q k (cert p d q (k+2) - 2)
  unfold cert
  cases k with
  | zero =>
    rw [upperCert, J_two]
    have hh : ∀ a b c : R, a + (2 + b + c) - 2 = a + (b+c) := by intros; grind only
    rw [hh]
    exact .add (fits_lower _ (by omega))
      (.add (.leftMul (Built.mid.power 2) (fits_upper _ (by omega)))
        (fits_high _ _ (fun i j hi _ => fits_rem i j (by omega))))
  | succ k =>
    have hh : ∀ a b : R, a+b-2 = (a-2)+b := by intros; grind only
    rw [hh]
    exact .add (fits_tail k (by omega)) (fits_upper _ (by omega))
end Sharp


section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable {p d q : R}

theorem Built.nonneg (hx : 0 ≤ p+d) (hy : 0 ≤ p-d) (hp : 0 ≤ p)
    (hw : 0 ≤ p*q) {z : R} (hz : Built p d q z) : 0 ≤ z := by
  induction hz with
  | zero => grind only
  | one => exact OrderedRing.zero_le_one
  | left => exact hx
  | right => exact hy
  | mid => exact hp
  | weighted => exact hw
  | add _ _ ha hb => grind only
  | mul _ _ ha hb => exact OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT R] in
theorem positive_power {x : R} (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hx

theorem cancel_positive {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  by_cases hy : y < 0
  · have := OrderedRing.mul_neg_of_pos_of_neg hx hy
    grind only
  · grind only

theorem cert_nonneg (hx : 0 ≤ p+d) (hy : 0 ≤ p-d) (hp : 0 < p)
    (hw : 0 ≤ p*q) (n : Nat) : 0 ≤ cert p d q n :=
  cancel_positive (positive_power hp (n-2))
    ((polynomial_certificate p d q n).nonneg hx hy (by grind only) hw)

theorem cert_lower (hx : 0 ≤ p+d) (hy : 0 ≤ p-d) (hp : 0 < p)
    (hw : 0 ≤ p*q) (k : Nat) : 2 ≤ cert p d q (k+2) := by
  have := cancel_positive (positive_power hp k)
    ((sharp_certificate p d q k).nonneg hx hy (by grind only) hw)
  grind only

end Order

section Statement
variable {T : Type} [Field T] [LE T] [LT T] [Std.IsLinearOrder T]
    [Std.LawfulOrderLT T] [OrderedRing T]

def difference (x y : T) (n : Nat) : T :=
  gap x y ((x+y)/2) ((x^2+y^2)/(x+y)) n

def witness (x y : T) (n : Nat) : T :=
  cert ((x+y)/2) ((x-y)/2) ((x^2+y^2)/(x+y)) n

theorem parameters {x y : T} (hx : 0 < x) (hy : 0 < y) :
    let p := (x+y)/2
    let d := (x-y)/2
    let q := (x^2+y^2)/(x+y)
    x = p+d ∧ y = p-d ∧ p*(q-p) = d^2 ∧ 0 < p ∧ 0 ≤ p*q := by
  have h2 : (2 : T) ≠ 0 := by grind only
  have hsum : x+y ≠ 0 := by grind only
  have ha := Field.div_mul_cancel (x := x+y) h2
  have hb := Field.div_mul_cancel (x := x-y) h2
  have hc := Field.div_mul_cancel (x := x^2+y^2) hsum
  have hsq := OrderedRing.sq_nonneg (a := x)
  have ht := OrderedRing.sq_nonneg (a := y)
  dsimp only
  have hx' : x = (x+y)/2 + (x-y)/2 := by grind only
  have hy' : y = (x+y)/2 - (x-y)/2 := by grind only
  have hq : 2 * ((x+y)/2 * ((x^2+y^2)/(x+y))) = x^2+y^2 := by grind only
  refine ⟨hx', hy', ?_, by grind only, by grind only⟩
  have h : 2 * ((x+y)/2 * ((x^2+y^2)/(x+y) - (x+y)/2)) =
      2 * ((x-y)/2)^2 := by grind only
  grind only

theorem factorization {x y : T} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    4*(x+y) * difference x y n = (x-y)^4 * witness x y n := by
  obtain ⟨hx', hy', he, _, _⟩ := parameters hx hy
  exact fourth_power x y _ _ _ hx' hy' he n

theorem witness_bounds {x y : T} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    0 ≤ witness x y n ∧ 2 ≤ witness x y (n+2) := by
  obtain ⟨hx', hy', _, hp, hw⟩ := parameters hx hy
  have hx0 : 0 ≤ (x+y)/2 + (x-y)/2 := by grind only
  have hy0 : 0 ≤ (x+y)/2 - (x-y)/2 := by grind only
  exact ⟨cert_nonneg hx0 hy0 hp hw n, cert_lower hx0 hy0 hp hw n⟩

theorem power_four (x : T) : 0 ≤ x^4 := by
  have h := OrderedRing.sq_nonneg (a := x^2)
  rw [show x^4 = (x^2)^2 by grind only]
  exact h

theorem equal_coefficients {x y : T} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    2*(x*f n x + y*f n y)*f n ((x+y)/2) ≤
      (x+y)*f n ((x^2+y^2)/(x+y))*(f n x + f n y) := by
  have hh : 0 ≤ 4*(x+y) * difference x y n := by
    rw [factorization hx hy]
    exact OrderedRing.mul_nonneg (power_four _) (witness_bounds hx hy n).1
  have h := cancel_positive (by grind only) hh
  unfold difference gap at h
  grind only

theorem sharp_bound {x y : T} (hx : 0 < x) (hy : 0 < y) (k : Nat) :
    (x-y)^4 ≤ 2*(x+y) * difference x y (k+2) := by
  have hl := OrderedRing.mul_le_mul_of_nonneg_left
    (witness_bounds hx hy k).2 (power_four (x-y))
  rw [← factorization hx hy] at hl
  grind only

theorem equality_iff {x y : T} (hx : 0 < x) (hy : 0 < y) (k : Nat) :
    difference x y (k+2) = 0 ↔ x = y := by
  constructor
  · intro h
    have hb := sharp_bound hx hy k
    rw [h] at hb
    by_cases hxy : x < y
    · have hp := positive_power (show 0 < y-x by grind only) 4
      have ht : (x-y)^4 = (y-x)^4 := by grind only
      grind only
    · by_cases hyx : y < x
      · have hp := positive_power (show 0 < x-y by grind only) 4
        grind only
      · grind only
  · intro h
    have he := factorization hx hy (k+2)
    have hz : 4*(x+y) * difference x y (k+2) = 0 := by rw [he, h]; grind only
    have hp : 0 < 4*(x+y) := by grind only
    by_cases hd : 0 < difference x y (k+2)
    · have := OrderedRing.mul_pos hp hd
      grind only
    · have hn := cancel_positive hp (show 0 ≤ 4*(x+y) * difference x y (k+2) by grind only)
      grind only

end Statement
end Geometric

#print axioms Geometric.equal_coefficients
#print axioms Geometric.factorization
#print axioms Geometric.sharp_certificate
#print axioms Geometric.sharp_bound
#print axioms Geometric.equality_iff

