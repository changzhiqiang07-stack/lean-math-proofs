import Std

/-!
# Counting Zagier-reduced binary quadratic forms

Let D=n²+4c, with 1 ≤ c ≤ n. We show that twice the number of reduced
forms with discriminant D is the sum of tau(t*(n-t)+c) for 0 ≤ t ≤ n.
The choices c=1 and c=n give the two conjectures of Ridouane Oudra:
https://oeis.org/A257008 (2026-12-03), https://oeis.org/A257007 (2026-12-01).
For the classical parametrization see https://oeis.org/A257003.

No primitivity condition or quotient by equivalence is imposed.
Lean 4.28.0, standard library only.
-/

namespace Zagier

/-- Coefficients of A x² + B xy + C y². -/
structure Form where
  A : Int
  B : Int
  C : Int
  deriving DecidableEq

def Reduced (D : Int) (q : Form) : Prop :=
  0 < q.A ∧ 0 < q.B ∧ 0 < q.C ∧ q.A + q.C < q.B ∧
  q.B * q.B - 4 * q.A * q.C = D

/-- An index t and an ordered factorization h*d of t*(n-t)+c. -/
structure Triple where
  t : Nat
  h : Nat
  d : Nat
  deriving DecidableEq

def Valid (n c : Nat) (u : Triple) : Prop :=
  u.t ≤ n ∧ u.h * u.d = u.t * (n - u.t) + c

def upper (n : Nat) (u : Triple) : Bool :=
  decide (n + u.d < u.h + 2 * u.t)

def flip (n : Nat) (u : Triple) : Triple := ⟨n - u.t, u.d, u.h⟩

theorem flip_valid {n c : Nat} {u : Triple} (hu : Valid n c u) : Valid n c (flip n u) := by
  rcases hu with ⟨ht, hm⟩
  unfold Valid flip
  dsimp
  rw [Nat.sub_sub_self ht, Nat.mul_comm u.d, hm, Nat.mul_comm u.t]
  exact ⟨by omega, rfl⟩

theorem flip_twice {n c : Nat} {u : Triple} (hu : Valid n c u) : flip n (flip n u) = u := by
  simp only [flip, Nat.sub_sub_self hu.1]

/-- Equality at the dividing line is impossible for 1 ≤ c ≤ n.
If h ≤ n-t and d ≤ t, the product is too small. If both are
strictly larger, it is at least (n-t+1)(t+1), too large. -/
theorem no_tie {n c : Nat} (hc : 0 < c) (hcn : c ≤ n) {u : Triple} (hu : Valid n c u) :
    n + u.d ≠ u.h + 2 * u.t := by
  rcases hu with ⟨ht, hm⟩
  intro he
  by_cases hh : u.h ≤ n - u.t
  · have hd : u.d ≤ u.t := by omega
    have hle := Nat.mul_le_mul hd hh
    rw [Nat.mul_comm u.d] at hle
    omega
  · have hd : u.t + 1 ≤ u.d := by omega
    have hle := Nat.mul_le_mul hd (show n - u.t + 1 ≤ u.h by omega)
    rw [Nat.mul_comm u.d, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hle
    omega

theorem flip_upper {n c : Nat} (hc : 0 < c) (hcn : c ≤ n) {u : Triple} (hu : Valid n c u) :
    upper n (flip n u) = !upper n u := by
  have h := no_tie hc hcn hu
  have ht := hu.1
  by_cases hp : n + u.d < u.h + 2 * u.t
  · have hq : ¬ n + u.h < u.d + 2 * (n - u.t) := by omega
    simp [upper, flip, hp, hq]
  · have hq : n + u.h < u.d + 2 * (n - u.t) := by omega
    simp [upper, flip, hp, hq]

/-- k=2t-n, A=h, B=2h+k, C=h+k-d. -/
def toForm (n : Nat) (u : Triple) : Form :=
  ⟨u.h, 2 * (u.h : Int) + 2 * u.t - n, (u.h : Int) + 2 * u.t - n - u.d⟩

theorem toForm_injective {n : Nat} {u v : Triple} (e : toForm n u = toForm n v) : u = v := by
  cases u; cases v
  simp only [toForm, Form.mk.injEq, Triple.mk.injEq] at *
  omega

theorem toForm_reduced {n c : Nat} (hc : 0 < c) {u : Triple} (hu : Valid n c u) (hp : upper n u = true) :
    Reduced ((n : Int)*n + 4*c) (toForm n u) := by
  rcases hu with ⟨ht, hm⟩
  have hpos : 0 < u.h := Nat.pos_of_dvd_of_pos ⟨u.d, hm.symm⟩ (by omega)
  have dpos : 0 < u.d := Nat.pos_of_dvd_of_pos ⟨u.h, by rw [Nat.mul_comm, hm]⟩ (by omega)
  have hm' := congrArg Int.ofNat hm
  change ((u.h * u.d : Nat) : Int) = ((u.t * (n - u.t) + c : Nat) : Int) at hm'
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_sub ht] at hm'
  simp [upper] at hp
  simp only [Reduced, toForm]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  grind

theorem same_parity (B n A C c : Int) (he : B * B - 4 * A * C = n * n + 4*c) :
    B % 2 = n % 2 := by
  have e : B * B % 2 = n * n % 2 := by
    have eq : B * B = n * n + 2 * (2*c + 2 * A * C) := by grind
    omega
  rw [Int.mul_emod, Int.mul_emod n] at e
  have h₁ : B % 2 = 0 ∨ B % 2 = 1 := by omega
  have h₂ : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp_all

/-- The inverse parameters are h=A, d=B-A-C, t=(B+n)/2-A.
The discriminant equation forces t to be integral and in [0,n]. -/
theorem fromForm {n c : Nat} (hcn : c ≤ n) {q : Form} (hq : Reduced ((n : Int)*n + 4*c) q) :
    ∃ u, Valid n c u ∧ upper n u = true ∧ toForm n u = q := by
  rcases q with ⟨A, B, C⟩
  simp only [Reduced] at hq
  rcases hq with ⟨ha, _, hc, hred, hdisc⟩
  let d := B - A - C
  let t := (B + (n : Int)) / 2 - A
  have hd : 0 < d := by unfold d; omega
  have hp := same_parity B n A C c hdisc
  have hB : B = 2 * A + 2 * t - n := by unfold t; omega
  have he : A * d = t * ((n : Int) - t) + c := by
    unfold d
    rw [hB] at hdisc ⊢
    have h4 : 4 * (A * (2 * A + 2 * t - n - A - C)) =
        4 * (t * ((n : Int) - t) + c) := by grind
    exact Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) h4
  have hpos := Int.mul_pos ha hd
  have ht : 0 ≤ t := by
    apply Classical.byContradiction
    intro hneg
    have h := Int.mul_nonpos_of_nonpos_of_nonneg (show t + 1 ≤ 0 by omega)
      (show 0 ≤ (n : Int) - t by omega)
    rw [Int.add_mul, Int.one_mul] at h
    omega
  have htn : t ≤ n := by
    apply Classical.byContradiction
    intro hgt
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by omega)
      (show (n : Int) - t + 1 ≤ 0 by omega)
    rw [Int.mul_add, Int.mul_one] at h
    omega
  have ht' : t.toNat ≤ n := by omega
  have et := Int.toNat_of_nonneg ht
  have ea := Int.toNat_of_nonneg (show 0 ≤ A by omega)
  have ed := Int.toNat_of_nonneg (show 0 ≤ d by omega)
  refine ⟨⟨t.toNat, A.toNat, d.toNat⟩, ⟨ht', ?_⟩, ?_, ?_⟩
  · dsimp
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_sub ht', et, ea, ed, he]
  · simp [upper]
    unfold d at *
    omega
  · simp only [toForm, Form.mk.injEq, et, ea, ed]
    unfold d
    exact ⟨trivial, hB.symm, by omega⟩

/-- divs m lists exactly the divisors for m > 0; zero cannot divide such m. -/
def divs (m : Nat) : List Nat :=
  (List.range (m + 1)).filter fun h => decide (h ∣ m)

def tau (m : Nat) : Nat := (divs m).length

theorem mem_divs {m h : Nat} (hm : 0 < m) : h ∈ divs m ↔ h ∣ m := by
  simp only [divs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun hx => hx.2, fun hx => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm hx), hx⟩⟩

def row (n c t : Nat) : List Triple :=
  let m := t * (n-t) + c
  (divs m).map fun h => ⟨t, h, m / h⟩

def triples (n c : Nat) : List Triple :=
  (List.range (n+1)).flatMap (row n c)

theorem row_spec {u : Triple} {n c t : Nat} (hc : 0 < c) :
    u ∈ row n c t ↔ u.t = t ∧ u.h * u.d = t * (n - t) + c := by
  simp only [row, List.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨rfl, Nat.mul_div_cancel' ((mem_divs (by omega)).mp hh)⟩
  · rintro ⟨rfl, hm⟩
    have hdvd : u.h ∣ u.t * (n - u.t) + c := ⟨u.d, hm.symm⟩
    have hpos := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact ⟨u.h, (mem_divs (by omega)).mpr hdvd, by rw [← hm, Nat.mul_div_cancel_left _ hpos]⟩

theorem triples_spec {n c : Nat} (hc : 0 < c) {u : Triple} : u ∈ triples n c ↔ Valid n c u := by
  simp only [triples, List.mem_flatMap, List.mem_range, row_spec hc, Valid]
  constructor
  · rintro ⟨t, ht, rfl, hm⟩
    exact ⟨by omega, hm⟩
  · rintro ⟨ht, hm⟩
    exact ⟨u.t, by omega, rfl, hm⟩

theorem triples_nodup (n c : Nat) (hc : 0 < c) : (triples n c).Nodup := by
  unfold triples List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    unfold row
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.Pairwise.filter _ List.nodup_range)
    intro a b hab e
    exact hab (congrArg Triple.h e)
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j hij u hu v hv e
    subst v
    exact hij (((row_spec hc).mp hu).1.symm.trans ((row_spec hc).mp hv).1)

def divisorSum (n c : Nat) : Nat :=
  ((List.range (n+1)).map fun t => tau (t * (n-t) + c)).sum

theorem triples_length (n c : Nat) : (triples n c).length = divisorSum n c := by
  simp only [triples, List.length_flatMap, row, List.length_map, divisorSum, tau]

/-- Two duplicate-free enumerations with the same members have the same size. -/
private theorem count_eq_one {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have ha := List.nodup_cons.mp hl
    by_cases e : a = x
    · subst x
      rw [List.count_cons_self, List.count_eq_zero_of_not_mem ha.1]
    · rw [List.count_cons_of_ne e]
      exact ih ha.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm e))

private theorem length_congr {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) :
    l.length = r.length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro x
  by_cases hx : x ∈ l
  · rw [count_eq_one hl hx, count_eq_one hr ((h x).mp hx)]
  · rw [List.count_eq_zero_of_not_mem hx, List.count_eq_zero_of_not_mem (mt (h x).mpr hx)]

def above (n c : Nat) := (triples n c).filter (upper n)
def below (n c : Nat) := (triples n c).filter fun u => !upper n u

theorem above_spec {n c : Nat} (hc : 0 < c) {u : Triple} :
    u ∈ above n c ↔ Valid n c u ∧ upper n u = true := by
  simp only [above, List.mem_filter, triples_spec hc]

theorem above_nodup (n c : Nat) (hc : 0 < c) : (above n c).Nodup :=
  List.Pairwise.filter _ (triples_nodup n c hc)

theorem half_size {n c : Nat} (hc : 0 < c) (hcn : c ≤ n) : 2 * (above n c).length = divisorSum n c := by
  have hmap : ((above n c).map (flip n)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (above_nodup n c hc)
    intro u v hu hv huv e
    have he := congrArg (flip n) e
    rw [flip_twice ((above_spec hc).mp hu).1, flip_twice ((above_spec hc).mp hv).1] at he
    exact huv he
  have hbelow : (below n c).Nodup := List.Pairwise.filter _ (triples_nodup n c hc)
  have eq : ((above n c).map (flip n)).length = (below n c).length := by
    apply length_congr hmap hbelow
    intro u
    simp only [List.mem_map, above_spec hc, below, List.mem_filter, triples_spec hc]
    constructor
    · rintro ⟨v, ⟨hv, hp⟩, rfl⟩
      exact ⟨flip_valid hv, by simp [flip_upper hc hcn hv, hp]⟩
    · rintro ⟨hu, hp⟩
      exact ⟨flip n u, ⟨flip_valid hu, (flip_upper hc hcn hu).trans hp⟩, flip_twice hu⟩
  rw [List.length_map] at eq
  have total : (above n c ++ below n c).length = (triples n c).length :=
    (List.filter_append_perm (upper n) (triples n c)).length_eq
  rw [List.length_append, triples_length] at total
  omega

def forms (n c : Nat) : List Form := (above n c).map (toForm n)

theorem forms_spec {n c : Nat} (hc : 0 < c) (hcn : c ≤ n) {q : Form} : q ∈ forms n c ↔ Reduced ((n : Int)*n + 4*c) q := by
  simp only [forms, List.mem_map, above_spec hc]
  constructor
  · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
    exact toForm_reduced hc hu hp
  · intro hq
    obtain ⟨u, hu, hp, he⟩ := fromForm hcn hq
    exact ⟨u, ⟨hu, hp⟩, he⟩

theorem forms_nodup (n c : Nat) (hc : 0 < c) : (forms n c).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (above_nodup n c hc)
  intro u v huv e
  exact huv (toForm_injective e)

/-- A list represents the required set of coefficient triples exactly once. -/
def Enumerates (D : Int) (qs : List Form) : Prop :=
  qs.Nodup ∧ ∀ q, q ∈ qs ↔ Reduced D q

/-- Includes existence, so there is no vacuity. The factor of two
avoids truncating division in natural numbers. -/
def TwiceCount (D : Int) (s : Nat) : Prop :=
  (∃ qs, Enumerates D qs) ∧
  (∀ qs, Enumerates D qs → 2 * qs.length = s)

theorem count_reduced {n c : Nat} (hc : 0 < c) (hcn : c ≤ n) :
    TwiceCount ((n : Int)*n + 4*c) (divisorSum n c) := by
  have h : Enumerates ((n : Int)*n + 4*c) (forms n c) :=
    ⟨forms_nodup n c hc, fun _ => forms_spec hc hcn⟩
  refine ⟨⟨forms n c, h⟩, ?_⟩
  intro qs hqs
  have he : qs.length = (forms n c).length :=
    length_congr hqs.1 h.1 fun q => (hqs.2 q).trans (h.2 q).symm
  rw [he, forms, List.length_map]
  exact half_size hc hcn

/-- Oudra's conjecture for n²+4, with t = 0,...,n. -/
theorem A257008 {n : Nat} (hn : 1 ≤ n) :
    TwiceCount ((n : Int)^2 + 4)
      (((List.range (n+1)).map fun t => tau (t*(n-t)+1)).sum) := by
  rw [show (n : Int)^2 + 4 = (n : Int)*n + 4*((1 : Nat) : Int) by simp; grind]
  exact count_reduced (by decide : 0 < 1) hn

/-- Set n=m+2 and reindex t=1+i. The arguments of tau are positive
on the entire range 1,...,n-1 when n ≥ 3. -/
theorem reindex (m : Nat) :
    (((List.range' 1 (m+2-1)).map fun t => tau (t*(m+2-t)-1)).sum) =
    divisorSum m m := by
  rw [List.range'_eq_map_range, List.map_map, show m+2-1 = m+1 by omega]
  unfold divisorSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hle : i ≤ m := by simp only [List.mem_range] at hi; omega
  dsimp only [Function.comp]
  congr 1
  rw [show m+2-(1+i) = m-i+1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- Oudra's conjecture for n²-4, with t = 1,...,n-1. -/
theorem A257007 {n : Nat} (hn : 3 ≤ n) :
    TwiceCount ((n : Int)^2 - 4)
      (((List.range' 1 (n-1)).map fun t => tau (t*(n-t)-1)).sum) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : Nat, 0 < m ∧ n = m+2 :=
    ⟨n-2, by omega, by omega⟩
  have hd : ((m+2 : Nat) : Int)^2 - 4 = (m : Int)*m + 4*m := by
    rw [Int.natCast_add]
    grind
  rw [hd, reindex]
  exact count_reduced hm (Nat.le_refl m)

/-- The discriminant in the specified band cannot be a square. A possible
square root would have the same parity as n, between n and n+2. -/
theorem nonsquare {n c : Nat} (hc : 0 < c) (hcn : c ≤ n) (r : Nat) :
    r*r ≠ n*n + 4*c := by
  intro hr
  have hi : (r : Int)*r = (n : Int)*n + 4*c := by
    exact_mod_cast hr
  have par := same_parity r n 0 0 c (by rw [hi]; grind)
  by_cases h : r ≤ n
  · have := Nat.mul_le_mul h h
    omega
  · have hrn : n+2 ≤ r := by omega
    have hh := Nat.mul_le_mul hrn hrn
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at hh
    omega

/-- All reduced forms have strictly positive discriminant, including
the strict lower bound that excludes the first two minus-family indices. -/
theorem positive_D {D : Int} {q : Form} (hq : Reduced D q) : 0 < D := by
  obtain ⟨ha, _, _, hb, hd⟩ := hq
  have hs : 0 ≤ (q.B - 2*q.A)*(q.B - 2*q.A) := by
    by_cases h : 0 ≤ q.B - 2*q.A
    · exact Int.mul_nonneg h h
    · have hh : q.B - 2*q.A < 0 := by omega
      have := Int.mul_pos_of_neg_of_neg hh hh
      omega
  have hp := Int.mul_pos ha (show 0 < q.B - q.A - q.C by omega)
  have he : D = (q.B - 2*q.A)*(q.B - 2*q.A) + 4*(q.A*(q.B - q.A - q.C)) := by grind
  omega

theorem minus_initial {n : Nat} (hn : n=1 ∨ n=2) (q : Form) :
    ¬ Reduced ((n : Int)^2 - 4) q := by
  intro hq
  have hp := positive_D hq
  rcases hn with h|h <;> subst n <;> revert hp <;> decide

#print axioms nonsquare
#print axioms minus_initial
#print axioms forms_spec
#print axioms forms_nodup
#print axioms count_reduced
#print axioms A257008
#print axioms A257007

end Zagier

