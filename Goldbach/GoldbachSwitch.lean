import Std

/-!
# A switch preserving bounded joint divisor observations

Rows are pairs of integers. A change replaces two unoriented pairs,
one prime-prime and one composite-composite, with two mixed pairs.
Both orientations are always recorded. The two columns keep their full
multisets, and each allowed modulus sees the same multiset of *joint*
proper-divisor tests. The row sums need not be preserved.

This file verifies the finite switch and its iteration. The analytic supply
of switches for genuine addition tables is a separate written argument.
-/

namespace GoldbachSwitch

abbrev Row := Nat × Nat

def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

def Factor (n k : Nat) : Prop := 2 ≤ k ∧ k < n ∧ k ∣ n

/-- All nontrivial proper divisors of n that divide the test modulus. -/
def view (d n : Nat) : Nat → Prop := fun k => k ∣ d ∧ Factor n k

def joint (d : Nat) (r : Row) := (view d r.1, view d r.2)

def blank : Nat → Prop := fun _ => False

def JointPrime (r : Row) : Prop := Prime r.1 ∧ Prime r.2

/-- Sufficient condition on a composite-composite pair. -/
def Reserve (D x y : Nat) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ ¬ Prime x ∧ ¬ Prime y ∧
  ∀ u v, Factor x u → Factor y v → Nat.Coprime u v ∧ D < u*v

theorem prime_blank {p : Nat} (hp : Prime p) (d : Nat) : view d p = blank := by
  funext k
  apply propext
  constructor
  · rintro ⟨_,hlo,hlt,hdiv⟩
    have := hp.2 k hdiv
    omega
  · exact False.elim

theorem visible {x d : Nat} (h : view d x ≠ blank) :
    ∃ u, u ∣ d ∧ Factor x u := by
  apply Classical.byContradiction
  intro hn
  apply h
  funext k
  exact propext ⟨fun hk => hn ⟨k,hk⟩, False.elim⟩

theorem misses_side {D d x y : Nat} (h : Reserve D x y) (hd : 0 < d) (hle : d ≤ D) :
    view d x = blank ∨ view d y = blank := by
  by_cases hx : view d x = blank
  · exact Or.inl hx
  by_cases hy : view d y = blank
  · exact Or.inr hy
  obtain ⟨u,hu,hx'⟩ := visible hx
  obtain ⟨v,hv,hy'⟩ := visible hy
  obtain ⟨hcop,hgt⟩ := h.2.2.2.2 u v hx' hy'
  have := Nat.le_of_dvd hd (hcop.mul_dvd_of_dvd_of_dvd hu hv)
  omega

structure Switch (D : Nat) where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  ha : Prime a
  hb : Prime b
  usable : Reserve D x y

variable {D : Nat}

def before (s : Switch D) : List Row :=
  [(s.a,s.b), (s.x,s.y), (s.b,s.a), (s.y,s.x)]

def after (s : Switch D) : List Row :=
  [(s.a,s.y), (s.x,s.b), (s.y,s.a), (s.b,s.x)]

theorem columns (s : Switch D) :
    ((before s).map Prod.fst).Perm ((after s).map Prod.fst) ∧
    ((before s).map Prod.snd).Perm ((after s).map Prod.snd) := by
  exact ⟨.cons _ (.cons _ (.swap _ _ [])), .swap _ _ [s.a,s.x]⟩

theorem unchanged (s : Switch D) {d : Nat} (hd : 0 < d) (hle : d ≤ D) :
    ((before s).map (joint d)).Perm ((after s).map (joint d)) := by
  simp only [before, after, List.map_cons, List.map_nil, joint,
    prime_blank s.ha, prime_blank s.hb]
  rcases misses_side s.usable hd hle with hx | hy
  · rw [hx]
    exact .trans (.swap _ _ _) (.cons _ (.cons _ (.swap _ _ [])))
  · rw [hy]

theorem mixed (s : Switch D) : ∀ r ∈ after s, ¬ JointPrime r := by
  have hx := s.usable.2.2.1
  have hy := s.usable.2.2.2.1
  simp [after, JointPrime, hx, hy]

def original (ss : List (Switch D)) (rest : List Row) := ss.flatMap before ++ rest

def modified (ss : List (Switch D)) (rest : List Row) := ss.flatMap after ++ rest

theorem lift_perm {α : Type} (f : Row → α) (ss : List (Switch D)) (rest : List Row)
    (h : ∀ s : Switch D, ((before s).map f).Perm ((after s).map f)) :
    ((original ss rest).map f).Perm ((modified ss rest).map f) := by
  induction ss with
  | nil => exact List.Perm.refl _
  | cons s ss ih =>
    simpa only [original, modified, List.flatMap_cons, List.append_assoc, List.map_append]
      using (h s).append ih

/-- The same modified table works for every d, but the matching of its
observations to the original observations is allowed to depend on d. -/
theorem switch_table (ss : List (Switch D)) (rest : List Row)
    (hrest : ∀ r ∈ rest, ¬ JointPrime r) :
    ((original ss rest).map Prod.fst).Perm ((modified ss rest).map Prod.fst) ∧
    ((original ss rest).map Prod.snd).Perm ((modified ss rest).map Prod.snd) ∧
    (∀ d, 0 < d → d ≤ D →
      ((original ss rest).map (joint d)).Perm ((modified ss rest).map (joint d))) ∧
    (∀ r ∈ modified ss rest, ¬ JointPrime r) := by
  refine ⟨lift_perm _ ss rest (fun s => (columns s).1),
    lift_perm _ ss rest (fun s => (columns s).2),
    fun _ hd hle => lift_perm _ ss rest (fun s => unchanged s hd hle), ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨s,_,he⟩ := List.mem_flatMap.mp h
    exact mixed s _ he
  · exact hrest r h

end GoldbachSwitch

#print axioms GoldbachSwitch.misses_side
#print axioms GoldbachSwitch.unchanged
#print axioms GoldbachSwitch.switch_table

/-!
## An exact example at N = 332, D = 34

The true table contains all 329 ordered pairs (k, 332-k), 2 ≤ k ≤ 330.
The six switches below account for 24 rows, leaving 305 unchanged.
-/

namespace GoldbachSwitch.Example332

def clearBelow (n b : Nat) : Bool :=
  (List.range' 2 (b-2)).all fun j => n % j != 0

theorem no_small_divisor {n b : Nat} (h : clearBelow n b = true)
    {j : Nat} (hj : 2 ≤ j) (hd : j ∣ n) : b ≤ j := by
  by_cases e : b ≤ j
  · exact e
  have mem : j ∈ List.range' 2 (b-2) := List.mem_range'_1.mpr ⟨hj, by omega⟩
  exact False.elim (bne_iff_ne.mp (List.all_eq_true.mp h j mem) (Nat.mod_eq_zero_of_dvd hd))

theorem prime_of_clear {p : Nat} (hp : 2 ≤ p) (h : clearBelow p p = true) : Prime p := by
  refine ⟨hp, ?_⟩
  intro j hd
  have lo : j ≠ 0 := by
    intro e
    subst j
    simp at hd
    omega
  have hi := Nat.le_of_dvd (by omega : 0 < p) hd
  by_cases e : 2 ≤ j
  · exact Or.inr (Nat.le_antisymm hi (no_small_divisor h e hd))
  · exact Or.inl (by omega)

theorem factor_not_prime {n j : Nat} (h : Factor n j) : ¬Prime n := by
  rintro ⟨_,prime⟩
  obtain ⟨lo,lt,div⟩ := h
  have := prime j div
  omega

/-- The last two arguments i,j certify the least factors of x,y. -/
def makeSwitch (a b x y i j : Nat)
    (h : 2 ≤ a ∧ clearBelow a a = true ∧ 2 ≤ b ∧ clearBelow b b = true ∧
      2 ≤ i ∧ i < x ∧ x % i = 0 ∧ clearBelow x i = true ∧
      2 ≤ j ∧ j < y ∧ y % j = 0 ∧ clearBelow y j = true ∧
      Nat.gcd x y = 1 ∧ 34 < i*j) : Switch 34 := by
  obtain ⟨ha,ca,hb,cb,hi,ix,di,ci,hj,jy,dj,cj,cop,big⟩ := h
  have fx : Factor x i := ⟨hi,ix,Nat.dvd_of_mod_eq_zero di⟩
  have fy : Factor y j := ⟨hj,jy,Nat.dvd_of_mod_eq_zero dj⟩
  refine ⟨a,b,x,y,prime_of_clear ha ca,prime_of_clear hb cb,
    by omega,by omega,factor_not_prime fx,factor_not_prime fy,?_⟩
  rintro u v ⟨hu,_,du⟩ ⟨hv,_,dv⟩
  have gcd := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left u v) du)
    (Nat.dvd_trans (Nat.gcd_dvd_right u v) dv)
  rw [cop] at gcd
  exact ⟨Nat.eq_one_of_dvd_one gcd,
    Nat.lt_of_lt_of_le big (Nat.mul_le_mul (no_small_divisor ci hu du) (no_small_divisor cj hv dv))⟩

def six : List (Switch 34) :=
  [makeSwitch  19 313  85 247 5 13 (by decide +kernel),
   makeSwitch  61 271 145 187 5 11 (by decide +kernel),
   makeSwitch 103 229   9 323 3 17 (by decide +kernel),
   makeSwitch 109 223 111 221 3 13 (by decide +kernel),
   makeSwitch 139 193  33 299 3 13 (by decide +kernel),
   makeSwitch 151 181 115 217 5  7 (by decide +kernel)]

def actual : List Row := (List.range' 2 329).map fun k => (k,332-k)

def selected (r : Row) : Bool := ((six.flatMap before).map Prod.fst).contains r.1

def rest : List Row := actual.filter fun r => !(selected r)

theorem actual_spec (r : Row) :
    r ∈ actual ↔ 2 ≤ r.1 ∧ r.1 ≤ 330 ∧ r.2 = 332-r.1 := by
  rcases r with ⟨x,y⟩
  simp only [actual, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨k,⟨lo,hi⟩,rfl,rfl⟩
    exact ⟨lo,by omega,rfl⟩
  · rintro ⟨lo,hi,eq⟩
    exact ⟨x,⟨lo,by omega⟩,rfl,eq.symm⟩

set_option maxRecDepth 8192 in
theorem all_rows : actual.Perm (original six rest) := by
  have core : (actual.filter selected).Perm (six.flatMap before) := by decide +kernel
  exact (List.filter_append_perm selected actual).symm.trans (core.append_right rest)

def hasSmallFactor (n : Nat) : Bool :=
  (List.range' 2 17).any fun k => decide (k < n ∧ n % k = 0)

theorem small_factor_excludes {n : Nat} (h : hasSmallFactor n = true) : ¬ Prime n := by
  obtain ⟨k,hk,hdiv⟩ := List.any_eq_true.mp h
  have lo := (List.mem_range'_1.mp hk).1
  have f : k < n ∧ n % k = 0 := of_decide_eq_true hdiv
  exact factor_not_prime (j := k) ⟨lo, f.1, Nat.dvd_of_mod_eq_zero f.2⟩

set_option maxRecDepth 8192 in
theorem remaining : ∀ r ∈ rest, ¬ JointPrime r := by
  have ok : rest.all (fun r => hasSmallFactor r.1 || hasSmallFactor r.2) = true := by
    decide +kernel
  rintro r hr ⟨hp,hq⟩
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp ok r hr) with a | b
  · exact small_factor_excludes a hp
  · exact small_factor_excludes b hq

theorem genuine_pair : (19,313) ∈ actual ∧ JointPrime (19,313) := by
  refine ⟨(actual_spec _).mpr (by decide), ?_⟩
  exact ⟨prime_of_clear (by decide) (by decide +kernel),
    prime_of_clear (by decide) (by decide +kernel)⟩

/-- A single countermodel for all 34 tests. It fails the row-sum
requirement, so this is a limitation of those observations. -/
theorem countermodel :
    ∃ wrong : List Row,
      (actual.map Prod.fst).Perm (wrong.map Prod.fst) ∧
      (actual.map Prod.snd).Perm (wrong.map Prod.snd) ∧
      (∀ d, 0 < d → d ≤ 34 → (actual.map (joint d)).Perm (wrong.map (joint d))) ∧
      (∀ r ∈ wrong, ¬ JointPrime r) ∧
      (∃ r ∈ wrong, r.1+r.2 ≠ 332) := by
  obtain ⟨col₁,col₂,obs,none⟩ := switch_table six rest remaining
  refine ⟨modified six rest, (all_rows.map _).trans col₁, (all_rows.map _).trans col₂,
    fun d hd hle => (all_rows.map _).trans (obs d hd hle), none, ?_⟩
  refine ⟨(19,247),List.mem_append.mpr (Or.inl ?_),by decide⟩
  decide +kernel

end GoldbachSwitch.Example332

#print axioms GoldbachSwitch.Example332.actual_spec
#print axioms GoldbachSwitch.Example332.all_rows
#print axioms GoldbachSwitch.Example332.genuine_pair
#print axioms GoldbachSwitch.Example332.countermodel
