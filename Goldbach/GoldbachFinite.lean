import Std

/-!
# Exact finite deletion thresholds for Goldbach representations

For each suffix of the even integers from 4 to 1024 this file proves the
least number of primes one must forbid to leave some target without a
representation. All finite checks use kernel reduction. No precomputed
prime tables or external arithmetic oracles are needed.

This is a bounded theorem. It does not resolve binary Goldbach.
-/

namespace GoldbachFinite

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Represents (n : Nat) (forbidden : List Nat) : Prop :=
  ∃ p q, Prime p ∧ Prime q ∧ p + q = n ∧ p ∉ forbidden ∧ q ∉ forbidden

/-
For an even start n from 4 through 1024, record n gives one minimizing
target and the minimum number of unordered representations in that
suffix. The table is a conjectured certificate until checked below.
-/
def record (n : Nat) : Nat × Nat :=
  if n ≤ 12 then (12, 1) else
  if n ≤ 68 then (68, 2) else
  if n ≤ 128 then (128, 3) else
  if n ≤ 152 then (152, 4) else
  if n ≤ 188 then (188, 5) else
  if n ≤ 332 then (332, 6) else
  if n ≤ 398 then (398, 7) else
  if n ≤ 488 then (488, 9) else
  if n ≤ 632 then (632, 10) else
  if n ≤ 692 then (692, 11) else
  if n ≤ 992 then (992, 13) else
  if n ≤ 998 then (998, 17) else
  if n ≤ 1022 then (1022, 18) else (1024, 22)

def minimum (n : Nat) := (record n).2

def trial (n d : Nat) : Nat → Bool
  | 0 => true
  | k+1 => n % d != 0 && trial n (d+1) k

def passes (n : Nat) : Bool :=
  decide (2 ≤ n) && trial n 2 (min (n-2) 31)

/-- A bitmap of primes below the cutoff. -/
def bitmap : Nat → Nat
  | 0 => 0
  | k+1 => (if passes k then 2^k else 0) ||| bitmap k

def bits : Nat := bitmap 1025

theorem trial_spec (n d k : Nat) :
    trial n d k = true ↔ ∀ t, d ≤ t → t < d+k → ¬ t ∣ n := by
  induction k generalizing d with
  | zero =>
    simp only [trial, Nat.add_zero]
    exact ⟨fun _ t lo hi => by omega, fun _ => trivial⟩
  | succ k ih =>
    rw [trial, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨hd,rest⟩ t lo hi
      by_cases h : d = t
      · subst t
        exact fun e => hd (Nat.mod_eq_zero_of_dvd e)
      · exact rest t (by omega) (by omega)
    · intro h
      exact ⟨fun e => h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero e),
        fun t lo hi => h t (by omega) (by omega)⟩

/-- Every composite n ≤ 1024 has a proper divisor between 2 and 32. -/
theorem passes_spec {n : Nat} (hn : n ≤ 1024) : passes n = true ↔ Prime n := by
  rw [passes, Bool.and_eq_true, decide_eq_true_iff, trial_spec]
  constructor
  · rintro ⟨lo,trialOK⟩
    refine ⟨lo, ?_⟩
    have large : ∀ a : Nat, a ∣ n → a ≠ 1 → a ≠ n → 33 ≤ a := by
      intro a ha h₁ h₂
      have ha' := Nat.le_of_dvd (by omega : 0 < n) ha
      have pos : a ≠ 0 := by
        intro az
        subst a
        simp at ha
        omega
      by_cases h : 33 ≤ a
      · exact h
      · exact False.elim (trialOK a (by omega) (by omega) ha)
    intro a ha
    by_cases h : a = 1 ∨ a = n
    · exact h
    have la := large a ha (by omega) (by omega)
    obtain ⟨b,hab⟩ := ha
    have hb : b ∣ n := hab.symm ▸ Nat.dvd_mul_left b a
    have lb : 33 ≤ b := by
      apply large b hb
      · intro h₁
        rw [h₁, Nat.mul_one] at hab
        omega
      · intro h₂
        have := Nat.mul_le_mul la (Nat.le_refl b)
        omega
    have := Nat.mul_le_mul la lb
    omega
  · rintro ⟨lo,prime⟩
    exact ⟨lo, fun t a b ht => by have := prime t ht; omega⟩

theorem bitmap_spec (n k : Nat) :
    (bitmap k).testBit n = true ↔ n < k ∧ passes n = true := by
  induction k with
  | zero => simp [bitmap]
  | succ k ih =>
    rw [bitmap, Nat.testBit_or, Bool.or_eq_true, ih]
    split <;> simp only [Nat.testBit_two_pow, decide_eq_true_iff, Nat.zero_testBit] <;> grind

theorem bit_prime {n : Nat} (hn : n ≤ 1024) : bits.testBit n = true ↔ Prime n := by
  rw [bits, bitmap_spec, passes_spec hn, and_iff_right (show n < 1025 by omega)]

def smallPrimes := (List.range 513).filter bits.testBit

def hit (n p : Nat) : Bool := decide (p+p ≤ n) && bits.testBit (n-p)

/-- Each p represents the unordered pair (p, n-p), with p ≤ n-p. -/
def pairs (n : Nat) : List Nat := smallPrimes.filter (hit n)

theorem pairs_spec {n p : Nat} (hn : n ≤ 1024) :
    p ∈ pairs n ↔ Prime p ∧ Prime (n-p) ∧ p+p ≤ n := by
  simp only [pairs, smallPrimes, List.mem_filter, List.mem_range, hit, Bool.and_eq_true,
    decide_eq_true_iff, bit_prime (show n-p ≤ 1024 by omega)]
  constructor
  · rintro ⟨⟨h, hp⟩, bound, hq⟩
    exact ⟨(bit_prime (by omega : p ≤ 1024)).mp hp, hq, bound⟩
  · rintro ⟨hp, hq, bound⟩
    exact ⟨⟨by omega, (bit_prime (by omega : p ≤ 1024)).mpr hp⟩, bound, hq⟩

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  exact List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)

/-!
Count the pairs in parallel across all targets. A bit n set at level k
certifies at least k+1 representations of n. Inserting one row adds a
first hit to each column in its support and carries overlaps upwards.
Only the implication from a set bit to a lower bound is needed.
-/

def bump (row : Nat) : List Nat → List Nat
  | [] => []
  | b::bs => (b ||| row) :: bump (b &&& row) bs

/-- Shift right by p to discard possible partners q < p, then left by
2p to move each remaining bit from q-p to the sum p+q. -/
def rows : List Nat → List Nat
  | [] => List.replicate 22 0
  | p::ps => bump ((bits >>> p) <<< (p+p)) (rows ps)

def reached (n k : Nat) (levels : List Nat) : Prop :=
  (levels[k]?.getD 0).testBit n = true

theorem bump_source {n k row : Nat} {levels : List Nat}
    (h : reached n k (bump row levels)) :
    reached n k levels ∨
      (row.testBit n = true ∧ (k = 0 ∨ reached n (k-1) levels)) := by
  induction k generalizing row levels with
  | zero =>
    cases levels with
    | nil => simp [reached, bump] at h
    | cons b bs =>
      simp [reached, bump, Nat.testBit_or] at h ⊢
      exact h
  | succ k ih =>
    cases levels with
    | nil => simp [reached, bump] at h
    | cons b bs =>
      have h' : reached n k (bump (b &&& row) bs) := h
      rcases ih h' with old | ⟨src, prev⟩
      · exact Or.inl old
      rw [Nat.testBit_and, Bool.and_eq_true] at src
      refine Or.inr ⟨src.2, Or.inr ?_⟩
      cases k with
      | zero => exact src.1
      | succ j => exact prev.resolve_left (by omega)

theorem row_spec (n p : Nat) :
    ((bits >>> p) <<< (p+p)).testBit n = hit n p := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hit]
  by_cases h : p+p ≤ n
  · rw [show p + (n-(p+p)) = n-p by omega]
  · simp [h]

theorem reached_lower {n k : Nat} {ps : List Nat} (h : reached n k (rows ps)) :
    k < (ps.filter (hit n)).length := by
  induction ps generalizing k with
  | nil =>
    rw [reached, rows, List.getElem?_replicate] at h
    split at h <;> simp at h
  | cons p ps ih =>
    rw [rows] at h
    rw [List.filter_cons]
    rcases bump_source h with old | ⟨src, prev⟩
    · have := ih old
      split
      · rw [List.length_cons]; omega
      · exact this
    · rw [row_spec] at src
      rw [if_pos src, List.length_cons]
      rcases prev with hk | hk
      · omega
      · have := ih hk
        omega

/-- Check the bound for every target and the exact count at each
minimizer. Monotonicity and the fixed-point test link the rows together. -/
def checkRow (n : Nat) : Bool :=
  let m := (record n).1
  decide (n ≤ m ∧ m ≤ 1024 ∧ m % 2 = 0 ∧ 0 < minimum n ∧
    minimum n ≤ minimum (n+2) ∧ record m = record n ∧ (n = m → (pairs n).length = minimum n)) &&
    ((rows smallPrimes)[minimum n - 1]?.getD 0).testBit n

set_option maxRecDepth 8192 in
theorem checked : (List.range' 2 511).all (fun k => checkRow (2*k)) = true := by
  decide +kernel

theorem row_facts {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 1024) (even : n % 2 = 0) :
    n ≤ (record n).1 ∧ (record n).1 ≤ 1024 ∧ (record n).1 % 2 = 0 ∧
    0 < minimum n ∧ minimum n ≤ minimum (n+2) ∧
    record (record n).1 = record n ∧
    (n = (record n).1 → (pairs n).length = minimum n) ∧
    minimum n ≤ (pairs n).length := by
  have hk : n/2 ∈ List.range' 2 511 := by
    rw [List.mem_range']
    exact ⟨n/2-2, by omega, by omega⟩
  have h := List.all_eq_true.mp checked _ hk
  change checkRow (2*(n/2)) = true at h
  rw [show 2*(n/2) = n by omega] at h
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨a,b,c,d,e,f,g⟩,hits⟩ := h
  have lower : minimum n - 1 < (pairs n).length :=
    reached_lower (n := n) (k := minimum n - 1) (ps := smallPrimes) hits
  exact ⟨a,b,c,d,e,f,g,by omega⟩

theorem minimum_mono {a b : Nat} (lo : 4 ≤ a) (ha : a % 2 = 0)
    (hab : a ≤ b) (hi : b ≤ 1024) (hb : b % 2 = 0) : minimum a ≤ minimum b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a+2*k := ⟨(b-a)/2, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := ih (by omega) (by omega) (by omega)
    obtain ⟨_,_,_,_,h₁,_⟩ := row_facts (n := a+2*k) (by omega) (by omega) (by omega)
    rw [show a+2*(k+1) = a+2*k+2 by omega]
    exact Nat.le_trans h₀ h₁

theorem suffix_lower {a b : Nat} (lo : 4 ≤ a) (ha : a % 2 = 0)
    (hab : a ≤ b) (hi : b ≤ 1024) (hb : b % 2 = 0) :
    minimum a ≤ (pairs b).length := by
  have h := minimum_mono lo ha hab hi hb
  obtain ⟨_,_,_,_,_,_,_,lower⟩ := row_facts (by omega) hi hb
  exact Nat.le_trans h lower

theorem attains_minimum {a : Nat} (lo : 4 ≤ a) (hi : a ≤ 1024) (ha : a % 2 = 0) :
    a ≤ (record a).1 ∧ (record a).1 ≤ 1024 ∧ (record a).1 % 2 = 0 ∧
      (pairs (record a).1).length = minimum a := by
  obtain ⟨u,v,w,_,_,same,_⟩ := row_facts lo hi ha
  refine ⟨u,v,w,?_⟩
  obtain ⟨_,_,_,_,_,_,attain,_⟩ := row_facts (by omega) v w
  have := attain (by rw [same])
  rw [this, minimum, same]
  rfl

/-- A shorter list cannot hit every element of a duplicate-free list. -/
theorem escapes {xs ys : List Nat} (nd : xs.Nodup) (lt : ys.length < xs.length) :
    ∃ p, p ∈ xs ∧ p ∉ ys := by
  induction xs generalizing ys with
  | nil => simp at lt
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    by_cases hx : x ∈ ys
    · have hl : (ys.erase x).length < xs.length := by
        rw [List.length_erase_of_mem hx]
        rw [List.length_cons] at lt
        have hpos := List.length_pos_of_mem hx
        omega
      obtain ⟨p, hp, hq⟩ := ih nd.2 hl
      have ne : p ≠ x := fun h => nd.1 (h ▸ hp)
      rw [List.mem_erase_of_ne ne] at hq
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

/-- For fixed n each forbidden value d can spoil only the pair indexed
by min d (n-d). The forbidden list need not be prime or duplicate-free. -/
theorem survives {n : Nat} {forbidden : List Nat}
    (hn : n ≤ 1024) (h : forbidden.length < (pairs n).length) :
    Represents n forbidden := by
  let bad := forbidden.map (fun d => min d (n-d))
  have len : bad.length < (pairs n).length := by simpa [bad] using h
  obtain ⟨p, mem, avoid⟩ := escapes (pairs_nodup n) len
  obtain ⟨hp, hq, bound⟩ := (pairs_spec hn).mp mem
  refine ⟨p,n-p,hp,hq,by omega,?_,?_⟩
  · intro f
    exact avoid (List.mem_map.mpr ⟨p,f,by omega⟩)
  · intro f
    exact avoid (List.mem_map.mpr ⟨n-p,f,by omega⟩)

/-- Conversely, deleting all the smaller endpoints blocks n. -/
theorem blocked {n : Nat} (hn : n ≤ 1024) : ¬ Represents n (pairs n) := by
  rintro ⟨p,q,hp,hq,eq,ap,aq⟩
  by_cases h : p ≤ q
  · exact ap ((pairs_spec hn).mpr ⟨hp, by rw [show n-p = q by omega]; exact hq, by omega⟩)
  · exact aq ((pairs_spec hn).mpr ⟨hq, by rw [show n-q = p by omega]; exact hp, by omega⟩)

/-- Any list of fewer than minimum a forbidden values leaves every even
target in [a,1024] representable as the sum of two remaining primes. -/
theorem resilient {a n : Nat} (lo : 4 ≤ a) (ha : a % 2 = 0)
    (an : a ≤ n) (hi : n ≤ 1024) (hn : n % 2 = 0)
    (forbidden : List Nat) (few : forbidden.length < minimum a) :
    Represents n forbidden :=
  survives hi (Nat.lt_of_lt_of_le few (suffix_lower lo ha an hi hn))

/-- For each even start in the range, a list of exactly minimum a
distinct primes suffices to break one target in the suffix. -/
theorem sharp {a : Nat} (lo : 4 ≤ a) (hi : a ≤ 1024) (ha : a % 2 = 0) :
    ∃ n forbidden, a ≤ n ∧ n ≤ 1024 ∧ n % 2 = 0 ∧
      List.Nodup forbidden ∧ (∀ p ∈ forbidden, Prime p) ∧
      forbidden.length = minimum a ∧ ¬ Represents n forbidden := by
  obtain ⟨u,v,w,best⟩ := attains_minimum lo hi ha
  exact ⟨_, _, u, v, w, pairs_nodup _, fun _ hp => ((pairs_spec v).mp hp).1,
    best, blocked v⟩

theorem goldbach_to_1024 {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 1024) (hn : n % 2 = 0) :
    ∃ p q, Prime p ∧ Prime q ∧ p + q = n := by
  obtain ⟨p,q,hp,hq,e,_⟩ := resilient (a := 4) (by decide) (by decide) lo hi hn [] (by decide)
  exact ⟨p,q,hp,hq,e⟩

theorem remove_twelve {n : Nat} (lo : 694 ≤ n) (hi : n ≤ 1024) (hn : n % 2 = 0)
    (forbidden : List Nat) (few : forbidden.length ≤ 12) : Represents n forbidden :=
  resilient (a := 694) (by decide) (by decide) lo hi hn forbidden
    (show forbidden.length < 13 by omega)

theorem thirteen_block_992 : (pairs 992).length = 13 ∧ ¬ Represents 992 (pairs 992) := by
  have h := attains_minimum (a := 694) (by decide) (by decide) (by decide)
  exact ⟨h.2.2.2, blocked (by decide)⟩

end GoldbachFinite

#print axioms GoldbachFinite.checked
#print axioms GoldbachFinite.pairs_spec
#print axioms GoldbachFinite.goldbach_to_1024
#print axioms GoldbachFinite.resilient
#print axioms GoldbachFinite.sharp
#print axioms GoldbachFinite.remove_twelve
#print axioms GoldbachFinite.thirteen_block_992
