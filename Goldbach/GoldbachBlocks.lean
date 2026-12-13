import Std

/-!
# Small deletion sets for blocks of even sums

For a finite list of candidates, count unordered pairs, including the diagonal.
Each pair can hit at most one block. In a least-loaded block it suffices to
remove the larger summands. This argument concerns a *modified* candidate set
and gives no counterexample to Goldbach's conjecture.
-/

namespace GoldbachBlocks

private theorem split_length {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter (fun x => !(f x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

/-- Among K disjoint classes one has at most a 1/K share of the input. -/
theorem light_class {α : Type} (f : Nat → α → Bool)
    (disjoint : ∀ i j x, f i x = true → f j x = true → i = j)
    (xs : List α) (K : Nat) (hK : 0 < K) :
    ∃ i < K, K * (xs.filter (f i)).length ≤ xs.length := by
  induction K generalizing xs with
  | zero => omega
  | succ k ih =>
    by_cases h : (k+1) * (xs.filter (f k)).length ≤ xs.length
    · exact ⟨k, by omega, h⟩
    have hk : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro h0
      subst k
      rw [Nat.one_mul] at h
      exact h (List.length_filter_le _ _)
    let rest := xs.filter (fun x => !(f k x))
    have split : (xs.filter (f k)).length + rest.length = xs.length :=
      split_length (f k) xs
    obtain ⟨i, hi, small⟩ := ih rest hk
    have keep : rest.filter (f i) = xs.filter (f i) := by
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      cases hi' : f i x with
      | false => simp
      | true =>
        have hn : f k x ≠ true := fun hx => (Nat.ne_of_lt hi) (disjoint i k x hi' hx)
        simp [hn]
    rw [keep] at small
    rw [Nat.succ_mul] at h
    have hcmp : k * (xs.filter (f i)).length ≤ k * (xs.filter (f k)).length := by
      omega
    have := Nat.le_of_mul_le_mul_left hcmp hk
    refine ⟨i, by omega, ?_⟩
    rw [Nat.succ_mul]
    omega

/-- Remove duplicate values without increasing the length. -/
private theorem unique_values (xs : List Nat) :
    ∃ ys : List Nat, ys.Nodup ∧ ys.length ≤ xs.length ∧ ∀ d, d ∈ ys ↔ d ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hn, hl, hm⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys, hn, by simp; omega, ?_⟩
      intro d
      rw [List.mem_cons, ← hm]
      exact ⟨Or.inr, fun hd => hd.elim (fun e => e.symm ▸ h) id⟩
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨h, hn⟩, by simpa using hl, ?_⟩
      intro d
      simp only [List.mem_cons, hm]

/-- One ordered-by-position representative for each pair of list positions
with the first position at most the second, including each diagonal pair. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (x :: xs).map (fun y => (x,y)) ++ pairs xs

theorem pairs_length (A : List Nat) :
    2 * (pairs A).length = A.length * (A.length + 1) := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons]
    rw [Nat.mul_add, ih]
    grind only

private theorem pair_members {A : List Nat} {p q : Nat} (h : (p,q) ∈ pairs A) :
    p ∈ A ∧ q ∈ A := by
  induction A with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    rw [pairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      cases he
      exact ⟨List.mem_cons_self, hy⟩
    · obtain ⟨hp, hq⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hq⟩

private theorem pair_present {A : List Nat} {p q : Nat} (hp : p ∈ A) (hq : q ∈ A) :
    (p,q) ∈ pairs A ∨ (q,p) ∈ pairs A := by
  induction A with
  | nil => simp at hp
  | cons x xs ih =>
    rw [pairs, List.mem_append, List.mem_append]
    have hp' := List.mem_cons.mp hp
    have hq' := List.mem_cons.mp hq
    rcases hp' with rfl | hp'
    · exact .inl (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩))
    rcases hq' with rfl | hq'
    · exact .inr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
    exact (ih hp' hq').imp Or.inr Or.inr

/-- Membership in the i-th block of L consecutive even integers. -/
def hits (X L i : Nat) (pq : Nat × Nat) : Bool :=
  let n := pq.1 + pq.2
  decide (n % 2 = 0 ∧ 2 * (X + i*L) ≤ n ∧ n < 2 * (X + i*L + L))

theorem hits_iff {X L i p q : Nat} :
    hits X L i (p,q) = true ↔ ∃ t < L, p+q = 2 * (X + i*L + t) := by
  simp only [hits, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨(p+q)/2 - (X+i*L), by omega, by omega⟩
  · rintro ⟨t, ht, he⟩
    omega

theorem hits_disjoint (X L i j : Nat) (pq : Nat × Nat)
    (hi : hits X L i pq = true) (hj : hits X L j pq = true) : i = j := by
  obtain ⟨p,q⟩ := pq
  obtain ⟨t, ht, he⟩ := hits_iff.mp hi
  obtain ⟨u, hu, hf⟩ := hits_iff.mp hj
  have no : ∀ a b : Nat, a < b → a*L + L ≤ b*L := by
    intro a b hab
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L hab
  by_cases h : i < j
  · have := no i j h
    omega
  by_cases h' : j < i
  · have := no j i h'
    omega
  omega

/-- One larger summand for each representation, before removing duplicates. -/
def largerEnds (A : List Nat) (X L i : Nat) : List Nat :=
  ((pairs A).filter (hits X L i)).map (fun pq => max pq.1 pq.2)

private theorem larger_end_present {A : List Nat} {X L i p q t : Nat}
    (hp : p ∈ A) (hq : q ∈ A) (ht : t < L) (he : p+q = 2 * (X+i*L+t)) :
    max p q ∈ largerEnds A X L i := by
  apply List.mem_map.mpr
  rcases pair_present hp hq with h | h
  · exact ⟨(p,q), List.mem_filter.mpr ⟨h, hits_iff.mpr ⟨t, ht, he⟩⟩, rfl⟩
  · exact ⟨(q,p), List.mem_filter.mpr ⟨h, hits_iff.mpr ⟨t, ht, by omega⟩⟩,
      Nat.max_comm _ _⟩

theorem mem_largerEnds {A : List Nat} {X L i d : Nat} :
    d ∈ largerEnds A X L i ↔
      d ∈ A ∧ X ≤ d ∧ ∃ p ∈ A, p ≤ d ∧ ∃ t < L, p+d = 2 * (X+i*L+t) := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩, hpq, he⟩ := List.mem_map.mp h
    change max p q = d at he
    obtain ⟨hm, hhit⟩ := List.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := pair_members hm
    obtain ⟨t, ht, hs⟩ := hits_iff.mp hhit
    rcases Nat.le_total p q with hle | hle
    · have hd : d = q := by omega
      rw [hd]
      exact ⟨hq, by omega, p, hp, hle, t, ht, hs⟩
    · have hd : d = p := by omega
      rw [hd]
      exact ⟨hp, by omega, q, hq, hle, t, ht, by omega⟩
  · rintro ⟨hd, _, p, hp, hle, t, ht, hs⟩
    have h := larger_end_present hp hd ht hs
    rwa [Nat.max_eq_right hle] at h

/-- A positive number K of disjoint blocks always has one whose entire
even target set can be removed from the sumset by deleting at most
|A| (|A| + 1) / (2 K) distinct elements. Every deleted value is an actual
larger summand in that block and is at least X. The list A can have duplicates. -/
theorem delete_block (A : List Nat) (X L K : Nat) (hK : 0 < K) :
    ∃ i < K, ∃ D : List Nat,
      D.Nodup ∧ 2*K*D.length ≤ A.length * (A.length + 1) ∧
      (∀ d, d ∈ D ↔
        d ∈ A ∧ X ≤ d ∧ ∃ p ∈ A, p ≤ d ∧ ∃ t < L, p+d = 2 * (X+i*L+t)) ∧
      (∀ t < L, ∀ p ∈ A, ∀ q ∈ A, p ∉ D → q ∉ D → p+q ≠ 2 * (X+i*L+t)) := by
  obtain ⟨i, hi, hsmall⟩ := light_class (hits X L) (hits_disjoint X L) (pairs A) K hK
  obtain ⟨D, hd, hlen, hm⟩ := unique_values (largerEnds A X L i)
  refine ⟨i, hi, D, hd, ?_, fun d => (hm d).trans mem_largerEnds, ?_⟩
  · rw [largerEnds, List.length_map] at hlen
    rw [Nat.mul_assoc, ← pairs_length]
    exact Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.mul_le_mul_left K hlen) hsmall)
  · intro t ht p hp q hq np nq he
    have h := (hm _).mpr (larger_end_present hp hq ht he)
    rcases Nat.le_total p q with hle | hle
    · rw [Nat.max_eq_right hle] at h
      exact nq h
    · rw [Nat.max_eq_left hle] at h
      exact np h

end GoldbachBlocks

#print axioms GoldbachBlocks.light_class
#print axioms GoldbachBlocks.pairs_length
#print axioms GoldbachBlocks.hits_iff
#print axioms GoldbachBlocks.hits_disjoint
#print axioms GoldbachBlocks.mem_largerEnds
#print axioms GoldbachBlocks.delete_block
