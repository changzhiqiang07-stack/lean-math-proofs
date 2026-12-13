import Std

/-!
# Removing summands from a binary additive basis

We work with arbitrary predicates A on the natural numbers. For a fixed sum,
the number of unordered representations is exactly the minimum number of
elements to remove to destroy all representations, including the diagonal.

The main theorem uses this observation at infinitely many scales. It gives an
equivalence, not an unconditional lower bound for prime representations.
-/

namespace GoldbachRobust
noncomputable section
open Classical

abbrev Family := Nat → Prop

def mark (P : Prop) : Nat := if P then 1 else 0

/-- Number of members in [0,n). -/
def tally (P : Family) : Nat → Nat
  | 0 => 0
  | n+1 => tally P n + mark (P n)

theorem shift (P : Family) (n : Nat) :
    tally P (n+1) = mark (P 0) + tally (fun i => P (i+1)) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally.eq_2 P (n+1), ih, tally.eq_2 (fun i => P (i+1)) n, Nat.add_assoc]

theorem reflect_tally (P : Family) (n : Nat) :
    tally (fun i => P (n-1-i)) n = tally P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift, Nat.add_sub_cancel, Nat.sub_zero, tally.eq_2 P n, Nat.add_comm]
    have h : (fun i => P (n-(i+1))) = (fun i => P (n-1-i)) := by
      funext i
      rw [show n-(i+1) = n-1-i by omega]
    rw [h, ih]

theorem tally_le (P : Family) (n : Nat) : tally P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally]
    unfold mark
    split <;> omega

theorem tally_mono (P : Family) {m n : Nat} (h : m ≤ n) : tally P m ≤ tally P n := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [tally.eq_2 P n]
      omega

theorem tally_pos (P : Family) {j n : Nat} (hj : j < n) (hp : P j) :
    1 ≤ tally P n := by
  apply Nat.le_trans _ (tally_mono P hj)
  rw [tally, mark, if_pos hp]
  omega

theorem cover (P Q R : Family) (n : Nat)
    (h : ∀ i, i < n → P i → Q i ∨ R i) : tally P n ≤ tally Q n + tally R n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := h n (by omega)
    rw [tally.eq_2 P n, tally.eq_2 Q n, tally.eq_2 R n]
    unfold mark
    split <;> split <;> split <;> grind

theorem split_count (P Q : Family) (n : Nat) :
    tally (fun i => P i ∧ Q i) n + tally (fun i => P i ∧ ¬ Q i) n = tally P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally]
    by_cases h : Q n <;> simp [h, mark] at ih ⊢ <;> omega

/-- The larger summand determines an unordered pair uniquely. -/
def High (A : Family) (N q : Nat) : Prop :=
  A q ∧ ∃ p, A p ∧ p ≤ q ∧ p+q = N

def reps (A : Family) (N : Nat) : Nat := tally (High A N) (N+1)

def Survives (A D : Family) (N : Nat) : Prop :=
  ∃ p q, A p ∧ A q ∧ ¬ D p ∧ ¬ D q ∧ p+q = N

theorem erase_high (A : Family) (N : Nat) : ¬ Survives A (High A N) N := by
  rintro ⟨p,q,hp,hq,np,nq,e⟩
  by_cases h : p ≤ q
  · exact nq ⟨hq,p,hp,h,e⟩
  · exact np ⟨hp,q,hq,by omega,by omega⟩

theorem minimum_deletions (A D : Family) (N : Nat) (h : ¬ Survives A D N) :
    reps A N ≤ tally D (N+1) := by
  let right : Family := fun i => N ≤ 2*i
  let leftD : Family := fun i => D i ∧ ¬ right i
  have hc : reps A N ≤ tally (fun i => D i ∧ right i) (N+1) +
      tally (fun i => leftD (N+1-1-i)) (N+1) := by
    apply cover
    rintro q _ ⟨hq,p,hp,hle,e⟩
    by_cases hd : D q
    · exact Or.inl ⟨hd, by unfold right; omega⟩
    have hdp : D p := by
      apply Classical.byContradiction
      intro hn
      exact h ⟨p,q,hp,hq,hn,hd,e⟩
    have hpq : p ≠ q := by intro he; exact hd (he ▸ hdp)
    apply Or.inr
    rw [show N+1-1-q = p by omega]
    exact ⟨hdp, by unfold right; omega⟩
  rw [reflect_tally] at hc
  exact Nat.le_trans hc (Nat.le_of_eq (split_count D right (N+1)))

theorem total_le (P : Family) (M : Nat) (h : ∀ j, P j → j < M) (x : Nat) :
    tally P x ≤ tally P M := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih =>
    by_cases hx : x < M
    · exact tally_mono P hx
    · have h0 : ¬ P x := fun hp => hx (h x hp)
      rw [tally, mark, if_neg h0, Nat.add_zero]
      exact ih

/-- A positive lower bound in units of w, for all sufficiently large even targets. -/
def Lower (A : Family) (w : Nat → Nat) : Prop :=
  ∃ K B : Nat, ∀ m ≥ B, w (2*m) ≤ K * reps A (2*m)

/-- D has counting function o(w(x)) as x tends to infinity. -/
def Small (D : Family) (w : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ B : Nat, ∀ x ≥ B, k * tally D (x+1) < w x

def Robust (A : Family) (w : Nat → Nat) : Prop :=
  ∀ D : Family, (∀ p, D p → A p) → Small D w →
    ∃ B : Nat, ∀ m ≥ B, Survives A D (2*m)

theorem lower_implies_robust (A : Family) (w : Nat → Nat) (h : Lower A w) :
    Robust A w := by
  obtain ⟨K,B,hB⟩ := h
  intro D _ hs
  obtain ⟨M,hM⟩ := hs K
  refine ⟨B+M, ?_⟩
  intro m hm
  apply Classical.byContradiction
  intro hno
  have hf := Nat.mul_le_mul_left K (minimum_deletions A D (2*m) hno)
  exact Nat.not_le_of_lt (hM (2*m) (by omega)) (Nat.le_trans (hB m (by omega)) hf)

/-- For x at least the half-sum, w(x) controls the scale at the target. -/
def Regular (w : Nat → Nat) : Prop :=
  (∀ x, 0 < w x) ∧ ∃ C : Nat, 0 < C ∧ ∀ n x, n ≤ x → w (2*n) ≤ C * w x

theorem robust_positive (A : Family) (w : Nat → Nat)
    (hw : ∀ x, 0 < w x) (hr : Robust A w) :
    ∃ B : Nat, ∀ m ≥ B, 1 ≤ reps A (2*m) := by
  let empty : Family := fun _ => False
  have he : ∀ n, tally empty n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [tally, ih, empty, mark] at *
  have hs : Small empty w := by
    intro k
    exact ⟨0, fun x _ => by rw [he, Nat.mul_zero]; exact hw x⟩
  obtain ⟨B,hB⟩ := hr empty (fun _ hf => False.elim hf) hs
  refine ⟨B, ?_⟩
  intro m hm
  obtain ⟨p,q,hp,hq,_,_,e⟩ := hB m hm
  by_cases h : p ≤ q
  · exact tally_pos (High A (2*m)) (show q < 2*m+1 by omega) ⟨hq,p,hp,h,e⟩
  · exact tally_pos (High A (2*m)) (show p < 2*m+1 by omega) ⟨hp,q,hq,by omega,by omega⟩

/-- Failing the uniform lower bound allows an arbitrarily cheap next cut.
The term 2*t+1 pays for *all* possible deletions up to the preceding target. -/
theorem cheap_step (A : Family) (w : Nat → Nat) (C : Nat)
    (hpos : ∃ B : Nat, ∀ m ≥ B, 1 ≤ reps A (2*m)) (hl : ¬ Lower A w) (i t : Nat) :
    ∃ m, t < m ∧ C * (i+1) * (2*t+1 + reps A (2*m)) < w (2*m) := by
  obtain ⟨B,hB⟩ := hpos
  let K := C * (i+1) * (2*t+1 + 1)
  have hex : ∃ m ≥ B+t+1, K * reps A (2*m) < w (2*m) := by
    apply Classical.byContradiction
    intro hn
    exact hl ⟨K,B+t+1,fun m hm => Nat.le_of_not_lt (fun h => hn ⟨m,hm,h⟩)⟩
  obtain ⟨m,hm,hm'⟩ := hex
  refine ⟨m,by omega, Nat.lt_of_le_of_lt ?_ hm'⟩
  unfold K
  rw [Nat.mul_assoc (C * (i+1)), Nat.add_mul, Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (hB m (by omega))) _)

/-- Select targets of successively lower relative cost. -/
theorem cheap_sequence (A : Family) (w : Nat → Nat) (C : Nat)
    (hpos : ∃ B : Nat, ∀ m ≥ B, 1 ≤ reps A (2*m)) (hl : ¬ Lower A w) :
    ∃ s : Nat → Nat, ∀ i, s i < s (i+1) ∧
      C * (i+1) * (2*s i+1 + reps A (2*s (i+1))) < w (2*s (i+1)) := by
  let step := cheap_step A w C hpos hl
  let s : Nat → Nat := Nat.rec 0 (fun i t => Classical.choose (step i t))
  exact ⟨s,fun i => Classical.choose_spec (step i (s i))⟩

theorem increasing {s : Nat → Nat} (hs : ∀ i, s i < s (i+1)) {i j : Nat}
    (hij : i ≤ j) : s i ≤ s j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hs j))

theorem index_le {s : Nat → Nat} (hs : ∀ i, s i < s (i+1)) (i : Nat) : i ≤ s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (hs i)

/-- Find the last selected half-sum not greater than x. -/
theorem bracket {s : Nat → Nat} (hs : ∀ i, s i < s (i+1)) {k x : Nat} (hk : s k ≤ x) :
    ∃ j ≥ k, s j ≤ x ∧ x < s (j+1) := by
  have search : ∀ d i : Nat, s i ≤ x → x < i+d → ∃ j ≥ i, s j ≤ x ∧ x < s (j+1) := by
    intro d
    induction d with
    | zero =>
      intro i hi hx
      have := index_le hs i
      omega
    | succ d ih =>
      intro i hi hx
      by_cases h : x < s (i+1)
      · exact ⟨i,Nat.le_refl _,hi,h⟩
      obtain ⟨j,hj,h1,h2⟩ := ih (i+1) (by omega) (by omega)
      exact ⟨j,by omega,h1,h2⟩
  exact search (x+1) k hk (by omega)

def cuts (A : Family) (s : Nat → Nat) : Family :=
  fun q => ∃ i, High A (2*s (i+1)) q

theorem cut_bound (A : Family) {s : Nat → Nat} (hs : ∀ i, s i < s (i+1))
    (i x : Nat) (hx : x < s (i+1+1)) :
    tally (cuts A s) (x+1) ≤ 2*s i+1 + reps A (2*s (i+1)) := by
  let old : Family := fun q => q < 2*s i+1
  let now := High A (2*s (i+1))
  have hc : tally (cuts A s) (x+1) ≤ tally old (x+1) + tally now (x+1) := by
    apply cover
    rintro q hq ⟨j,hh⟩
    by_cases e : j = i
    · subst j; exact Or.inr hh
    obtain ⟨_,p,_,hp,he⟩ := hh
    by_cases h : j < i
    · have := increasing hs (show j+1 ≤ i by omega)
      exact Or.inl (show q < 2*s i+1 by omega)
    · have := increasing hs (show i+1+1 ≤ j+1 by omega)
      omega
  have ho := total_le old (2*s i+1) (fun _ h => h) (x+1)
  have hn := total_le now (2*s (i+1)+1) (by
    rintro q ⟨_,p,_,_,he⟩
    omega) (x+1)
  exact Nat.le_trans hc (Nat.add_le_add (Nat.le_trans ho (tally_le _ _)) hn)

theorem sparse_cuts (A : Family) (w : Nat → Nat) {C : Nat}
    (hd : ∀ n x, n ≤ x → w (2*n) ≤ C * w x)
    {s : Nat → Nat} (hs : ∀ i, s i < s (i+1) ∧
      C * (i+1) * (2*s i+1 + reps A (2*s (i+1))) < w (2*s (i+1))) :
    Small (cuts A s) w := by
  intro k
  refine ⟨s (k+1), ?_⟩
  intro x hx
  have hi : ∀ i, s i < s (i+1) := fun i => (hs i).1
  obtain ⟨j,hj,hl,hu⟩ := bracket hi hx
  cases j with
  | zero => omega
  | succ i =>
    have hc := cut_bound A hi i x hu
    have hf := Nat.mul_le_mul (Nat.mul_le_mul_left C (show k ≤ i+1 by omega)) hc
    have hlt := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hf (hs i).2) (hd _ x hl)
    rw [Nat.mul_assoc] at hlt
    exact Nat.lt_of_not_ge (fun hge => Nat.not_le_of_lt hlt (Nat.mul_le_mul_left C hge))

theorem robust_implies_lower (A : Family) (w : Nat → Nat) (hw : Regular w)
    (hr : Robust A w) : Lower A w := by
  apply Classical.byContradiction
  intro hl
  obtain ⟨hw0,C,_,hd⟩ := hw
  obtain ⟨s,hs⟩ := cheap_sequence A w C (robust_positive A w hw0 hr) hl
  have subset : ∀ q, cuts A s q → A q := by
    rintro q ⟨_,hq,_⟩
    exact hq
  obtain ⟨B,hB⟩ := hr (cuts A s) subset (sparse_cuts A w hd hs)
  have hu := index_le (s := s) (fun i => (hs i).1) (B+1)
  obtain ⟨p,q,hp,hq,np,nq,e⟩ := hB (s (B+1)) (by omega)
  exact erase_high A (2*s (B+1)) ⟨p,q,hp,hq,fun h => np ⟨B,h⟩,fun h => nq ⟨B,h⟩,e⟩

/-- The quantifier "for each deletion set, eventually" is enough.
No uniform threshold in the deletion set is taken as a hypothesis. -/
theorem robustness_iff (A : Family) (w : Nat → Nat) (hw : Regular w) :
    Robust A w ↔ Lower A w :=
  ⟨robust_implies_lower A w hw, lower_implies_robust A w⟩

/-! ## A concrete scale of order x / log² x

Integer division truncates. Taking the running maximum makes the small
downward jumps at powers of two harmless. The analytic comparison with
real logarithms is explained separately in the accompanying text.
-/

def denom (n : Nat) : Nat := (n.log2 + 1)^2

def weight : Nat → Nat
  | 0 => 1
  | n+1 => max (weight n) ((n+1) / denom (n+1) + 1)

theorem weight_max (x b : Nat) :
    weight x ≤ b ↔ ∀ j ≤ x, j / denom j + 1 ≤ b := by
  induction x with
  | zero => simp [weight]
  | succ x ih =>
    rw [weight, Nat.max_le, ih]
    constructor
    · rintro ⟨h,hx⟩ j hj
      by_cases he : j = x+1
      · exact he.symm ▸ hx
      · exact h j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩

theorem denom_pos (x : Nat) : 0 < denom x := by
  rw [denom, Nat.pow_two]
  exact Nat.mul_pos (by omega) (by omega)

theorem denom_mono {a b : Nat} (h : a ≤ b) : denom a ≤ denom b := by
  have le : a.log2 ≤ b.log2 := by
    by_cases ha : a = 0
    · subst a; exact Nat.zero_le _
    have hb : b ≠ 0 := by omega
    apply Nat.le_of_not_lt
    intro hc
    exact Nat.not_le_of_lt ((Nat.log2_lt hb).mp hc) (Nat.le_trans (Nat.log2_self_le ha) h)
  rw [denom, denom, Nat.pow_two, Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem regular_weight : Regular weight := by
  have bound (x j : Nat) (h : j ≤ x) : j / denom j + 1 ≤ weight x :=
    (weight_max x (weight x)).mp (Nat.le_refl _) j h
  refine ⟨fun x => Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (bound x x (Nat.le_refl _)),
    2, by decide, ?_⟩
  intro n x h
  apply (weight_max (2*n) (2*weight x)).mpr
  intro j hj
  let a := j / 2
  have ha : a ≤ x := by unfold a; omega
  have hd := denom_mono (show a ≤ j by unfold a; omega)
  have hdiv : a < weight x * denom a :=
    (Nat.div_lt_iff_lt_mul (denom_pos a)).mp (bound x a ha)
  have hmul := Nat.mul_le_mul_left (weight x) hd
  apply (Nat.div_lt_iff_lt_mul (denom_pos j)).mpr
  rw [Nat.mul_assoc]
  unfold a at *
  omega

def Prime (q : Nat) : Prop := 2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

/-- Neither side of this equivalence is asserted unconditionally. -/
theorem prime_robustness_iff : Robust Prime weight ↔ Lower Prime weight :=
  robustness_iff Prime weight regular_weight

end
end GoldbachRobust

#print axioms GoldbachRobust.erase_high
#print axioms GoldbachRobust.minimum_deletions
#print axioms GoldbachRobust.sparse_cuts
#print axioms GoldbachRobust.robustness_iff
#print axioms GoldbachRobust.regular_weight
#print axioms GoldbachRobust.prime_robustness_iff
