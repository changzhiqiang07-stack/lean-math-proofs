import Std

/-!
Elementary cellular automaton 79 on the full integer line.
No hypotheses on the support of the row until the finite-seed section.
-/
namespace Rule79

abbrev Row := Int → Bool

def localRule (l c r : Bool) : Bool := !l || (c && !r)

theorem table :
    [localRule true true true, localRule true true false,
     localRule true false true, localRule true false false,
     localRule false true true, localRule false true false,
     localRule false false true, localRule false false false] =
    [false, true, false, false, true, true, true, true] := by decide

def step (s : Row) (i : Int) : Bool := localRule (s (i - 1)) (s i) (s (i + 1))

def run (s : Row) : Nat → Row
  | 0 => s
  | t + 1 => step (run s t)

theorem run_add (s : Row) (u t : Nat) : run (run s u) t = run s (u + t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg step ih

def Wall (s : Row) (j : Int) : Prop := s j = true ∧ s (j + 1) = false

theorem Wall.step {s : Row} {j : Int} (h : Wall s j) : Wall (Rule79.step s) j := by
  simp [Wall, Rule79.step, localRule, h.1, h.2]

theorem Wall.always {s : Row} {j : Int} (h : Wall s j) (t : Nat) : Wall (run s t) j := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

theorem Wall.right {s : Row} {j : Int} (h : Wall s j) : Rule79.step s (j + 2) = true := by
  simp [Rule79.step, localRule, show j + 2 - 1 = j + 1 by omega, h.2]

theorem Wall.propagate {s : Row} {j : Int} (h : Wall s j) :
    Wall (run s 2) (j + 2) ∨ Wall (run s 2) (j + 3) := by
  let x := Rule79.step s
  have h1 : x (j + 1) = false := h.step.2
  have h2 : x (j + 2) = true := h.right
  cases h3 : x (j + 3) with
  | false => exact .inl (Wall.step (s := x) ⟨h2, by rwa [show j + 2 + 1 = j + 3 by omega]⟩)
  | true =>
    cases h4 : x (j + 4) with
    | false => exact .inr (Wall.step (s := x) ⟨h3, by rwa [show j + 3 + 1 = j + 4 by omega]⟩)
    | true =>
      left
      change Wall (Rule79.step x) (j + 2)
      unfold Wall
      rw [show j + 2 + 1 = j + 3 by omega]
      simp [Rule79.step, localRule, show j + 2 - 1 = j + 1 by omega,
        show j + 3 - 1 = j + 2 by omega, show j + 3 + 1 = j + 4 by omega, h1, h2, h3, h4]

def FixedFrom (s : Row) (i : Int) (T : Nat) : Prop :=
  ∃ c, ∀ t : Nat, T ≤ t → run s t i = c

theorem Wall.freeze {s : Row} {j : Int} (h : Wall s j) (d : Nat) :
    FixedFrom s (j + (d : Int)) (d - 1) := by
  induction d using Nat.strongRecOn generalizing s j with
  | ind d ih =>
    match d with
    | 0 => exact ⟨true, fun t _ => by simpa using (h.always t).1⟩
    | 1 => exact ⟨false, fun t _ => (h.always t).2⟩
    | 2 =>
      refine ⟨true, ?_⟩
      rintro (_ | t) ht
      · omega
      · exact (h.always t).right
    | d + 3 =>
      have bridge (k : Nat) (hk : k = 2 ∨ k = 3)
          (w : Wall (run s 2) (j + (k : Int))) :
          FixedFrom s (j + ((d + 3 : Nat) : Int)) (d + 3 - 1) := by
        obtain ⟨c, hc⟩ := ih (d + 3 - k) (by omega) w
        refine ⟨c, fun t ht => ?_⟩
        have e := hc (t - 2) (by omega)
        rw [run_add, show 2 + (t - 2) = t by omega,
          show j + (k : Int) + ((d + 3 - k : Nat) : Int) = j + ((d + 3 : Nat) : Int) by omega] at e
        exact e
      exact h.propagate.elim (bridge 2 (.inl rfl)) (bridge 3 (.inr rfl))

private theorem flip_table (a b c d : Bool)
    (ab : ¬ (a = true ∧ b = false))
    (bc : ¬ (b = true ∧ c = false))
    (cd : ¬ (c = true ∧ d = false))
    (yz : ¬ (localRule a b c = true ∧ localRule b c d = false))
    (e : Bool) (ze : ¬ (localRule b c d = true ∧ e = false)) :
    localRule (localRule a b c) (localRule b c d) e = !(localRule b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [localRule]


def Clear (s : Row) (i : Int) : Prop := ∀ j, j ≤ i → ¬ Wall s j

private theorem flip_cell {x : Row} {i : Int}
    (h : Clear x i) (h' : Clear (step x) i) :
    step (step x) i = !(step x i) := by
  have h1 := h (i - 2) (by omega)
  have h2 := h (i - 1) (by omega)
  have h3 := h i (by omega)
  have h4 := h' (i - 1) (by omega)
  have h5 := h' i (by omega)
  unfold Wall at h1 h2 h3 h4 h5
  rw [show i - 2 + 1 = i - 1 by omega] at h1
  rw [show i - 1 + 1 = i by omega] at h2 h4
  unfold step at h4
  rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at h4
  change localRule (step x (i - 1)) (step x i) (step x (i + 1)) = !(step x i)
  unfold step
  rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega]
  exact flip_table _ _ _ _ h1 h2 h3 h4 (step x (i + 1)) h5

/-- Two clear initial rows suffice for alternation after one step. -/
theorem alternating {s : Row} {i : Int}
    (h : Clear s i) (h' : Clear (step s) i) (t : Nat) :
    run s (t + 2) i = !(run s (t + 1) i) := by
  have stay (n : Nat) : Clear (run s n) i ∧ Clear (step (run s n)) i := by
    induction n with
    | zero => exact ⟨h, h'⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      intro j hj w
      have a : Clear (run s n) j := fun k hk => ih.1 k (by omega)
      have b : Clear (step (run s n)) j := fun k hk => ih.2 k (by omega)
      have z : step (step (run s n)) j = true := w.1
      rw [flip_cell a b] at z
      have y : step (run s n) j = false := by simpa using z
      have q : step (step (run s n)) (j + 1) = true := by
        rw [step, show j + 1 - 1 = j by omega, y]
        rfl
      exact Bool.noConfusion (q.symm.trans w.2)
  exact flip_cell (stay t).1 (stay t).2

def EarlyWall (s : Row) (i : Int) : Prop :=
  ∃ j, j ≤ i ∧ Wall (step s) j

theorem fixed_of_wall {s : Row} {i j : Int} (hji : j ≤ i) (w : Wall (step s) j) :
    FixedFrom s i (max 1 (i - j).toNat) := by
  obtain ⟨c, hc⟩ := w.freeze (i - j).toNat
  refine ⟨c, fun t ht => ?_⟩
  have e := hc (t - 1) (by omega)
  change run (run s 1) (t - 1) (j + ((i - j).toNat : Int)) = c at e
  rw [run_add, show 1 + (t - 1) = t by omega,
      show j + ((i - j).toNat : Int) = i by omega] at e
  exact e

theorem alternating_of_no_wall {s : Row} {i : Int} (h : ¬ EarlyWall s i) (t : Nat) :
    run s (t + 2) i = !(run s (t + 1) i) :=
  alternating (fun j hj w => h ⟨j, hj, w.step⟩) (fun j hj w => h ⟨j, hj, w⟩) t

/-- Initial data determine the fate of each cell by a wall test on just row 1. -/
theorem classification (s : Row) (i : Int) : (∃ T, FixedFrom s i T) ↔ EarlyWall s i := by
  constructor
  · rintro ⟨T, c, hc⟩
    apply Classical.byContradiction
    intro h
    have e := alternating_of_no_wall h T
    rw [hc _ (by omega), hc _ (by omega)] at e
    cases c <;> contradiction
  · rintro ⟨j, hj, w⟩
    exact ⟨_, fixed_of_wall hj w⟩

theorem dichotomy (s : Row) (i : Int) :
    (∃ T, FixedFrom s i T) ∨ (∀ t : Nat, run s (t + 2) i = !(run s (t + 1) i)) := by
  by_cases h : EarlyWall s i
  · exact .inl ((classification s i).mpr h)
  · exact .inr (alternating_of_no_wall h)

/-- A completely local test for the walls on row 1, using only row 0. -/
theorem wall_iff (s : Row) (j : Int) :
    Wall (step s) j ↔ Wall s j ∨
      (s (j - 1) = false ∧ s j = true ∧ s (j + 1) = true ∧ s (j + 2) = true) := by
  unfold Wall step
  rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega]
  cases s (j - 1) <;> cases s j <;> cases s (j + 1) <;> cases s (j + 2) <;> decide

def background : Nat → Bool
  | 0 => false
  | t + 1 => !(background t)

theorem background_even (k : Nat) : background (2 * k) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Nat.mul_succ, background, ih]

theorem background_odd (k : Nat) : background (2 * k + 1) = true := by
  simp [background, background_even]

/-- The right half-line, including the original rightmost lit cell. -/
theorem front {s : Row} {R : Int} (hr : s R = true) (hz : ∀ i, R < i → s i = false)
    (t d : Nat) : run s t (R + (d : Int)) =
      if d ≤ t then !(background d) else background t := by
  have h : Wall s R := ⟨hr, hz _ (by omega)⟩
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [run, hr, background]
    | succ d =>
      rw [if_neg (by omega), run]
      exact hz _ (by omega)
  | succ t ih =>
    cases d with
    | zero => simpa [background] using (h.always (t + 1)).1
    | succ d =>
      rw [run, step,
        show R + ((d + 1 : Nat) : Int) - 1 = R + (d : Int) by omega,
        show R + ((d + 1 : Nat) : Int) + 1 = R + ((d + 2 : Nat) : Int) by omega,
        ih d, ih (d+1), ih (d+2)]
      by_cases a : d ≤ t
      · rw [if_pos a, if_pos (show d + 1 ≤ t + 1 by omega)]
        by_cases b : d + 1 ≤ t
        · rw [if_pos b]
          cases e : background d <;> simp [localRule, background, e]
        · have eq : d = t := by omega
          subst d
          cases e : background t <;> simp [background, localRule, e]
      · have b : ¬ d + 1 ≤ t := by omega
        have c : ¬ d + 2 ≤ t := by omega
        rw [if_neg a, if_neg b, if_neg c, if_neg (show ¬ d + 1 ≤ t + 1 by omega)]
        cases e : background t <;> simp [localRule, background, e]

theorem left_background {s : Row} {L i : Int}
    (hz : ∀ j, j < L → s j = false) (hi : i < L) (t : Nat) :
    run s t i = background t := by
  have no : ¬ EarlyWall s i := by
    rintro ⟨j, hj, w⟩
    have e : s j = false := hz _ (by omega)
    rcases (wall_iff s j).mp w with a | b
    · exact Bool.noConfusion (e.symm.trans a.1)
    · exact Bool.noConfusion (e.symm.trans b.2.1)
  induction t with
  | zero => exact hz _ hi
  | succ t ih =>
    cases t with
    | zero =>
      change step s i = true
      simp [step, localRule, hz (i - 1) (by omega)]
    | succ t =>
      rw [alternating_of_no_wall no, ih]
      rfl

/-- The only exception to a wall at L is the prefix 110. -/
def edge (s : Row) (L : Int) : Int :=
  if s (L + 1) = true ∧ s (L + 2) = false then L + 1 else L

theorem edge_data {s : Row} {L : Int} (hl : s L = true) (hz : ∀ j, j < L → s j = false) :
    L ≤ edge s L ∧ edge s L ≤ L + 1 ∧ s (edge s L) = true ∧
    Wall (step s) (edge s L) ∧ ∀ j, j < edge s L → ¬ Wall (step s) j := by
  have left : ∀ j, j < L → ¬ Wall (step s) j := by
    intro j hj
    rw [wall_iff]
    simp [Wall, hz j hj]
  have lb := hz (L - 1) (by omega)
  unfold edge
  split
  · next h =>
      refine ⟨by omega, by omega, h.1, Wall.step ⟨h.1, ?_⟩, ?_⟩
      · rw [show L + 1 + 1 = L + 2 by omega, h.2]
      · intro j hj
        by_cases he : j = L
        · subst j
          rw [wall_iff]
          simp [Wall, h.1, h.2]
        · exact left j (by omega)
  · next h =>
      refine ⟨by omega, by omega, hl, ?_, left⟩
      rw [wall_iff]
      cases e : s (L + 1) with
      | false => exact .inl ⟨hl, e⟩
      | true =>
        have a : s (L + 2) = true := by
          cases d : s (L + 2)
          · exact False.elim (h ⟨e, d⟩)
          · rfl
        exact .inr ⟨lb, hl, rfl, a⟩

theorem edge_left {s : Row} {L i : Int} (hl : s L = true) (hz : ∀ j, j < L → s j = false)
    (hi : i < edge s L) (t : Nat) : run s (t + 1) i = background (t + 1) := by
  obtain ⟨_, hb, _, _, no⟩ := edge_data hl hz
  have clear : ¬ EarlyWall s i := by
    rintro ⟨j, hj, w⟩
    exact no j (by omega) w
  induction t with
  | zero =>
    change step s i = true
    simp [step, localRule, hz (i - 1) (by omega)]
  | succ t ih =>
    rw [alternating_of_no_wall clear, ih]
    rfl

theorem edge_right {s : Row} {L i : Int} (hl : s L = true) (hz : ∀ j, j < L → s j = false)
    (hi : edge s L ≤ i) : FixedFrom s i (i - edge s L).toNat := by
  obtain ⟨_, _, on, w, _⟩ := edge_data hl hz
  by_cases e : i = edge s L
  · subst i
    refine ⟨true, fun t _ => ?_⟩
    cases t with
    | zero => exact on
    | succ t =>
      have a := (Wall.always (s := run s 1) w t).1
      rw [run_add, Nat.add_comm] at a
      exact a
  · rw [show (i - edge s L).toNat = max 1 (i - edge s L).toNat by omega]
    exact fixed_of_wall hi w

def count (s : Row) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => count s a n + (s (a + (n : Int))).toNat

theorem count_add (s : Row) (a : Int) (m n : Nat) :
    count s a (m + n) = count s a m + count s (a + (m : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, count, ih, count.eq_2 s (a + (m : Int)) n,
      Nat.add_assoc, Int.natCast_add, Int.add_assoc]

theorem count_congr {x y : Row} {a : Int} {n : Nat}
    (h : ∀ k : Nat, k < n → x (a + (k : Int)) = y (a + (k : Int))) :
    count x a n = count y a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, h n (by omega), ih (fun k hk => h k (by omega))]

theorem count_const {x : Row} {a : Int} {n : Nat} {c : Bool}
    (h : ∀ k : Nat, k < n → x (a + (k : Int)) = c) :
    count x a n = n * c.toNat := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, h n (by omega), ih (fun k hk => h k (by omega)), Nat.succ_mul]

theorem front_count {s : Row} {R : Int} (hr : s R = true) (hz : ∀ i, R < i → s i = false)
    (t n : Nat) (hn : n ≤ t + 1) : count (run s t) R n = (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, ih (by omega), front hr hz, if_pos (by omega)]
    have h : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases h with e | e
    · have a : background n = false := e.symm ▸ background_even (n / 2)
      rw [a]
      change (n + 1) / 2 + 1 = (n + 1 + 1) / 2
      omega
    · have a : background n = true := e.symm ▸ background_odd (n / 2)
      rw [a]
      change (n + 1) / 2 + 0 = (n + 1 + 1) / 2
      omega

/-- Count lit cells in the inclusive interval from L - t through R + t. -/
def window (s : Row) (L R : Int) (t : Nat) : Nat :=
  count (run s t) (L - (t : Int)) ((R - L).toNat + 2 * t + 1)

def middle (s : Row) (L R : Int) : Nat :=
  count (run s (R - edge s L).toNat) (edge s L) (R - edge s L).toNat

/-- Universal eventual counting formula for every nonempty finite seed. -/
theorem window_formula {s : Row} {L R : Int}
    (hl : s L = true) (lz : ∀ i, i < L → s i = false)
    (hr : s R = true) (rz : ∀ i, R < i → s i = false)
    (t : Nat) (ht : (R - edge s L).toNat ≤ t) (hp : 0 < t) :
    window s L R t = (t + (edge s L - L).toNat) * (background t).toNat
      + middle s L R + (t / 2 + 1) := by
  obtain ⟨lb, _, on, _, _⟩ := edge_data hl lz
  have br : edge s L ≤ R := by
    by_cases e : R < edge s L
    · exact Bool.noConfusion (on.symm.trans (rz _ e))
    · omega
  let a := L - (t : Int)
  let m := t + (edge s L - L).toNat
  let n := (R - edge s L).toNat
  have len : (R - L).toNat + 2 * t + 1 = m + n + (t + 1) := by
    unfold m n
    omega
  have sum1 : a + (m : Int) = edge s L := by unfold a m; omega
  have sum2 : a + ((m + n : Nat) : Int) = R := by unfold n; omega
  have left : count (run s t) a m = m * (background t).toNat := by
    apply count_const
    intro k hk
    have e := edge_left (i := a + (k : Int)) hl lz (by omega) (t - 1)
    rwa [show t - 1 + 1 = t by omega] at e
  have center : count (run s t) (edge s L) n = middle s L R := by
    apply count_congr
    intro k hk
    have i : edge s L ≤ edge s L + (k : Int) := by omega
    obtain ⟨c, hc⟩ := edge_right hl lz i
    unfold n at hk
    rw [hc t (by omega), hc _ (by omega)]
  unfold window
  rw [len, count_add, count_add, sum2, sum1, left, center, front_count hr rz t _ (by omega),
      show (t + 1 + 1) / 2 = t / 2 + 1 by omega]

def single (i : Int) : Bool := decide (i = 0)

private theorem single_formula (t : Nat) :
    window single 0 0 t = t * (background t).toNat + 0 + (t / 2 + 1) := by
  cases t with
  | zero => rfl
  | succ t =>
    have left : ∀ i : Int, i < 0 → single i = false := by
      intro i hi
      simp [single, show i ≠ 0 by omega]
    have right : ∀ i : Int, 0 < i → single i = false := by
      intro i hi
      simp [single, show i ≠ 0 by omega]
    have edge0 : edge single 0 = 0 := rfl
    have middle0 : middle single 0 0 = 0 := rfl
    have a := window_formula (s := single) (L := 0) (R := 0)
      rfl left rfl right (t + 1) (by rw [edge0]; omega) (by omega)
    simpa only [edge0, middle0, show ((0 : Int) - 0).toNat = 0 by rfl, Nat.add_zero] using a

/-- The single-seed counts of OEIS A266981 in its expanding window. -/
theorem A266981 (k : Nat) :
    window single 0 0 (2 * k) = k + 1 ∧ window single 0 0 (2 * k + 1) = 3 * k + 2 := by
  rw [single_formula, single_formula, background_even, background_odd]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one]
  omega

#print axioms table
#print axioms Wall.freeze
#print axioms classification
#print axioms dichotomy
#print axioms wall_iff
#print axioms front
#print axioms left_background

#print axioms edge_left
#print axioms edge_right
#print axioms window_formula
#print axioms A266981

end Rule79
