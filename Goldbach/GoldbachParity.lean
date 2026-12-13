import Std

/-!
# A finite obstruction to inferring global survival from local marginals

A block is a finite list of choices equipped with a pass/fail test.
Suppose that a > 0 choices pass and b ≥ a fail in each block.
Give a passing choice score b and a failing choice score -a.
Across the product space put K = ∏ b and F = ∏ score.

The two integer multiplicities K - F and K + F give identical uniform
marginals after any one block is erased, yet very different survival
counts. All sums count list entries with multiplicity.

No assertion is made that either model is a consecutive interval of
integers. The application to prime residue classes and the estimates
for choosing blocks are separate from this finite argument.
-/

namespace GoldbachParity

variable {α : Type}

structure Block (α : Type) where
  choices : List α
  pass : α → Bool
  possible : 0 < (choices.filter pass).length
  half : 2 * (choices.filter pass).length ≤ choices.length

def Block.yes (b : Block α) : Nat := (b.choices.filter b.pass).length
def Block.no (b : Block α) : Nat := b.choices.length - b.yes

theorem Block.sizes (b : Block α) :
    0 < b.yes ∧ b.yes ≤ b.no ∧ b.yes + b.no = b.choices.length := by
  have hp := b.possible
  have hh := b.half
  unfold no yes
  omega

def Block.score (b : Block α) (x : α) : Int :=
  if b.pass x then (b.no : Int) else -(b.yes : Int)

theorem Block.score_bound (b : Block α) (x : α) : (b.score x).natAbs ≤ b.no := by
  have := b.sizes
  unfold score
  split <;> omega

/-- Sum over a single list. -/
def total : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + total xs f

theorem total_linear (xs : List α) (f g : α → Int) (a c : Int) :
    total xs (fun x => a * f x + c * g x) = a * total xs f + c * total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, ih, total, total]
    grind only

theorem total_mul (xs : List α) (f : α → Int) (a : Int) :
    total xs (fun x => a * f x) = a * total xs f := by
  simpa using total_linear xs f f a 0

theorem total_const (xs : List α) (a : Int) :
    total xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, ih, List.length_cons, Int.natCast_add]
    grind only

theorem total_split (xs : List α) (pass : α → Bool) (a c : Int) :
    total xs (fun x => if pass x then a else c) =
      ((xs.filter pass).length : Int) * a +
        ((xs.length : Int) - ((xs.filter pass).length : Int)) * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, ih, List.filter_cons, List.length_cons, Int.natCast_add]
    split
    · rw [List.length_cons, Int.natCast_add]
      grind only
    · grind only

theorem Block.centered (b : Block α) : total b.choices b.score = 0 := by
  unfold score
  rw [total_split]
  have h : (b.choices.length : Int) - (b.yes : Int) = (b.no : Int) := by
    have := b.sizes
    omega
  change (b.yes : Int) * b.no + ((b.choices.length : Int) - b.yes) * -b.yes = 0
  rw [h]
  grind only

/-- Product of sizes selected by the function m. -/
def volume (m : Block α → Nat) : List (Block α) → Nat
  | [] => 1
  | b :: rest => m b * volume m rest

theorem volume_pos (m : Block α → Nat) (hm : ∀ b, 0 < m b) (bs : List (Block α)) :
    0 < volume m bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b rest ih => exact Nat.mul_pos (hm b) ih

def scale (bs : List (Block α)) : Int := volume Block.no bs

theorem scale_pos (bs : List (Block α)) : 0 < scale bs := by
  have h := volume_pos Block.no (fun b => Nat.lt_of_lt_of_le b.sizes.1 b.sizes.2.1) bs
  unfold scale
  omega

/-- Signed product. On a valid tuple the two lists have equal length. -/
def fluctuation : List (Block α) → List α → Int
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: rest, x :: xs => b.score x * fluctuation rest xs

theorem fluctuation_bound (bs : List (Block α)) (xs : List α) :
    (fluctuation bs xs).natAbs ≤ volume Block.no bs := by
  induction bs generalizing xs with
  | nil => simp [fluctuation, volume]
  | cons b rest ih =>
    cases xs with
    | nil => simp [fluctuation]
    | cons x xs =>
      rw [fluctuation, Int.natAbs_mul, volume]
      exact Nat.mul_le_mul (b.score_bound x) (ih xs)

/-- Use sign -1 or +1 for the two models. Sign 0 is the uniform model. -/
def weight (s : Int) (bs : List (Block α)) (xs : List α) : Int :=
  scale bs + s * fluctuation bs xs

theorem nonnegative (bs : List (Block α)) (xs : List α) :
    0 ≤ weight (-1) bs xs ∧ 0 ≤ weight 1 bs xs := by
  have h := fluctuation_bound bs xs
  simp only [weight, scale, Int.neg_mul, Int.one_mul]
  omega

/-- Sum over the Cartesian product, one coordinate at a time. -/
def box : List (Block α) → (List α → Int) → Int
  | [], f => f []
  | b :: rest, f => total b.choices (fun x => box rest (fun xs => f (x :: xs)))

theorem box_linear (bs : List (Block α)) (f g : List α → Int) (a c : Int) :
    box bs (fun xs => a * f xs + c * g xs) = a * box bs f + c * box bs g := by
  induction bs generalizing f g with
  | nil => rfl
  | cons b rest ih =>
    simp only [box, ih, total_linear]

theorem box_mul (bs : List (Block α)) (f : List α → Int) (a : Int) :
    box bs (fun xs => a * f xs) = a * box bs f := by
  simpa using box_linear bs f f a 0

theorem box_one (bs : List (Block α)) :
    box bs (fun _ => 1) = (volume (fun b => b.choices.length) bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [box, ih, total_const, volume, Int.natCast_mul]

/-- The signed component vanishes against every observable that ignores
one coordinate. The erased block need not be first or last. -/
theorem erased_zero (before : List (Block α)) (b : Block α)
    (after : List (Block α)) (f : List α → Int) :
    box (before ++ b :: after)
      (fun xs => fluctuation (before ++ b :: after) xs * f (xs.eraseIdx before.length)) = 0 := by
  induction before generalizing f with
  | nil =>
    simp only [List.nil_append, List.length_nil, box, fluctuation, List.eraseIdx,
      Int.mul_assoc, box_mul]
    let a := box after (fun xs => fluctuation after xs * f xs)
    change total b.choices (fun x => b.score x * a) = 0
    simp only [Int.mul_comm _ a, total_mul, Block.centered, Int.mul_zero]
  | cons c rest ih =>
    simp only [List.cons_append, List.length_cons, box, fluctuation, List.eraseIdx_cons_succ,
      Int.mul_assoc, box_mul]
    have hzero (x : α) :
        box (rest ++ b :: after) (fun xs => fluctuation (rest ++ b :: after) xs *
          f (x :: xs.eraseIdx rest.length)) = 0 :=
      ih (fun ys => f (x :: ys))
    simp only [hzero, Int.mul_zero, total_const]

/-- Weighted sum of an arbitrary integer-valued observable. -/
def observe (s : Int) (bs : List (Block α)) (f : List α → Int) :=
  box bs (fun xs => weight s bs xs * f xs)

/-- In particular f may be the indicator of any specified pattern of
residues on the retained coordinates, giving equality of marginals. -/
theorem marginal (s : Int) (before : List (Block α)) (b : Block α)
    (after : List (Block α)) (f : List α → Int) :
    observe s (before ++ b :: after) (fun xs => f (xs.eraseIdx before.length)) =
      scale (before ++ b :: after) *
        box (before ++ b :: after) (fun xs => f (xs.eraseIdx before.length)) := by
  unfold observe weight
  simp only [Int.add_mul, Int.mul_assoc, box_linear, erased_zero, Int.mul_zero, Int.add_zero]

theorem total_mass (s : Int) (b : Block α) (rest : List (Block α)) :
    observe s (b :: rest) (fun _ => 1) =
      scale (b :: rest) * (volume (fun c => c.choices.length) (b :: rest) : Int) := by
  have h := marginal s [] b rest (fun _ => 1)
  rw [List.nil_append, box_one] at h
  exact h

/-- All tests pass on a complete tuple. -/
def allPass : List (Block α) → List α → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | b :: rest, x :: xs => b.pass x && allPass rest xs

theorem fluctuation_pass {bs : List (Block α)} {xs : List α}
    (h : allPass bs xs = true) : fluctuation bs xs = scale bs := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b rest ih =>
    cases xs with
    | nil => simp [allPass] at h
    | cons x xs =>
      obtain ⟨hx, hrest⟩ := (Bool.and_eq_true _ _).mp h
      rw [fluctuation, Block.score, if_pos hx, ih hrest]
      simp only [scale, volume, Int.natCast_mul]

theorem passing_weights {bs : List (Block α)} {xs : List α}
    (h : allPass bs xs = true) :
    weight (-1) bs xs = 0 ∧ weight 1 bs xs = 2 * scale bs := by
  unfold weight
  rw [fluctuation_pass h]
  omega

def indicator (bs : List (Block α)) (xs : List α) : Int :=
  if allPass bs xs then 1 else 0

theorem count_passing (bs : List (Block α)) :
    box bs (indicator bs) = (volume Block.yes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [box]
    have hhead (x : α) : box rest (fun xs => indicator (b :: rest) (x :: xs)) =
        if b.pass x then (volume Block.yes rest : Int) else 0 := by
      cases hx : b.pass x with
      | true =>
        simpa only [indicator, allPass, hx, Bool.true_and, if_true] using ih
      | false =>
        have hzero := box_mul rest (indicator rest) 0
        simpa [indicator, allPass, hx] using hzero
    simp only [hhead, total_split, Int.mul_zero, Int.add_zero, volume, Int.natCast_mul, Block.yes]

/-- The weighted count of simultaneous passes is exactly (1+s) times
its uniform value. -/
theorem survival_mass (s : Int) (bs : List (Block α)) :
    observe s bs (indicator bs) =
      ((1+s) * scale bs) * (volume Block.yes bs : Int) := by
  have hweight (xs : List α) :
      weight s bs xs * indicator bs xs = ((1+s) * scale bs) * indicator bs xs := by
    by_cases h : allPass bs xs = true
    · rw [weight, fluctuation_pass h, Int.add_mul 1 s, Int.one_mul]
    · simp [indicator, h]
  unfold observe
  simp only [hweight, box_mul, count_passing]

/-- One model has no surviving mass. The other has twice the strictly
positive uniform surviving mass. -/
theorem survival_gap (bs : List (Block α)) :
    observe (-1) bs (indicator bs) = 0 ∧
    observe 1 bs (indicator bs) = 2 * observe 0 bs (indicator bs) ∧
    0 < observe 0 bs (indicator bs) := by
  rw [survival_mass, survival_mass, survival_mass]
  have hv := volume_pos Block.yes (fun b => b.possible) bs
  have hpos := Int.mul_pos (scale_pos bs) (show 0 < (volume Block.yes bs : Int) by omega)
  refine ⟨?_, ?_, ?_⟩
  · grind only
  · grind only
  · simpa using hpos

/-! ## A limitation on purely local lower bounds -/

/-- Each term may ignore a different block. Take all integer linear
combinations of such terms. -/
inductive LocalSpan : List (Block α) → (List α → Int) → Prop where
  | term (before : List (Block α)) (b : Block α) (after : List (Block α))
      (f : List α → Int) :
      LocalSpan (before ++ b :: after) (fun xs => f (xs.eraseIdx before.length))
  | combine {bs : List (Block α)} {f g : List α → Int} (a c : Int) :
      LocalSpan bs f → LocalSpan bs g → LocalSpan bs (fun xs => a * f xs + c * g xs)

theorem local_mean {bs : List (Block α)} {f : List α → Int}
    (hf : LocalSpan bs f) (s : Int) : observe s bs f = scale bs * box bs f := by
  induction hf with
  | term before b after g => exact marginal s before b after g
  | @combine bs f g a c _ _ ihf ihg =>
    have hstep (xs : List α) :
        weight s bs xs * (a * f xs + c * g xs) =
        a * (weight s bs xs * f xs) + c * (weight s bs xs * g xs) := by
      grind only
    unfold observe at *
    simp only [hstep, box_linear, ihf, ihg]
    grind only

def InBox : List (Block α) → List α → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | b :: rest, x :: xs => x ∈ b.choices ∧ InBox rest xs

theorem total_mono {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp h
    exact Int.add_le_add hx (ih hxs)

theorem box_mono {bs : List (Block α)} {f g : List α → Int}
    (h : ∀ xs, InBox bs xs → f xs ≤ g xs) : box bs f ≤ box bs g := by
  induction bs generalizing f g with
  | nil => exact h [] True.intro
  | cons b rest ih =>
    rw [box, box]
    apply total_mono
    intro x hx
    apply ih
    intro xs hxs
    exact h (x :: xs) ⟨hx, hxs⟩

/-- A pointwise lower bound on the all-pass indicator obtained from
local terms has nonpositive uniform sum. This is a restriction on the
class of bounds, not on the existence of genuine prime pairs. -/
theorem no_positive_local_lower_bound {bs : List (Block α)} {f : List α → Int}
    (hf : LocalSpan bs f) (hlower : ∀ xs, InBox bs xs → f xs ≤ indicator bs xs) :
    box bs f ≤ 0 := by
  have h : observe (-1) bs f ≤ observe (-1) bs (indicator bs) := by
    apply box_mono
    intro xs hx
    exact Int.mul_le_mul_of_nonneg_left (hlower xs hx) (nonnegative bs xs).1
  rw [local_mean hf, (survival_gap bs).1] at h
  exact Int.nonpos_of_mul_nonpos_right h (scale_pos bs)

end GoldbachParity

#print axioms GoldbachParity.nonnegative
#print axioms GoldbachParity.total_mass
#print axioms GoldbachParity.marginal
#print axioms GoldbachParity.passing_weights
#print axioms GoldbachParity.survival_gap
#print axioms GoldbachParity.no_positive_local_lower_bound
