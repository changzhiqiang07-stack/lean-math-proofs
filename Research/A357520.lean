import Std

/-!
# Signed subset sums for arbitrary positive Fibonacci-type weights

The Lucas case (2,1) gives OEIS A357520. We work directly with the
coefficient recurrence for multiplication by a binomial 1 - X^m.
All indices in the coefficient argument are integers, with value zero
at every negative index.
-/

namespace A357520

structure Seeds where
  u : Int
  v : Int
  hu : 0 < u
  hv : 0 < v

def L (s : Seeds) : Nat → Int
  | 0 => s.u
  | 1 => s.v
  | i+2 => L s (i+1) + L s i

def sign : Nat → Int
  | 0 => 1
  | i+1 => -sign i

theorem sign_cases (i : Nat) : sign i = 1 ∨ sign i = -1 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih => rw [sign]; omega

def unitCoeff (n : Int) : Int := if n = 0 then 1 else 0

/-- Coefficient of X^n in the product over 0 ≤ j < k. -/
def coeff (s : Seeds) : Nat → Int → Int
  | 0, n => unitCoeff n
  | k+1, n => coeff s k n - coeff s k (n - L s k)

variable (s : Seeds)

theorem growth (i : Nat) : (i : Int) ≤ L s i ∧ 0 < L s i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => rw [L]; have := s.hu; omega
    | 1 => rw [L]; have := s.hv; omega
    | j+2 =>
      have := ih (j+1) (by omega)
      have := ih j (by omega)
      rw [L]
      omega

theorem negative (k : Nat) {n : Int} (hn : n < 0) : coeff s k n = 0 := by
  induction k generalizing n with
  | zero => exact if_neg (by omega)
  | succ k ih =>
    have := (growth s k).2
    rw [coeff, ih hn, ih (show n - L s k < 0 by omega), Int.sub_zero]

theorem unchanged (k : Nat) {n : Int} (hn : n < L s k) :
    coeff s (k+1) n = coeff s k n := by
  rw [coeff, negative s k (show n - L s k < 0 by omega), Int.sub_zero]

/-- Reversal with its sign. The degree of the finite product is L(k+1)-v. -/
theorem reflect (k : Nat) (n : Int) :
    sign k * coeff s k (L s (k+1)-s.v-n) = coeff s k n := by
  induction k generalizing n with
  | zero =>
    simp [L, coeff, sign, unitCoeff]
  | succ k ih =>
    have h₁ := ih n
    have h₂ := ih (n - L s k)
    rw [sign, coeff, coeff.eq_2 s n k, L.eq_3 s k]
    rw [show L s (k+1) + L s k - s.v - n =
             L s (k+1) - s.v - (n - L s k) by omega]
    rw [show L s (k+1) - s.v - (n - L s k) - L s k =
             L s (k+1) - s.v - n by omega]
    grind only

/-- Coefficients at the new indices consist of two disjoint signed copies
of an earlier prefix, with a zero interval between them. -/
theorem new_block (i : Nat) (t : Int) (ht : 0 ≤ t) (hu : t < L s (i+3)) :
    coeff s (i+5) (L s (i+4) + t) =
      coeff s (i+2) (t-L s (i+2)) -
      sign (i+2) * coeff s (i+2) (L s (i+1)-s.v-t) := by
  have hv := s.hv
  have h₁ := reflect s (i+4) (L s (i+4) + t)
  rw [L.eq_3 s (i+3), show L s (i+4) + L s (i+3) - s.v - (L s (i+4) + t) =
      L s (i+3) - s.v - t by omega] at h₁
  have hr := reflect s (i+2) t
  rw [coeff, show L s (i+4) + t - L s (i+4) = t by omega, ← h₁,
      unchanged s (i+3) (show L s (i+3) - s.v - t < L s (i+3) by omega),
      unchanged s (i+3) hu, coeff.eq_2 s _ (i+2), coeff.eq_2 s t (i+2),
      show L s (i+3) - s.v - t - L s (i+2) = L s (i+1) - s.v - t by
        rw [show L s (i+3) = L s (i+2) + L s (i+1) from L.eq_3 s (i+1)]; omega,
      sign.eq_2 (i+3), sign.eq_2 (i+2), Int.neg_neg]
  grind only

theorem step (i : Nat) : L s (i+1) < L s (i+2) := by
  have := (growth s i).2
  rw [L]
  omega

theorem mono {j k : Nat} (hj : 1 ≤ j) (hjk : j ≤ k) : L s j ≤ L s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j ≤ k
    · cases k with
      | zero => omega
      | succ k => exact Int.le_trans (ih h) (Int.le_of_lt (step s k))
    · rw [show j = k+1 by omega]
      exact Int.le_refl _

/-- For each index, take enough factors that all remaining ones are inert. -/
def a (n : Int) : Int := coeff s (n.toNat + 2) n

theorem stable {k : Nat} {n : Int} (hk : 1 ≤ k) (hn : n < L s k) :
    coeff s k n = a s n := by
  have tail : ∀ {j : Nat}, 1 ≤ j → n < L s j →
      ∀ m, j ≤ m → coeff s m n = coeff s j n := by
    intro j hj h m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hle : j ≤ m
      · have := mono s hj hle
        rw [unchanged s m (by omega : n < L s m), ih hle]
      · rw [show j = m+1 by omega]
  have := growth s (n.toNat+2)
  unfold a
  exact (tail hk hn (k + (n.toNat + 2)) (by omega)).symm.trans
    (tail (j := n.toNat + 2) (by omega) (by omega) _ (by omega))

theorem new_block_stable (i : Nat) (t : Int) (ht : 0 ≤ t) (hu : t < L s (i+3)) :
    a s (L s (i+4) + t) =
      a s (t - L s (i+2)) - sign (i+2) * a s (L s (i+1)-s.v-t) := by
  have h₁ : L s (i+5) = L s (i+4) + L s (i+3) := L.eq_3 s (i+3)
  have h₂ : L s (i+3) = L s (i+2) + L s (i+1) := L.eq_3 s (i+1)
  have := step s i
  have := s.hv
  rw [← stable s (k := i+5) (by omega) (by omega : L s (i+4) + t < L s (i+5)),
      new_block s i t ht hu,
      stable s (k := i+2) (by omega) (by omega : t - L s (i+2) < L s (i+2)),
      stable s (k := i+2) (by omega) (by omega : L s (i+1)-s.v-t < L s (i+2))]

theorem a_negative {n : Int} (hn : n < 0) : a s n = 0 := negative s _ hn

theorem initial {n : Int} (hn : n < L s 4) :
    a s n = unitCoeff n - unitCoeff (n - s.u) - unitCoeff (n - s.v)
      + unitCoeff (n - (2*s.u + s.v)) + unitCoeff (n - (s.u + 3*s.v)) := by
  rw [← stable s (by decide) hn]
  simp only [L] at hn
  simp only [coeff, L]
  have hu := s.hu
  have hv := s.hv
  grind only [unitCoeff]

/-- The only possible collisions in the five surviving monomials are
u = v and 2u + v = u + 3v. -/
def height : Int := if s.u = s.v ∨ s.u = 2 * s.v then 2 else 1

theorem prefix_bound (k : Nat) {n : Int} (hn : n < L s (k+4)) :
    -height s ≤ a s n ∧ a s n ≤ height s := by
  have hu := s.hu
  have hv := s.hv
  induction k generalizing n with
  | zero =>
    rw [initial s hn]
    grind only [unitCoeff, height]
  | succ k ih =>
    by_cases hold : n < L s (k+4)
    · exact ih hold
    let t := n - L s (k+4)
    have ht : 0 ≤ t := by unfold t; omega
    have h₅ : L s (k+5) = L s (k+4) + L s (k+3) := L.eq_3 s (k+3)
    change n < L s (k+5) at hn
    have ht' : t < L s (k+3) := by unfold t; omega
    have h₁ := step s k
    have h₂ : L s (k+2) < L s (k+3) := step s (k+1)
    have h₃ : L s (k+3) < L s (k+4) := step s (k+2)
    have hp := (growth s (k+2)).2
    rw [show n = L s (k+4) + t by unfold t; omega, new_block_stable s k t ht ht']
    by_cases hright : t < L s (k+2)
    · rw [a_negative s (by omega : t - L s (k+2) < 0)]
      have := ih (n := L s (k+1)-s.v-t) (by omega)
      rcases sign_cases (k+2) with hs | hs <;> rw [hs] <;> omega
    · rw [a_negative s (by omega : L s (k+1)-s.v-t < 0), Int.mul_zero, Int.sub_zero]
      exact ih (by omega)

theorem bounded (n : Int) : -height s ≤ a s n ∧ a s n ≤ height s := by
  have := growth s (n.toNat+4)
  exact prefix_bound s n.toNat (by omega)

theorem seed_extreme :
    ∃ n : Int, 0 ≤ n ∧ (a s n = height s ∨ a s n = -height s) := by
  have hu := s.hu
  have hv := s.hv
  have h₄ : L s 4 = 2*s.u + 3*s.v := by simp only [L]; omega
  by_cases heq : s.u = s.v
  · refine ⟨s.u, by omega, Or.inr ?_⟩
    rw [initial s (by omega : s.u < L s 4)]
    grind only [height, unitCoeff]
  by_cases hdouble : s.u = 2*s.v
  · refine ⟨2*s.u + s.v, by omega, Or.inl ?_⟩
    rw [initial s (by omega : 2*s.u + s.v < L s 4)]
    grind only [height, unitCoeff]
  · refine ⟨0, by omega, Or.inl ?_⟩
    rw [initial s (by omega : 0 < L s 4)]
    grind only [height, unitCoeff]

/-- The left segment of the new block reverses an earlier prefix. -/
theorem reversed_copy (i : Nat) (n : Int) (hn : 0 ≤ n) (hn' : n ≤ L s (i+1)-s.v) :
    a s (L s (i+4) + (L s (i+1)-s.v) - n) = -sign (i+2) * a s n := by
  let t := L s (i+1)-s.v-n
  have ht : 0 ≤ t := by unfold t; omega
  have h₁ := step s i
  have h₂ : L s (i+2) < L s (i+3) := step s (i+1)
  have hv := s.hv
  have ht' : t < L s (i+2) := by unfold t; omega
  rw [show L s (i+4) + (L s (i+1)-s.v) - n = L s (i+4) + t by unfold t; omega,
      new_block_stable s i t ht (by omega),
      a_negative s (show t - L s (i+2) < 0 by omega),
      show L s (i+1)-s.v-t = n by unfold t; omega]
  grind only

/-- Consecutive blocks reverse with opposite signs, so the sign can be chosen. -/
theorem arbitrary_reversal (N T ε : Int) (hε : ε = 1 ∨ ε = -1) :
    ∃ C : Int, T ≤ C-N ∧ ∀ n : Int, 0 ≤ n → n ≤ N → a s (C-n) = ε * a s n := by
  let j := (N + s.v).toNat + T.toNat
  have choose : ∃ i : Nat, j ≤ i ∧ -sign (i+2) = ε := by
    by_cases h : -sign (j+2) = ε
    · exact ⟨j, Nat.le_refl _, h⟩
    · refine ⟨j+1, by omega, ?_⟩
      change -sign ((j+2)+1) = ε
      rw [sign]
      have := sign_cases (j+2)
      omega
  obtain ⟨i, hij, hs⟩ := choose
  have := growth s (i+1)
  have := growth s (i+4)
  unfold j at hij
  refine ⟨L s (i+4) + (L s (i+1)-s.v), by omega, ?_⟩
  intro n hn hn'
  rw [reversed_copy s i n hn (by omega), hs]

/-- Every prefix recurs arbitrarily far out, with either sign. -/
theorem translated_prefix (N T ε : Int) (hε : ε = 1 ∨ ε = -1) :
    ∃ b : Int, T ≤ b ∧ ∀ n : Int, 0 ≤ n → n ≤ N → a s (b+n) = ε * a s n := by
  obtain ⟨C, hC, f⟩ := arbitrary_reversal s N 0 1 (Or.inl rfl)
  obtain ⟨D, hD, g⟩ := arbitrary_reversal s C T ε hε
  refine ⟨D-C, hD, ?_⟩
  intro n hn hn'
  rw [show D-C+n = D-(C-n) by omega,
      g (C-n) (by omega) (by omega), f n hn hn', Int.one_mul]

theorem both_extremes (T : Int) :
    ∃ m n : Int, T ≤ m ∧ T ≤ n ∧ a s m = height s ∧ a s n = -height s := by
  obtain ⟨r, hr, h⟩ := seed_extreme s
  obtain ⟨b, hb, f⟩ := translated_prefix s r T 1 (Or.inl rfl)
  obtain ⟨c, hc, g⟩ := translated_prefix s r T (-1) (Or.inr rfl)
  have := f r hr (Int.le_refl _)
  have := g r hr (Int.le_refl _)
  rcases h with h | h
  · exact ⟨b+r, c+r, by omega⟩
  · exact ⟨c+r, b+r, by omega⟩

/-- The gap between the two copies grows without bound. -/
theorem zero_runs (N T : Int) :
    ∃ b : Int, T ≤ b ∧ ∀ n : Int, 0 ≤ n → n ≤ N → a s (b+n) = 0 := by
  let i := N.toNat + T.toNat + 1
  have hi : N < (i : Int) ∧ T ≤ (i : Int) := by unfold i; omega
  have := growth s i
  have := growth s (i+1)
  have := growth s (i+4)
  have hv := s.hv
  have h₂ : L s (i+2) = L s (i+1) + L s i := L.eq_3 s i
  have h₃ : L s (i+2) < L s (i+3) := step s (i+1)
  refine ⟨L s (i+4) + L s (i+1), by omega, ?_⟩
  intro n hn hn'
  rw [Int.add_assoc, new_block_stable s i (L s (i+1)+n) (by omega) (by omega),
      a_negative s (show L s (i+1)+n-L s (i+2) < 0 by omega),
      a_negative s (show L s (i+1)-s.v-(L s (i+1)+n) < 0 by omega),
      Int.mul_zero, Int.sub_zero]

def lucas : Seeds := ⟨2, 1, by decide, by decide⟩

/-- Gessel's conjecture as listed on OEIS A357520. -/
theorem gessel (n : Nat) :
    a lucas n = -2 ∨ a lucas n = -1 ∨ a lucas n = 0 ∨
    a lucas n = 1 ∨ a lucas n = 2 := by
  have := bounded lucas n
  rw [show height lucas = 2 by decide] at this
  omega

theorem lucas_extremes (T : Nat) :
    ∃ m n : Nat, T ≤ m ∧ T ≤ n ∧ a lucas m = 2 ∧ a lucas n = -2 := by
  obtain ⟨m, n, hm, hn, h₁, h₂⟩ := both_extremes lucas T
  rw [show height lucas = 2 by decide] at h₁ h₂
  refine ⟨m.toNat, n.toNat, by omega, by omega, ?_, ?_⟩
  · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ m)]
  · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ n)]

/-- Every integer allowed by the bound actually recurs. -/
theorem all_values (c T : Int) (hc : -height s ≤ c ∧ c ≤ height s) :
    ∃ n : Int, T ≤ n ∧ a s n = c := by
  have h0 : a s 0 = 1 := by
    rw [initial s (show 0 < L s 4 from (growth s 4).2)]
    have := s.hu
    have := s.hv
    grind only [unitCoeff]
  obtain ⟨m, n, hm, hn, hm', hn'⟩ := both_extremes s T
  by_cases h : c = height s
  · exact ⟨m, hm, hm'.trans h.symm⟩
  by_cases h' : c = -height s
  · exact ⟨n, hn, hn'.trans h'.symm⟩
  by_cases hz : c = 0
  · obtain ⟨b, hb, f⟩ := zero_runs s 0 T
    have := f 0 (by decide) (by decide)
    rw [Int.add_zero] at this
    exact ⟨b, hb, this.trans hz.symm⟩
  have hsign : c = 1 ∨ c = -1 := by grind only [height]
  obtain ⟨b, hb, f⟩ := translated_prefix s 0 T c hsign
  have := f 0 (by decide) (by decide)
  rw [Int.add_zero, h0, Int.mul_one] at this
  exact ⟨b, hb, this⟩

/-! ## Exact recurrences for counts of nonzero absolute values -/

/-- A sum over the half-open interval [0,n). -/
def sumNat (f : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => sumNat f k + f k

def sum (N : Int) (f : Int → Int) := sumNat f N.toNat

theorem sum_succ (f : Int → Int) {N : Int} (h : 0 ≤ N) :
    sum (N+1) f = sum N f + f N := by
  unfold sum
  rw [show (N+1).toNat = N.toNat+1 by omega, sumNat, Int.toNat_of_nonneg h]

theorem sum_congr {N : Int} {f g : Int → Int}
    (h : ∀ t : Int, 0 ≤ t → t < N → f t = g t) : sum N f = sum N g := by
  have aux : ∀ k : Nat, (k : Int) ≤ N ∨ k = 0 → sumNat f k = sumNat g k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sumNat, sumNat, ih (by omega), h k (by omega) (by omega)]
  exact aux N.toNat (by omega)

theorem sum_split (f : Int → Int) {A B : Int} (hA : 0 ≤ A) (hB : A ≤ B) :
    sum B f = sum A f + sum (B-A) (fun t => f (A+t)) := by
  have aux : ∀ k : Nat, sum (A+k) f = sum A f + sum k (fun t => f (A+t)) := by
    intro k
    induction k with
    | zero => simp [sum, sumNat]
    | succ k ih =>
      rw [Int.natCast_succ, ← Int.add_assoc, sum_succ f (by omega), ih,
          sum_succ (fun t => f (A+t)) (by omega)]
      omega
  have := aux (B-A).toNat
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ B-A), show A+(B-A) = B by omega] at this

theorem sum_reverse (N : Int) (hN : 0 ≤ N) (f : Int → Int) :
    sum N (fun t => f (N-1-t)) = sum N f := by
  have aux : ∀ k : Nat, sum k (fun t => f (k-1-t)) = sum k f := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Int.natCast_succ, sum_split _ (by decide : (0 : Int) ≤ 1) (by omega),
          sum_succ f (by omega), show (k : Int)+1-1 = k by omega]
      have hp : sum 1 (fun t => f (k-t)) = f k := by simp [sum, sumNat]
      have he : (fun t : Int => f (k-(1+t))) = fun t => f (k-1-t) := by
        funext t
        congr 1
        omega
      rw [hp, he, ih, Int.add_comm]
  have := aux N.toNat
  rwa [Int.toNat_of_nonneg hN] at this

theorem sum_zero (N : Int) : sum N (fun _ => 0) = 0 := by
  unfold sum
  induction N.toNat with
  | zero => rfl
  | succ k ih => rw [sumNat, ih, Int.add_zero]

/-- Either sign of a nonzero magnitude h contributes one. -/
def hit (h x : Int) : Int := if x = h ∨ x = -h then 1 else 0

def total (w : Int → Int) (N : Int) : Int := sum N (fun t => w (a s t))

theorem hit_zero {h : Int} (hh : 0 < h) : hit h 0 = 0 := by grind only [hit]

theorem hit_signed (h x : Int) (i : Nat) : hit h (-sign i * x) = hit h x := by
  have := sign_cases i
  grind only [hit]

theorem count_left (w : Int → Int) (i : Nat) :
    sum (L s (i+1)-s.v+1) (fun t => w (a s (L s (i+4)+t))) =
    total s (fun x => w (-sign (i+2) * x)) (L s (i+1)-s.v+1) := by
  have hv : s.v ≤ L s (i+1) := mono s (j := 1) (by decide) (by omega)
  unfold total
  rw [← sum_reverse _ (by omega) (fun t => w (-sign (i+2) * a s t))]
  apply sum_congr
  intro t ht ht'
  have he : L s (i+4)+t = L s (i+4)+(L s (i+1)-s.v)-(L s (i+1)-s.v+1-1-t) := by omega
  rw [he, reversed_copy s i _ (by omega) (by omega)]

theorem count_gap (i : Nat) {w : Int → Int} (hw : w 0 = 0) :
    sum (L s (i+2)-(L s (i+1)-s.v+1))
      (fun t => w (a s (L s (i+4)+(L s (i+1)-s.v+1+t)))) = 0 := by
  have hv : s.v ≤ L s (i+1) := mono s (j := 1) (by decide) (by omega)
  have h₃ : L s (i+2) < L s (i+3) := step s (i+1)
  refine Eq.trans ?_ (sum_zero (L s (i+2)-(L s (i+1)-s.v+1)))
  apply sum_congr
  intro t ht ht'
  rw [new_block_stable s i _ (by omega) (by omega),
      a_negative s (by omega), a_negative s (by omega),
      Int.mul_zero, Int.sub_zero, hw]

theorem count_right (i : Nat) (w : Int → Int) (d : Int) (hd : 0 ≤ d) :
    sum (L s (i+1)-d)
      (fun t => w (a s (L s (i+4)+(L s (i+2)+t)))) =
    total s w (L s (i+1)-d) := by
  have hv := s.hv
  have h₂ := step s i
  have hp := (growth s (i+2)).2
  have h₃ : L s (i+3) = L s (i+2) + L s (i+1) := L.eq_3 s (i+1)
  unfold total
  apply sum_congr
  intro t ht ht'
  rw [new_block_stable s i _ (by omega) (by omega),
      a_negative s (show L s (i+1)-s.v-(L s (i+2)+t) < 0 by omega),
      Int.mul_zero, Int.sub_zero, show L s (i+2)+t-L s (i+2) = t by omega]

/-- Exact count after dropping the last d indices, for 0 ≤ d < v. -/
theorem total_rec (i : Nat) {w : Int → Int} {d : Int} (hw : w 0 = 0)
    (hd : 0 ≤ d) (hd' : d < s.v) :
    total s w (L s (i+5)-d) =
      total s w (L s (i+4)) + total s (fun x => w (-sign (i+2) * x)) (L s (i+1)-s.v+1) +
      total s w (L s (i+1)-d) := by
  have hv : s.v ≤ L s (i+1) := mono s (j := 1) (by decide) (by omega)
  have h₂ := step s i
  have hp := (growth s (i+4)).2
  have h₃ : L s (i+3) = L s (i+2) + L s (i+1) := L.eq_3 s (i+1)
  have h₅ : L s (i+5) = L s (i+4) + L s (i+3) := L.eq_3 s (i+3)
  unfold total
  rw [sum_split _ (A := L s (i+4)) (B := L s (i+5)-d) (by omega) (by omega),
      sum_split _ (A := L s (i+2)) (B := L s (i+5)-d-L s (i+4)) (by omega) (by omega),
      show L s (i+5)-d-L s (i+4)-L s (i+2) = L s (i+1)-d by omega,
      sum_split _ (A := L s (i+1)-s.v+1) (B := L s (i+2)) (by omega) (by omega),
      count_left s w i, count_gap s i hw, count_right s i w d hd,
      Int.add_zero, ← Int.add_assoc]
  rfl

def count (h N : Int) : Int := total s (hit h) N

theorem count_rec (i : Nat) {h d : Int} (hh : 0 < h) (hd : 0 ≤ d) (hd' : d < s.v) :
    count s h (L s (i+5)-d) =
      count s h (L s (i+4)) + count s h (L s (i+1)-s.v+1) +
      count s h (L s (i+1)-d) := by
  unfold count
  rw [total_rec s i (hit_zero hh) hd hd',
      show (fun x => hit h (-sign (i+2) * x)) = hit h by funext x; exact hit_signed h x _]

def indicator (c x : Int) : Int := if x = c then 1 else 0

def occurrences (c N : Int) : Int := total s (indicator c) N

theorem occurrences_rec (i : Nat) {c d : Int} (hc : c ≠ 0) (hd : 0 ≤ d) (hd' : d < s.v) :
    occurrences s c (L s (i+5)-d) =
      occurrences s c (L s (i+4)) +
      occurrences s (-sign (i+2)*c) (L s (i+1)-s.v+1) +
      occurrences s c (L s (i+1)-d) := by
  have hw : indicator c 0 = 0 := by grind only [indicator]
  have hs : (fun x => indicator c (-sign (i+2) * x)) = indicator (-sign (i+2)*c) := by
    funext x
    have := sign_cases (i+2)
    grind only [indicator]
  unfold occurrences
  rw [total_rec s i hw hd hd', hs]

#print axioms gessel
#print axioms lucas_extremes
#print axioms all_values
#print axioms translated_prefix
#print axioms zero_runs
#print axioms bounded
#print axioms count_rec
#print axioms occurrences_rec

end A357520
