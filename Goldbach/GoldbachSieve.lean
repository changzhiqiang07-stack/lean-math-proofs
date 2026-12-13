import Std

/-!
# A finite two-sided sieve for the binary Goldbach problem

Write the even target as 2*n. Let M be the product of primes up to z,
and let D be the subproduct omitting the primes dividing n.
For every t, the offset d = D + t*M puts n-d and n+d outside all
forbidden residue classes modulo those primes, provided n ≥ d+2.

This gives arbitrarily many pairs at each fixed sieve depth, and a
conditional primality criterion. It does not prove Goldbach. The final
section proves a limitation of this particular choice of offsets.
-/

namespace GoldbachSieve

/-- Divisor definition of primality, excluding zero and one. -/
def Prime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

def primeTest (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun d => decide (d ∣ q → d = 1))

theorem primeTest_spec (q : Nat) : primeTest q = true ↔ Prime q := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Prime]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < q) hd
    by_cases heq : d = q
    · exact Or.inr heq
    · exact Or.inl (h d (by omega) hd)
  · rintro ⟨hq, h⟩
    exact ⟨hq, fun d hd hdiv => (h d hdiv).resolve_right (by omega)⟩

def primes (z : Nat) : List Nat := (List.range (z+1)).filter primeTest

theorem mem_primes {p z : Nat} : p ∈ primes z ↔ p ≤ z ∧ Prime p := by
  simp only [primes, List.mem_filter, List.mem_range, primeTest_spec, Nat.lt_succ_iff]

def prod : List Nat → Nat
  | [] => 1
  | p :: rest => p * prod rest

theorem prod_pos {xs : List Nat} (h : ∀ p ∈ xs, Prime p) : 0 < prod xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p rest ih =>
    have hp := (h p (by simp)).1
    exact Nat.mul_pos (by omega) (ih (fun q hq => h q (by simp [hq])))

theorem dvd_prod {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ∣ prod xs := by
  induction xs with
  | nil => simp at h
  | cons q rest ih =>
    rw [prod]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left _ _)

theorem coprime_prod {p : Nat} {xs : List Nat} (hp : Prime p)
    (hx : ∀ q ∈ xs, Prime q) (hnot : p ∉ xs) : Nat.Coprime p (prod xs) := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons q rest ih =>
    have hq := hx q (by simp)
    have hne : p ≠ q := fun he => hnot (List.mem_cons.mpr (.inl he))
    have hcop : Nat.Coprime p q := by
      rcases hp.2 _ (Nat.gcd_dvd_left p q) with hone | heq
      · exact hone
      · have hdiv := Nat.gcd_dvd_right p q
        rw [heq] at hdiv
        have hp2 := hp.1
        exact False.elim (hne ((hq.2 p hdiv).resolve_left (by omega)))
    exact hcop.mul_right (ih (fun u hu => hx u (by simp [hu]))
      (fun h => hnot (List.mem_cons.mpr (.inr h))))

/-- Distinct prime divisors divide jointly. -/
theorem prod_dvd {xs : List Nat} {a : Nat} (hn : xs.Nodup)
    (hx : ∀ p ∈ xs, Prime p) (h : ∀ p ∈ xs, p ∣ a) : prod xs ∣ a := by
  induction xs with
  | nil => exact Nat.one_dvd _
  | cons p rest ih =>
    obtain ⟨hout, hrest⟩ := List.nodup_cons.mp hn
    have hr : ∀ q ∈ rest, Prime q := fun q hq => hx q (by simp [hq])
    have hc := coprime_prod (hx p (by simp)) hr hout
    exact hc.mul_dvd_of_dvd_of_dvd (h p (by simp))
      (ih hrest hr (fun q hq => h q (by simp [hq])))

def retainedPrimes (n z : Nat) : List Nat :=
  (primes z).filter (fun p => decide (¬ p ∣ n))

theorem mem_retained {p n z : Nat} :
    p ∈ retainedPrimes n z ↔ (p ≤ z ∧ Prime p) ∧ ¬ p ∣ n := by
  simp only [retainedPrimes, List.mem_filter, mem_primes, decide_eq_true_eq]

theorem primes_nodup (z : Nat) : (primes z).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem retained_nodup (n z : Nat) : (retainedPrimes n z).Nodup :=
  List.Pairwise.filter _ (primes_nodup z)

def modulus (z : Nat) := prod (primes z)
def base (n z : Nat) := prod (retainedPrimes n z)
def offset (n z t : Nat) := base n z + t * modulus z

theorem modulus_pos (z : Nat) : 0 < modulus z :=
  prod_pos (fun _ h => (mem_primes.mp h).2)

theorem base_pos (n z : Nat) : 0 < base n z :=
  prod_pos (fun _ h => (mem_retained.mp h).1.2)

theorem base_le_modulus (n z : Nat) : base n z ≤ modulus z := by
  apply Nat.le_of_dvd (modulus_pos z)
  apply prod_dvd (retained_nodup n z) (fun _ h => (mem_retained.mp h).1.2)
  intro p hp
  exact dvd_prod (mem_primes.mpr (mem_retained.mp hp).1)

/-- The key choice of residue. A sieving prime divides exactly one of n, d. -/
theorem offset_dvd_iff {p z : Nat} (hp : Prime p) (hz : p ≤ z) (n t : Nat) :
    p ∣ offset n z t ↔ ¬ p ∣ n := by
  have hmod : p ∣ modulus z := dvd_prod (mem_primes.mpr ⟨hz, hp⟩)
  have hmul : p ∣ t * modulus z := Nat.dvd_trans hmod (Nat.dvd_mul_left _ _)
  rw [offset, ← Nat.dvd_add_iff_left hmul]
  constructor
  · intro hd hn
    have hnot : p ∉ retainedPrimes n z :=
      fun hm => (mem_retained.mp hm).2 hn
    have hc := coprime_prod hp (fun _ h => (mem_retained.mp h).1.2) hnot
    have he := hc.gcd_eq_one
    have hdiv : p ∣ 1 := by
      rw [← he]
      exact Nat.dvd_gcd (Nat.dvd_refl _) hd
    have hp2 := hp.1
    have := Nat.dvd_one.mp hdiv
    omega
  · intro hn
    exact dvd_prod (mem_retained.mpr ⟨⟨hz, hp⟩, hn⟩)

/-- Both summands must exceed one and have no prime factor at most z. -/
def Sifted (z x : Nat) : Prop :=
  2 ≤ x ∧ ∀ p : Nat, p ≤ z → Prime p → ¬ p ∣ x

def Pair (n z a b : Nat) : Prop :=
  a < b ∧ a + b = 2*n ∧ Sifted z a ∧ Sifted z b

theorem sieve {n z t : Nat} (h : offset n z t + 2 ≤ n) :
    Pair n z (n - offset n z t) (n + offset n z t) := by
  let d := offset n z t
  have hd : 0 < d := by
    have := base_pos n z
    unfold d offset
    omega
  change d + 2 ≤ n at h
  change Pair n z (n - d) (n + d)
  refine ⟨by omega, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · intro p hz hp hleft
    have iff' : p ∣ d ↔ ¬ p ∣ n := offset_dvd_iff hp hz n t
    by_cases hn : p ∣ n
    · have : p ∣ n - (n - d) := Nat.dvd_sub hn hleft
      rw [show n - (n - d) = d by omega] at this
      exact iff'.mp this hn
    · have := Nat.dvd_add hleft (iff'.mpr hn)
      rw [Nat.sub_add_cancel (by omega : d ≤ n)] at this
      exact hn this
  · intro p hz hp hright
    have iff' : p ∣ d ↔ ¬ p ∣ n := offset_dvd_iff hp hz n t
    by_cases hn : p ∣ n
    · exact iff'.mp ((Nat.dvd_add_iff_right hn).mpr hright) hn
    · exact hn ((Nat.dvd_add_iff_left (iff'.mpr hn)).mpr hright)

/-- Indexing by t = 0,...,k yields at least k+1 distinct unordered pairs.
Each pair is written in increasing order, and its larger entry increases with t. -/
theorem many_pairs {n z k : Nat} (h : (k+1) * modulus z + 2 ≤ n) :
    (∀ t ≤ k, Pair n z (n - offset n z t) (n + offset n z t)) ∧
    (∀ i j : Nat, i < j → n + offset n z i < n + offset n z j) := by
  constructor
  · intro t ht
    apply sieve
    have hprod := Nat.mul_le_mul_right (modulus z) ht
    have hbase := base_le_modulus n z
    rw [Nat.add_mul, Nat.one_mul] at h
    unfold offset
    omega
  · intro i j hij
    have := Nat.mul_lt_mul_of_pos_right hij (modulus_pos z)
    unfold offset
    omega

/-- Elementary prime divisor lemma, independent of the sieve. -/
theorem prime_factor {x : Nat} (hx : 2 ≤ x) : ∃ p, Prime p ∧ p ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hp : Prime x
    · exact ⟨x, hp, Nat.dvd_refl x⟩
    have hex : ∃ d, d ∣ x ∧ d ≠ 1 ∧ d ≠ x := by
      apply Classical.byContradiction
      intro hn
      apply hp
      refine ⟨hx, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr (Classical.byContradiction (fun h2 => hn ⟨d, hd, h1, h2⟩))
    obtain ⟨d, hd, h1, h2⟩ := hex
    have hd0 : d ≠ 0 := by
      intro heq
      rw [heq, Nat.zero_dvd] at hd
      omega
    have hdle := Nat.le_of_dvd (by omega : 0 < x) hd
    obtain ⟨p, hprime, hdiv⟩ := ih d (by omega) (by omega)
    exact ⟨p, hprime, Nat.dvd_trans hdiv hd⟩

theorem Sifted.large_divisor {x z : Nat} (hx : Sifted z x)
    {d : Nat} (hd : d ∣ x) (h : 2 ≤ d) : z < d := by
  obtain ⟨p, hp, hpd⟩ := prime_factor h
  have := Nat.le_of_dvd (by omega : 0 < d) hpd
  apply Nat.lt_of_not_ge
  intro hdz
  exact hx.2 p (by omega) hp (Nat.dvd_trans hpd hd)

/-- Any nontrivial factorization of a sifted integer starts at (z+1)^2. -/
theorem Sifted.prime {x z : Nat} (hx : Sifted z x) (h : x < (z+1)^2) :
    Prime x := by
  refine ⟨hx.1, fun d hd => ?_⟩
  obtain ⟨e, he⟩ := hd
  have hx2 := hx.1
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases he1 : e = 1
  · rw [he1, Nat.mul_one] at he
    exact Or.inr he.symm
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at he
    omega
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at he
    omega
  have hleft := hx.large_divisor (d := d) ⟨e, he⟩ (by omega)
  have hright := hx.large_divisor (d := e) ⟨d, he.trans (Nat.mul_comm _ _)⟩ (by omega)
  have hmul := Nat.mul_le_mul (show z+1 ≤ d by omega) (show z+1 ≤ e by omega)
  rw [← Nat.pow_two, ← he] at hmul
  omega

/-- A sufficient certificate for a Goldbach decomposition, not a claim
that such a z and t always exist. -/
theorem prime_pair {n z t : Nat} (h : offset n z t + 2 ≤ n)
    (hsq : n + offset n z t < (z+1)^2) :
    Prime (n - offset n z t) ∧ Prime (n + offset n z t) ∧
    (n - offset n z t) + (n + offset n z t) = 2*n := by
  obtain ⟨hlt, heq, hl, hr⟩ := sieve h
  exact ⟨hl.prime (Nat.lt_trans hlt hsq), hr.prime hsq, heq⟩

/-! ## Why this strategy cannot settle the conjecture -/

/-- Any positive d covering all the sieving primes by n or d must be
at least the base product, even without the extra exclusivity condition. -/
theorem base_le_of_cover {n z d : Nat} (hd : 0 < d)
    (cover : ∀ p ≤ z, Prime p → p ∣ n ∨ p ∣ d) : base n z ≤ d := by
  apply Nat.le_of_dvd hd
  apply prod_dvd (retained_nodup n z) (fun _ h => (mem_retained.mp h).1.2)
  intro p hp
  obtain ⟨⟨hbound, hprime⟩, hnot⟩ := mem_retained.mp hp
  exact (cover p hbound hprime).resolve_left hnot

/-- A necessary size bound for any pair produced by this rule. -/
theorem modulus_obstruction {n z d : Nat} (hd : 0 < d) (hfit : d + 2 ≤ n)
    (cover : ∀ p ≤ z, Prime p → p ∣ n ∨ p ∣ d) : modulus z < n^2 := by
  have hdiv : modulus z ∣ n*d := by
    apply prod_dvd (primes_nodup z) (fun _ h => (mem_primes.mp h).2)
    intro p hp
    obtain ⟨hbound, hprime⟩ := mem_primes.mp hp
    rcases cover p hbound hprime with hn | hd'
    · exact Nat.dvd_trans hn (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans hd' (Nat.dvd_mul_left _ _)
  have hn : 0 < n := by omega
  rw [Nat.pow_two]
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hn hd) hdiv)
    (Nat.mul_lt_mul_of_pos_left (by omega) hn)

/-- Success. For n=50, z=8 and t=0 the base product is 3*7=21. -/
theorem success_100 : Prime 29 ∧ Prime 71 ∧ 29 + 71 = 100 := by
  have h := prime_pair (n := 50) (z := 8) (t := 0) (by decide) (by decide)
  rw [show offset 50 8 0 = 21 by decide] at h
  exact h

/-- Failure of the rule, not of Goldbach. For n=29 the square threshold
forces z ≥ 5. The primes 2, 3, 5 already force 30 ∣ d. -/
theorem obstruction_58 (z t : Nat) :
    ¬ (offset 29 z t + 2 ≤ 29 ∧ 29 + offset 29 z t < (z+1)^2) := by
  rintro ⟨hfit, hsq⟩
  have hz : 5 ≤ z := by
    by_cases h : z + 1 ≤ 5
    · have := Nat.mul_le_mul h h
      rw [Nat.pow_two] at hsq
      omega
    · omega
  have hd : 0 < offset 29 z t := by
    have := base_pos 29 z
    unfold offset
    omega
  have hbase : base 29 5 ≤ offset 29 z t := by
    apply base_le_of_cover hd
    intro p hp hprime
    by_cases h : p ∣ 29
    · exact Or.inl h
    · exact Or.inr ((offset_dvd_iff hprime (by omega : p ≤ z) 29 t).mpr h)
  rw [show base 29 5 = 30 by decide] at hbase
  omega

/-- A genuine prime pair at 58 exists despite the failed square threshold. -/
theorem representation_58 : Prime 11 ∧ Prime 47 ∧ 11 + 47 = 58 :=
  ⟨(primeTest_spec _).mp (by decide), (primeTest_spec _).mp (by decide), rfl⟩

end GoldbachSieve

#print axioms GoldbachSieve.many_pairs
#print axioms GoldbachSieve.prime_pair
#print axioms GoldbachSieve.modulus_obstruction
#print axioms GoldbachSieve.success_100
#print axioms GoldbachSieve.obstruction_58
#print axioms GoldbachSieve.representation_58
