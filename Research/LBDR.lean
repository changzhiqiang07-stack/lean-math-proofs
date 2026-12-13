import Std

/-!
A seven-job rational example under the common-threshold LBDR policy.
Use Lean 4.28.0 and run `lean LBDR.lean`. No external libraries are required.

The kernel checks the job parameters and priority order, all unilateral
deviations, the absence of threshold clipping at equilibrium, and a makespan
comparison with an explicit feasible schedule. The real-number inequality
involving e, optimality of the comparison schedule and general bounds appear
in LBDR.md. They are outside this finite certificate.
-/

namespace LBDR

abbrev Job := Fin 7
abbrev Machine := Fin 3
abbrev Profile := Job → Machine

def base (i : Job) : Rat := if i.val < 6 then 1 else 3
def rate (i : Job) : Rat := if i.val < 6 then 1/100 else 1/20
def threshold : Rat := 1/2
def ratio (i : Job) : Rat := base i / rate i
def length (i : Job) (t : Rat) : Rat := max threshold (base i - rate i * t)

/-- Assign jobs round-robin, with the last job on machine zero. -/
def equilibrium (i : Job) : Machine :=
  ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Three short jobs on each of two machines and the long job alone. -/
def comparator (i : Job) : Machine :=
  if i.val < 3 then 0 else if i.val < 6 then 1 else 2

def change (σ : Profile) (i : Job) (h : Machine) : Profile :=
  fun j => if i = j then h else σ j

/-- Replay the higher-priority jobs on the machine chosen by i. -/
def start (σ : Profile) (i : Job) : Rat :=
  (List.finRange 7).foldl (fun t j =>
    if j < i ∧ σ j = σ i then t + length j t else t) 0

def cost (σ : Profile) (i : Job) : Rat := start σ i + length i (start σ i)

def makespan (σ : Profile) : Rat :=
  (List.finRange 7).foldl (fun t j => max t (cost σ j)) 0

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem validOrder :
    0 < threshold ∧
    (∀ i : Job, threshold < base i ∧ 0 < rate i ∧ rate i < 1) ∧
    (∀ i j : Job, i < j → ratio j ≤ ratio i) := by
  decide +kernel

theorem noProfitableMove :
    ∀ i : Job, ∀ h : Machine, cost equilibrium i ≤ cost (change equilibrium i h) i := by
  decide +kernel

theorem noClipping :
    ∀ i : Job, threshold < length i (start equilibrium i) := by
  decide +kernel

theorem values :
    makespan equilibrium = (9781 / 2000 : Rat) ∧
    makespan comparator = (3 : Rat) ∧
    (8 / 5 : Rat) * makespan comparator < makespan equilibrium := by
  decide +kernel

#print axioms validOrder
#print axioms noProfitableMove
#print axioms noClipping
#print axioms values

end LBDR
