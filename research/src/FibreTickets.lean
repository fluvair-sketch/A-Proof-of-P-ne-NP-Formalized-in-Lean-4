import FibreOrient

/-! A complete explicit ticket policy for the oriented tasks.
The same two-bit setting works at the high corner; no SAT solver
is called, even at the potentially exceptional fibre. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def readyBoard (z : Bits) := Overall.clean z ∧ last (task z)
theorem all_ones (v : ∀ i, a i=true) (f : last φ) (n : ℕ) :
    zone φ n a := by
  induction φ generalizing n with
  | nil => rfl
  | cons c φ ih =>
    obtain ⟨x,y,w,rfl,g⟩ := f c List.mem_cons_self
    rw [zone,Overall.Expand.split]
    refine ⟨.inr (.inr (v _)),.inr (.inr (v _)),.inr (.inl ?_),
      ih (fun c h => f c (List.mem_cons_of_mem _ h)) _⟩
    simp [Lit.evalTotal,Lit.mapVar,v,g]

theorem physical_high (c : readyBoard z) (b : Bool) : Single.safe z b idBits := by
  constructor
  · simp [enabled,idBits]
  have g : ∀ i, skip 3 idBits i=true := fun _ => decide_eq_true (by omega)
  exact all_ones g c.2 _

def highTicket (z : Bits) (b : Bool) := issue z b idBits
theorem high (c : readyBoard z) (b : Bool) :
    target z b (highTicket z b) :=
  deliver c.1 (physical_high c b) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem high_fp (b : Bool) : (fun z => highTicket z b)∈FP :=
  issued_fp (d:=true) b idBits 2 (fun _ g => decide_eq_true g)

def answer (s t h x y l b : Bool) (z : Bits) :=
  if Gate.slot s t h x y l=Gate.slot true true true false false true then highTicket z b
  else ticket s t h x y l b z
theorem answer_fp (s t h x y l b : Bool) : answer s t h x y l b∈FP := by
  unfold answer
  split
  · exact high_fp _
  exact ticket_fp _ _ _ _ _ _ _
theorem every_slot (c : readyBoard z) (s t h x₀ y₀ l b : Bool)
    (d : Gate.address h x₀ y₀) :
    verified z b s t h x₀ y₀ l (answer s t h x₀ y₀ l b z) := by
  rw [answer];split
  · next e =>
    simp [Gate.slot] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    exact high c _
  next e =>
    apply Single.yes c.1 _ _
    apply (actual _ _ _ _ _ _ _).mpr
    refine ⟨d.1,d.2,fun w u _ k v => ?_⟩
    exact e (by rw [k,v,w,d.1 w,d.2 w,u])

def service (z : Bits) :=
  ∀ s t h x y l b, Gate.address h x y → verified z b s t h x y l (answer s t h x y l b z)
theorem supplies (c : readyBoard z) : service z :=
  fun s t h x y l b e => every_slot c s t h x y l b e
theorem criterion (c : readyBoard z) : Tandem.test z := (present c.1).mp ⟨_, high c false⟩

theorem equality (c : readyBoard z) :
    (∀ b s, Gate.count (Gate.occupiedBit false b z s)=20) ∧
    (∀ b, Gate.parity false b z true false false true=false) ∧
    (∀ b s, ContractibleSpace ↥(rays z b s)) ∧
    ∀ s, rays z false s=rays z true s := by
  have k := criterion c
  refine ⟨fun b s => by rw [Gate.counts c.1];simp [k],fun b => ?_,
    fun b s => (fills c.1).mpr (.inr (.inr k)),fun s => ?_⟩
  · rw [Bool.eq_false_iff,ne_eq,Gate.raw_parity c.1]
    simp [k]
  apply Set.Subset.antisymm (dominates _ _)
  intro p h
  obtain ⟨t,q,r⟩ := h
  refine ⟨t,q,?_⟩
  by_contra u
  exact ((precise c.1).mp ⟨r,u⟩).2.2.2.2.2.2 k

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
