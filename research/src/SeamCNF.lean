import FlagResult
import SeamModel

/-! Only the polarity of a repeated literal changes between A
and B. Both append the same switch tests to the actual old B board.
The second new bit forces every low word to reach the first one. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

def post (G : Graph) (z : W) := wire G z G.size+1
def endAt (G : Graph) (z : W) := post G z+1
def force (G : Graph) (d : Bool) (z : W) : Clause :=
  [Lit.pos 2,⟨d,post G z⟩,⟨d,post G z⟩]
def lengthen (G : Graph) (z : W) : Clause :=
  [Lit.pos 2,Lit.pos (endAt G z),Lit.pos (endAt G z)]
def watch (G : Graph) (z : W) (i : ℕ) : Clause :=
  [Lit.negVar 2,Lit.pos (post G z),Lit.negVar i]
def guards (G : Graph) (z : W) (i : ℕ) : CNF :=
  [watch G z (site z i),watch G z (wire G z (i+1))]
def extra (G : Graph) (d : Bool) (z : W) : CNF :=
  force G d z::lengthen G z::(List.range G.size).flatMap (guards G z)
def formula (G : Graph) (d : Bool) (z : W) := Flags.formula G true z++extra G d z
def text (G : Graph) (d : Bool) (z : W) := (formula G d z).encode

theorem typed (G : Graph) (d : Bool) (z : W) : (formula G d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with l|l
  · exact Flags.typed _ _ _ _ l
  rcases List.mem_cons.mp l with rfl|m
  · rfl
  rcases List.mem_cons.mp m with rfl|t
  · rfl
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp t
  rcases List.mem_cons.mp p with rfl|v
  · rfl
  rw [List.mem_singleton.mp v];rfl

theorem identical (G : Graph) (d : Bool) (z : W) :
    (text G d z).length=(text G false z).length := by
  simp only [text,formula,CNF.encode_append,List.length_append,extra,CNF.encode_cons,
    force,Clause.encode_cons,doubleBits_length,Lit.encodeRaw_length]

theorem room (G : Graph) (d : Bool) (z : W) :
    endAt G z<width (formula G d z) := by
  have h : lengthen G z∈formula G d z :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have k : Lit.pos (endAt G z)∈lengthen G z :=
    List.mem_cons_of_mem _ List.mem_cons_self
  exact Nat.lt_succ_of_le (((Clause.var_le_maxVar k).trans
    (CNF.clause_maxVar_le_maxVar h)).trans (CNF.maxVar_le_encode_length _))

theorem far (G : Graph) (z : W) : 3<post G z ∧ Spot.spare z<post G z := by
  have ⟨a,b⟩ := Flags.before G z
  unfold Flags.startAt at *
  unfold post;omega

theorem below (z : W) (p : i<G.size) : site z i<post G z := by
  unfold post
  rw [wire,ite_eq_right G.pos.ne']
  unfold site;omega
theorem lowWire (z : W) (p : i≤G.size) : wire G z i<post G z := by
  have v := (Flags.before G z).1
  unfold post
  unfold wire
  split_ifs <;> omega

def emptyAt (G : Graph) (z : W) (a : TotalAssignment) :=
  ∀ i, i<G.size → a (site z i)=false ∧ a (wire G z (i+1))=false
def controls (G : Graph) (d : Bool) (z : W) (a : TotalAssignment) :=
  (a 2=false → a (post G z)=d ∧ a (endAt G z)=true) ∧
  (a 2=true → a (post G z)=false → emptyAt G z a)

theorem logic (G : Graph) (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (formula G d z)=true ↔
      CNF.evalTotal a (Flags.formula G true z)=true ∧ controls G d z a := by
  have u : Clause.evalTotal a (force G d z)=true ↔
      (a 2=false → a (post G z)=d) := by
    simp only [force,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,Lit.pos]
    cases d <;> cases a 2 <;> cases a (post G z) <;> decide
  have m : Clause.evalTotal a (lengthen G z)=true ↔
      (a 2=false → a (endAt G z)=true) := by
    simp only [lengthen,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal_pos_internal]
    cases a 2 <;> cases a (endAt G z) <;> decide
  have b (i) : Clause.evalTotal a (watch G z i)=true ↔
      (a 2=true → a (post G z)=false → a i=false) := by
    simp only [watch,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal_pos_internal,
      Lit.evalTotal_negVar_internal]
    cases a 2 <;> cases a (post G z) <;> cases a i <;> decide
  rw [formula,Pinned.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [extra,CNF.evalTotal,List.all_cons,Bool.and_eq_true,u,m,List.all_eq_true,
    List.mem_flatMap,List.mem_range,controls,emptyAt]
  constructor
  · rintro ⟨p,q,r⟩
    exact ⟨fun t => ⟨p t,q t⟩,fun x y i t =>
      ⟨(b _).mp (r _ ⟨i,t,List.mem_cons_self⟩) x y,
        (b _).mp (r _ ⟨i,t,List.mem_cons_of_mem _ List.mem_cons_self⟩) x y⟩⟩
  rintro ⟨p,q⟩
  refine ⟨fun t => (p t).1,fun t => (p t).2,?_⟩
  rintro c ⟨i,h,t⟩
  rcases List.mem_cons.mp t with rfl|w
  · exact (b _).mpr (fun x y => (q x y i h).1)
  rw [List.mem_singleton.mp w]
  exact (b _).mpr (fun x y => (q x y i h).2)

end
end KnotRoundTrip.Next.Seam
