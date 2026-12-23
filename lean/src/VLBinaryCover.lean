import VLBinaryWindow

/-!
Ten legal, live representatives for all binary reports on the box.
The two choices of the first sign give either starting symbol. Two
independent bits of a length-13 prefix supply the parity coordinates.
-/
namespace VerifierLift.Binary
open Complexity PNP.TriangleSimulation
open LivePairs (Query view yes)
open Inventory (domain positive member on related)
open Complexity.SAT
variable {L : ℕ}

def digit (b : Bool) : Fin 5 := if b then 1 else 0
def bit (b : Bit) : Bool := decide (b=1)
def pattern (b : Bool) : CNF := [[⟨b,0⟩,⟨true,0⟩,⟨false,0⟩]]
def lead (b : Bool) : Query := ((pattern b).encode,[])
def tail (a c : Bit) := List.replicate 10 false ++ [bit c,false,bit a]
def point (b : Bool) (a c : Bit) : Query := ((pattern b).encode,tail a c)

theorem truth (big : 14≤L) (b : Bool) (p : List Bool) (le : p.length≤14) :
    ((pattern b).encode,p)∈positive L := by
  have sz : (pattern b).encode.length=14 := by cases b <;> rfl
  refine on.mpr ?_
  refine ⟨member.mpr ⟨sz.le.trans big,le.trans big⟩,p,⟨⟨pattern b,rfl,by change p.length≤(pattern b).encode.length+1;rw [sz];omega,?_⟩,?_⟩,List.prefix_rfl⟩
  · cases p with
    | nil => cases b <;> rfl
    | cons x t => cases b <;> cases x <;> rfl
  · exact (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (by cases b <;> decide)

theorem short (b : Bool) :
    first (lead b)=digit b ∧ tags (lead b) 1=((1,1),0) ∧ tags (lead b) 2=((1,1),0) := by
  have len : (raw (lead b)).length+2=2^5 := by cases b <;> rfl
  exact ⟨by cases b <;> rfl,silent len (by decide),silent len (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3900000 in
theorem values : ∀ (b : Bool) (a c : Bit),
    first (point b a c)=digit b ∧
    fast 12 45 (active (raw (point b a c)))=a ∧
    fast 12 (45^2) (active (raw (point b a c)))=c := by decide +kernel

theorem long (b : Bool) (a c : Bit) :
    first (point b a c)=digit b ∧
    tags (point b a c) 1=((0,1),a) ∧ tags (point b a c) 2=((0,0),c) := by
  have m : (raw (point b a c)).length=43 := by
    change (pair (pattern b).encode (tail a c)).length=43
    rw [pair_length]
    have e : (tail a c).length=13 := rfl
    rw [e];cases b <;> rfl
  have yes : marker 43 1=(0,1) ∧ marker 43 2=(0,0) := by
    have z := finite_audit 41
    change audit 43 at z
    rcases z with e|e|e|e|⟨r,s⟩
    · omega
    · omega
    · omega
    · omega
    · change (fast 12 45 left, fast 12 45 (right 43))=_ at r
      change (fast 12 (45^2) left, fast 12 (45^2) (right 43))=_ at s
      rw [fast_correct _ _ _ (by decide),fast_correct _ _ _ (by decide)] at r s
      exact ⟨r,s⟩
  obtain ⟨h,u,v⟩ := values b a c
  rw [fast_correct _ _ _ (by decide)] at u v
  simp only [tags,signal,clock,radius,m,yes.1,yes.2,pow_one,show 43+2=45 by rfl,h,u,v,and_self]

theorem present (big : 14≤L) (u : Query) (len : (raw u).length≤44) :
    ∃ v∈positive L, key u=key v := by
  obtain ⟨b,head⟩ : ∃ b, first u=digit b := by
    rcases head_symbol u with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rcases kinds u len with ⟨a,c⟩ | ⟨a,c⟩
  · obtain ⟨h,x,y⟩ := short b
    exact ⟨lead b,truth big b [] (by decide),by rw [key,key,head,h,a,c,x,y]⟩
  · let v := point b (signal u 1) (signal u 2)
    obtain ⟨h,x,y⟩ := long b (signal u 1) (signal u 2)
    refine ⟨v,truth big b (tail (signal u 1) (signal u 2)) (show 13≤14 by decide),?_⟩
    unfold v
    rw [key,key,head,h,x,y,tags,tags,a,c]

theorem saturated {k : ℕ} (le : k≤2) (eq : L=14) : Inventory.enlarged k L=domain L := by
  apply Finset.Subset.antisymm (fun _ h => (Inventory.enlarged_iff.mp h).1)
  intro u mem
  obtain ⟨a,b⟩ := member.mp mem
  have len : (raw u).length≤44 := by rw [raw,pair_length];omega
  obtain ⟨v,ok,same⟩ := present eq.ge _ len
  exact Inventory.enlarged_iff.mpr ⟨mem,v,ok,LivePairs.lower le (agrees same)⟩

theorem all_negative {k L : ℕ} (le : k≤2) (big : 14≤L) {u : Query}
    (len : (raw u).length≤44) (mem : u∈domain L) (no : ¬yes u) :
    u∈Inventory.missed k L := by
  obtain ⟨v,ok,same⟩ := present big _ len
  exact Inventory.wrong.mpr ⟨mem,no,v,ok,LivePairs.lower le (agrees same)⟩

end VerifierLift.Binary
