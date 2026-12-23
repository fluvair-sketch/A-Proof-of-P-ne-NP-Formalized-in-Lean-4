import OwnCommon
import OwnPark

/-! After choosing a normalized decider, only the time is still
quantified in the offending query. At equal length the rest of the
word is literally identical, including across different paddings. -/
namespace CoastlineQ.Own.Time
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j) {ι : Type}

def word (n t : ℕ) :=
  query (machine A) (2*n+3) t (Park.header A) (high (verdictAddr j)) ink

def suffix (n : ℕ) :=
  let w := 2*n+3
  let m := Park.header A
  let a := high (verdictAddr j)
  Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead ++
    Nat.toBits w m.outHead ++ (keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
    (initialValueBits (ink 0) ++ initialValueBits (ink 1))

theorem form (n t : ℕ) :
    word A n t=Nat.toBits (2*n+3) t ++ suffix A n := by
  simp only [word,format,typedInvHeader,suffix,List.append_assoc]

theorem equal_size {x y : Qualified A} (eq : length A x=length A y)
    (C : RawCircuit) (t : ℕ) :
    inv (packet A x) C t (Park.header A) (high (verdictAddr j)) ink =
    inv (packet A y) C t (Park.header A) (high (verdictAddr j)) ink := by
  change Binary.observe C (word A (length A x) t)=Binary.observe C (word A (length A y) t)
  rw [eq]

def joint (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  ∃ t, t<(packet A x).d ∧
    NativeFits (packet A x).w t (Park.header A) (high (verdictAddr j)) ∧
    ∀ i∈s, Binary.observe (C i) (word A (length A x) t)=true

theorem common (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∀ (ι : Type) (s : Finset ι) (C : ι → RawCircuit),
        portfolio A x s C → joint A x s C := by
  obtain ⟨k,H,shields⟩ := Park.paid A norm
  obtain ⟨J,failures⟩ := forced A
  refine ⟨max (max H J) (ample 16 k),fun x large ι s C h => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp large
  obtain ⟨u,v⟩ := max_le_iff.mp a
  obtain ⟨D,⟨w,hD,ok⟩,fee⟩ := shields x u
  obtain ⟨G,⟨wf,safe⟩,cost,checks⟩ := fuse_many (P:=packet A x) (D:=D) ⟨w,hD⟩ s C h.1
  let z := ∑ i∈s, tally (C i)
  have small : 8*16*(z*z)≤(length A x)^3 := by simpa only [z,pow_two] using h.2
  have charge := raw_charge (w:=(packet A x).w) rfl b small wf
    (by change G.length≤D.length+z at cost;omega)
  obtain ⟨t,m,l,q,p,read⟩ := (failures x v).2 G ⟨wf,safe,charge⟩
  obtain ⟨test,all⟩ := (checks _ _ _ _).mp read
  have pos := Park.pins A (ok _ _ _ _ p test) q
  rw [pos] at p all
  exact ⟨t,l,p,all⟩

def cut (x : Qualified A) (s : Finset ι) (C : ι → RawCircuit) :=
  ∀ t, t<(packet A x).d → ∃ i∈s, Binary.observe (C i) (word A (length A x) t)=false

theorem forbidden (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∀ (ι : Type) (s : Finset ι) (C : ι → RawCircuit), portfolio A x s C → ¬cut A x s C := by
  obtain ⟨N,h⟩ := common A norm
  refine ⟨N,fun x l ι s C w c => ?_⟩
  obtain ⟨t,b,_,all⟩ := h x l ι s C w
  obtain ⟨i,m,f⟩ := c t b
  exact Bool.false_ne_true (f.symm.trans (all i m))

theorem single (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∀ C : RawCircuit, candidate (packet A x) C →
        1024*C.encode.length≤(length A x)^3 →
        ∃ t<(packet A x).d, Binary.observe C (word A (length A x) t)=true := by
  obtain ⟨N,h⟩ := common A norm
  refine ⟨max N 8,fun x l C w bill => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨t,time,_,all⟩ := h x a Unit {()} (fun _ => C) (singleton A w bill b)
  exact ⟨t,time,all () (Finset.mem_singleton_self _)⟩

theorem pressure (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j), fast A ∧ Reset.marked A ∧
      ∀ L, ∃ x : Qualified A, L≤length A x ∧
        ∀ (ι : Type) (s : Finset ι) (C : ι → RawCircuit),
          portfolio A x s C → joint A x s C := by
  obtain ⟨u,B,h,norm⟩ := Reset.choose eq
  obtain ⟨N,p⟩ := common B norm
  refine ⟨u,B,h,norm,fun L => ?_⟩
  obtain ⟨x,l⟩ := grows B h (max L N)
  obtain ⟨a,b⟩ := max_le_iff.mp l
  exact ⟨x,a,p x b⟩

end
end CoastlineQ.Own.Time
#print axioms CoastlineQ.Own.Time.equal_size
#print axioms CoastlineQ.Own.Time.common
#print axioms CoastlineQ.Own.Time.forbidden
#print axioms CoastlineQ.Own.Time.pressure
