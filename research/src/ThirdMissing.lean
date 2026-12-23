import ThirdSharp
import ThirdChoice

/-! One concrete checker with both YES and NO packets. It has the same
bound and exact-row interface as PacketCut, not the historical native
compiler. On one fixed three-bit packet any proper subset of the
65,536 specified addresses can be passed by a single 16-bit code.
No allowed code, even of length 27, passes all addresses. -/
namespace CoastlineQ.Missing
open Complexity Complexity.SAT Elevator Elevator.Third Elevator.Third.Slices
open scoped Classical
noncomputable section

def label (x : Bits) : Label := fun i => Circuit.atBit x i.val
def key (c : Bits) := label (c.take 16)
def omitted (c : Bits) := List.ofFn (key c)
def fixedPacket : Bits := [false,false,false]
def q : Polynomial ℕ := Polynomial.C 16
def width (_ : Bits) := 16
def body : Language := {x | pairFst (pairFst x)=[true] ∨ pairSnd x≠omitted (pairSnd (pairFst x))}
def answer (x : Bits) := if pairFst x=[true] then (Paper.Panel.sample false).encode
  else (Slices.forced (key (pairSnd x))).encode

theorem size (c : Bits) : (omitted c).length=16 := List.length_ofFn
theorem recover (s : Label) : key (List.ofFn s)=s := by
  funext i
  have p : (List.ofFn s).length=16 := List.length_ofFn
  rw [key,List.take_of_length_le p.le,label,Circuit.atBit,List.getElem?_eq_getElem
    (i.isLt.trans_eq p.symm),List.getElem_ofFn];rfl

theorem exact (p c r : Bits) :
    pair (pair p c) r∈body ↔ p=[true] ∨ r≠omitted c := by
  simp only [body,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem small {g : Bits → Bits} (fp : g∈FP) (F : Label → Bits) :
    (fun x => F (key (g x)))∈FP :=
  mem_FP_of_bounded_key (take_mem_FP fp (UnaryFn.const 16)) (L:=16)
    (fun _ => List.length_take_le _ _) (fun s => F (label s))

theorem rules : Cross.Rows Set.univ body width q := by
  refine ⟨?_,fun _ => by simp [width,q],fun p _ _ _ => Set.mem_univ p,?_⟩
  · have m := Middle.word_eq (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
      (constFn_mem_FP [true])
    have a := small (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (fun b => List.ofFn b)
    exact (m.or (Middle.word_eq pairSnd_mem_FP a).not).mem_P
  · intro p c r _ ne
    exact (exact p c r).mpr (Or.inr fun e => ne ((congrArg List.length e).trans (size c)))

theorem check (p c : Bits) : Pass bodyᶜ q p c ↔ p=[true] := by
  rw [Cross.row_iff rules]
  constructor
  · rintro ⟨_,all⟩
    exact ((exact _ _ _).mp (all (omitted c) (size c))).resolve_right (not_not.mpr rfl)
  · intro h
    exact ⟨Set.mem_univ _,fun r _ => (exact _ _ _).mpr (Or.inl h)⟩

theorem quick : answer∈FP := by
  have h := Middle.word_eq pairFst_mem_FP (constFn_mem_FP [true])
  exact h.ite_mem_FP (constFn_mem_FP _) (small pairSnd_mem_FP (fun b => (Slices.forced b).encode))

theorem concrete (p c : Bits) (ne : p≠[true]) :
    panel answer p c=Slices.forced (key c) := by
  rw [panel,answer,pairFst_pair,pairSnd_pair,ite_eq_right ne,kept]

theorem reduction : CorrectReduction bodyᶜ q answer := by
  intro p c
  rw [check]
  by_cases h : p=[true]
  · rw [panel,answer,pairFst_pair,ite_eq_left h,Screen.holds,CNFSAT.encode_mem_language_iff,
      Paper.Panel.sat]
    exact iff_of_false Bool.false_ne_true (not_not.mpr h)
  · rw [concrete _ _ h]
    exact iff_of_true (active _) h

theorem packets (p : Bits) : Original Set.univ width body p ↔ p=[true] := by
  rw [Cross.original rules]
  exact ⟨fun ⟨c,_,v⟩ => (check p c).mp v,
    fun h => ⟨[],Nat.zero_le _,(check p []).mpr h⟩⟩

theorem fast : {p | Original Set.univ width body p}∈P :=
  ((Middle.word_eq id_mem_FP (constFn_mem_FP [true])).of_iff (fun p => (packets p).symm)).mem_P

theorem missing_one (s : Label) :
    let c := List.ofFn s
    c.length=16 ∧ c.length≤fixedPacket.length^3 ∧
      (∀ b, holds (panel answer fixedPacket c) b ↔ b≠s) ∧
      (∀ r : Bits, pair (pair fixedPacket c) r∈body ↔ r≠c) := by
  intro c
  have l : c.length=16 := List.length_ofFn
  have k : key c=s := recover s
  refine ⟨l,by rw [l];decide,fun b => ?_,fun r => ?_⟩
  · rw [concrete _ _ (by decide : fixedPacket≠[true]),k,one]
  · rw [exact,omitted,k,or_iff_right (by decide : fixedPacket≠[true])]

theorem separation :
    (∀ S : Set Label, S≠Set.univ → ∃ c : Bits, c.length≤fixedPacket.length^3 ∧
      ∀ b∈S, holds (panel answer fixedPacket c) b) ∧
    ¬(∃ c : Bits, c.length≤fixedPacket.length^3 ∧ ∀ b, holds (panel answer fixedPacket c) b) := by
  constructor
  · intro S ne
    have miss : ∃ s, s∉S := by
      by_contra! all
      exact ne (Set.eq_univ_of_forall all)
    obtain ⟨s,out⟩ := miss
    obtain ⟨_,l,h,_⟩ := missing_one s
    exact ⟨_,l,fun b m => (h b).mpr fun e => out (e ▸ m)⟩
  · rw [←packet rules reduction,packets]
    decide

theorem simultaneous :
    ¬Original Set.univ width body fixedPacket ∧
    ∃ (n : ℕ) (D : TM n) (P₀ : Polynomial ℕ),
      (Cache.machine D).DecidesInTime Cross.rule P₀.eval ∧
      ∀ c : Bits, c.length≤fixedPacket.length^3 → Cross.paid D (panel answer fixedPacket c) := by
  have no : ¬Original Set.univ width body fixedPacket := by rw [packets];decide
  obtain ⟨n,D,t,ok,h⟩ := Cross.universal_control
  exact ⟨no,n,D,t,ok,(h _ _ _ reduction fixedPacket).1.mp (mt (Cross.original rules _).mpr no)⟩

end
end CoastlineQ.Missing
#print axioms CoastlineQ.Missing.rules
#print axioms CoastlineQ.Missing.quick
#print axioms CoastlineQ.Missing.reduction
#print axioms CoastlineQ.Missing.fast
#print axioms CoastlineQ.Missing.separation
#print axioms CoastlineQ.Missing.simultaneous
