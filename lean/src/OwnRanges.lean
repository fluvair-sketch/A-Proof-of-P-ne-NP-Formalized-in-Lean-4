import OwnSlots

/-! Decode every head and every time once. At this layer the
alphabet size and number of tapes in the native checker are literal. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant.Early
open scoped Classical
noncomputable section

structure Ranges (D : TMDesc) (w B : ℕ) (C : RawCircuit) : Prop where
  well : C.TopologicallyWellFormed (width w)
  times : Bank (panel D w) C B (first D w)
  through : ∀ j≤B, Has (panel D w) C (fun x => x.t≤j)
  state : Bank (panel D w) C B (idNo D w)
  input : Bank (panel D w) C B (inNo D w)
  work : Bank (panel D w) C B (workNo D w)
  out : Bank (panel D w) C B (outNo D w)
  addr : ∀ i, Bank (panel D w) C B (addrNo D w i)

variable {D : TMDesc} {w B H b : ℕ} {C : RawCircuit}

theorem ranges (fit : D.w<w) (B : ℕ) :
    ∃ C : RawCircuit, Ranges D w B C ∧ C.length≤15*B+14*w+22 := by
  have nil := initial (panel D w)
  obtain ⟨A,e,a⟩ := buy nil (time (D:=D) nil) B
  obtain ⟨F,f,t⟩ := series (first D w) (B+1) (fun i h => a _ (Nat.le_of_lt_succ h)) e.top
  obtain ⟨G,g,u⟩ := buy f.top (state f.top fit) B
  obtain ⟨I,i,v⟩ := buy g.top (inp (D:=D) g.top) B
  obtain ⟨J,j,r⟩ := buy i.top (work (D:=D) i.top) B
  obtain ⟨O,o,y⟩ := buy j.top (out (D:=D) j.top) B
  obtain ⟨L,l,z⟩ := buy o.top (number (D:=D) 0 o.top) B
  obtain ⟨R,k,p⟩ := buy l.top (number (D:=D) 1 l.top) B
  have ok := o.trans (l.trans k)
  have wk := j.trans ok
  have ik := i.trans wk
  have gk := g.trans ik
  have fk := f.trans gk
  have price := (e.trans fk).fee
  rw [List.length_nil] at price
  refine ⟨R,⟨k.top,a.keep fk,fun q bound => gk.keep (t q (Nat.lt_succ_of_le bound)),
    u.keep ik,v.keep wk,r.keep ok,y.keep (l.trans k),?_⟩,by omega⟩
  intro s
  fin_cases s
  · exact z.keep k
  exact p

theorem header (q : Ranges D w B C) (limit : 2^D.w≤B) (m : Meta D.toTM.Q)
    (heads : metaAtMost B m) :
    Calc (panel D w) C 3 (fun x => x.m=m) := by
  have s := q.state m.state.val ((Nat.le_of_lt_succ m.state.isLt).trans limit)
  have i := q.input m.inputHead heads.1
  have j := q.work m.workHead heads.2.1
  have k := q.out m.outHead heads.2.2
  apply ((s.calc.and i.calc).and (j.calc.and k.calc)).adjust le_rfl
  intro x
  simp only [idNo,inNo,workNo,outNo]
  constructor
  · rintro ⟨⟨e,r⟩,u,v⟩
    have eq : x.m.state=m.state := Fin.ext e
    generalize x.m=z at eq r u v ⊢
    cases z
    cases m
    congr
  intro e
  rw [e]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

def respects (e : Span) (x : Reading D w) :=
  e.lo≤x.t ∧ x.t≤e.hi → ∀ i, x.a i=e.cell → x.v i=e.letter

theorem duration (q : Ranges D w B C) (e : Span) (lo : e.lo≤e.hi)
    (hi : e.hi≤B) (cell : index e.cell≤B) :
    Calc (panel D w) C 12 (respects e) := by
  have active := interval (b:=e.hi) (first D w) (fun j b => q.through j (b.trans hi)) lo
  have at_s (i : Fin 2) :=
    (location i q.well (q.addr i) e.cell cell).imp (letter (D:=D) i q.well e.letter)
  apply (active.imp ((at_s 0).and (at_s 1))).adjust le_rfl
  intro x
  constructor
  · intro g time i
    fin_cases i
    · exact (g time).1
    exact (g time).2
  exact fun g time => ⟨g time 0,g time 1⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.ranges
#print axioms CoastlineQ.Own.Bus.duration
