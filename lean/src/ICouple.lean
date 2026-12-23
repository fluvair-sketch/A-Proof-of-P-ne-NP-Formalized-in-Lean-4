import ICopy
import HJoint
import GMax

/-! The three effects occur on one physical formula without passing
between a decision instance and an unrelated example. No claim is made
that a correct gate necessarily rejects a non-maximal address. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests ForkCover
open Ports (Bits tile)
open scoped Classical
noncomputable section
variable {x y : Bits} {i b : Bool}

theorem read_digit (i : Bool) : Assignment.get (tile i) 4=i := rfl

theorem nonterminal (h : ThreeSAT.Witness x []) (i : Bool) :
    ¬ ThreeSAT.Witness (print x) (tile i) := by
  intro ok
  obtain ⟨φ,src⟩ := source h
  have m := (decode src ok).1
  cases i
  · exact Bool.false_ne_true (m.sentry rfl)
  exact Bool.false_ne_true m.mark.symm

def patch (b : Bool) := tile b ++ [b,true]
theorem deliver (t : ThreeSAT.Witness x y) (b : Bool) (eq : Assignment.get y 0=b) :
    yes (child (ask x b) b) := by
  have q := (beyond (patch b) rfl y).trans eq
  have ok : Allowed (patch b++y) :=
    ⟨rfl,q.symm,fun h => False.elim (Bool.false_ne_true h),fun _ => rfl⟩
  refine ⟨_,write t rfl ok,true::y,?_⟩
  change (tile b++[b])++true::y = (tile b++[b,true])++y
  simp

theorem answer (h : ThreeSAT.Witness x []) (i b : Bool) :
    yes (child (ask x i) b) ↔ b=i ∧ (i=false ∨ Guard.first x) := by
  constructor
  · rintro ⟨w,t,e⟩
    obtain ⟨φ,src⟩ := source h
    obtain ⟨m,ok⟩ := decode src t
    have r := (Ports.specify (p:=tile i) (b:=b)).mp e
    have mark : Assignment.get w 4=i := (r.2.1 4 (by cases i <;> decide)).trans (read_digit i)
    have branch : Assignment.get w 8=b := r.2.2
    refine ⟨branch.symm.trans (m.mark.symm.trans mark),?_⟩
    cases i with
    | false => exact .inl rfl
    | true => exact .inr ⟨_,ok,(value _ _ 0 (Nat.zero_le _)).trans
        (m.copy.symm.trans (m.mark.symm.trans mark))⟩
  rintro ⟨rfl,l|r⟩
  · subst b;exact deliver h false rfl
  obtain ⟨y,t,o⟩ := r
  cases b
  · exact deliver h false rfl
  exact deliver t true o

theorem forced (h : ThreeSAT.Witness x []) (i b : Bool) :
    Forced (ask x i) b ↔ b=i ∧ (i=false ∨ Guard.first x) := by
  constructor
  · intro f
    exact (answer h _ _).mp ((f.2 b).mpr rfl)
  rintro ⟨rfl,active⟩
  exact ⟨nonterminal h _,fun c => (answer h _ c).trans (and_iff_left active)⟩

def pair (x : Bits) := Set.range (ask x)
theorem involved (h : ThreeSAT.Witness x []) :
    Switch.collision (pair x) ↔ Guard.first x := by
  rw [Switch.reduction]
  constructor
  · intro m
    obtain ⟨_,⟨i,rfl⟩,f⟩ := m true
    obtain ⟨e,p⟩ := (forced h _ _).mp f
    exact p.resolve_left (fun a => Bool.false_ne_true (e.trans a).symm)
  intro first' b
  exact ⟨_,⟨b,rfl⟩,(forced h _ _).mpr ⟨rfl,.inr first'⟩⟩

def read (z : Bits) := Assignment.get (pairSnd z) 4=true
theorem readable : FPPred read := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 4)
theorem known (h : ThreeSAT.Witness x []) (q : Query) (m : q∈pair x)
    (b : Bool) (f : Forced q b) : read (packed q) ↔ b=true := by
  obtain ⟨i,rfl⟩ := m
  rw [read,packed,pairSnd_pair,((forced h i b).mp f).1]
  rfl

theorem best (h : ThreeSAT.Witness x []) :
    Thread.best (print x) (Guard.start (print x)) ↔ ¬Switch.collision (pair x) := by
  rw [involved h,←first h]
  constructor
  · rintro hi ⟨w,t,b⟩
    exact not_lt_of_ge (hi.2 _ (Shape.accepted t)) (Guard.higher t b)
  intro nope
  exact ⟨Shape.accepted (blank h),fun _ p => Guard.lower nope p⟩

theorem opposed (h : ThreeSAT.Witness x []) (hit : Switch.collision (pair x)) :
    (∀ i, Forced (ask x i) i) ∧
    Physical (ask x false) (ask x true) ∧
    exposed 2 (ask x false)=exposed 2 (ask x true) := by
  obtain ⟨φ,src⟩ := source h
  exact ⟨fun i => (forced h i i).mpr ⟨rfl,.inr ((involved h).mp hit)⟩,
    physical src.code src.typed _ _⟩

theorem original (z : Bits) : Switch.collision (pair (Guard.word z)) ↔ z∈SAT.language :=
  (involved (Guard.empty z)).trans (Guard.depends z)

theorem cheap (b : Bool) : (fun z => packed (ask (Guard.word z) b))∈FP := by
  have ok := mem_FP_pair (mem_FP_comp Guard.word_fp poly) (constFn_mem_FP (tile b))
  exact ok

end
end KnotRoundTrip.Next.Floor
