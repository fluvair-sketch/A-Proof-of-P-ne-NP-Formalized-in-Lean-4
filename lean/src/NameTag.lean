import NameSemantics

/-! On this infinite family the second column consists of zeros. The
first column is the input itself. Every row is printed, and a zero in
that column forces a zero ordinary row variable. No additional flag or
hidden advice is read. Both possible original sources have the same
middle question. The guarded part is an explicit experimental control. -/
namespace KnotRoundTrip.Next.NameSwap
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

def jobsFor (x : W) := jobs false x (List.replicate x.length false)
def panel (x : W) := board both (jobsFor x)
def label (s : Bool) (x : W) := text s (panel x) (col false (panel x))

theorem raw (x : W) (b : Bool) :
    compress (pair (originalBoard b) (jobsFor x))=panel x := by
  rw [no_reread,image];rfl
theorem entire (x : W) : col false (panel x)=x := by
  simp [panel,board,jobsFor,jobs,col]
theorem panel_fp : panel∈FP := by
  have z := (UnaryFn.length id_mem_FP).replicate_mem_FP false
  have t := mem_FP_pair (constFn_mem_FP (wire both)) (mem_FP_pair (constFn_mem_FP [false])
    (mem_FP_pair id_mem_FP z))
  exact t
theorem generate (s : Bool) : (fun z => text s z (col false z))∈FP :=
  text_fp s id_mem_FP (col_fp false)
theorem label_fp (s : Bool) : label s∈FP := by
  have p := mem_FP_comp panel_fp (generate s)
  exact p

theorem blank (x : W) : CNF.eval [] (expand (panel x))=true := by
  obtain ⟨s,_,_,u⟩ := parse both false x (List.replicate x.length false)
  have a : state (panel x)=both := s
  rw [formula,a]
  refine ⟨rfl,fun i _ => ⟨rfl,?_⟩⟩
  have e : taskAt (panel x) i=(read x i,read (List.replicate x.length false) i) := u i
  rw [e]
  have f : read (List.replicate x.length false) i=false := by
    rw [Elevator.Middle.read,List.getElem?_replicate]
    split <;> rfl
  rw [f]
  intro t
  exact Bool.false_ne_true (congrArg Prod.snd t)

theorem panel_yes (x : W) : asks (panel x) :=
  (yes _).mpr ⟨Assignment.get [],blank x⟩

theorem empty (s : Bool) (x : W) : ThreeSAT.Witness (label s x) [] := by
  rw [label,entire,text]
  refine ⟨⟨_,rfl,Nat.zero_le _,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (typed _ _ _)⟩
  change CNF.evalTotal (Assignment.get []) (body s (panel x) x)=true
  rw [evaluated]
  exact ⟨by cases s <;> exact ⟨rfl,rfl⟩,(pivot_spec x).2.2,blank x⟩

theorem test (s : Bool) (x : W) : Guard.first (label s x) ↔ s=true ∧ x∈SAT.language := by
  rw [label,entire,lead,and_iff_left (panel_yes _)]

/-- A positive address with exactly the same shape, bit length and
literal value in the two experiments. -/
theorem common (x : W) :
    (label false x).length=(label true x).length ∧
    Guard.start (label false x)=Guard.start (label true x) ∧
    (∀ s, ThreeSAT.Witness (label s x) []) ∧
    ∀ α : TotalAssignment,
      CNF.evalTotal (twist α) (body true (panel x) x)=CNF.evalTotal α (body false (panel x) x) := by
  have e : (label false x).length=(label true x).length := equal_size _ _
  exact ⟨e,by rw [Guard.start,Guard.start,Shores.span,Shores.span,e],fun s => empty s x,
    iso false (panel x) x⟩

theorem highest (s : Bool) (x : W) :
    Thread.best (label s x) (Guard.start (label s x)) ↔ ¬(s=true ∧ x∈SAT.language) := by
  rw [←test]
  constructor
  · rintro h ⟨w,v,t⟩
    exact not_lt_of_ge (h.2 _ (Shape.accepted v)) (Guard.higher v t)
  intro h
  exact ⟨Shape.accepted (empty _ _),fun _ q => Guard.lower h q⟩

end
end KnotRoundTrip.Next.NameSwap
