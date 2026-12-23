import EFormula

/-! Read the semantic constraints of the native controller. Short
assignments read false outside their domain. The sentinel makes every
legal answer a strict extension of the parent and its child. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT SixPorts
open scoped Classical
noncomputable section
variable {L i : ℕ} {a : Role} {p w : Bits}

def permitted (a : Role) (b : Bool) := a=none ∨ a=some b

theorem front (e : head a L p <+: w) :
    CNF.eval w (require L)=true ↔ Assignment.get w (width L+1)=true ∧
      permitted a (Assignment.get w (width L)) := by
  obtain ⟨l,r⟩ := roles e
  simp only [require,CNF.eval_cons,CNF.eval_nil,Clause.eval,Lit.eval,force,
    Lit.negVar,Lit.pos,List.any_cons,List.any_nil,l,r]
  cases a with
  | none => simp [role,permitted]
  | some b =>
    cases b <;> cases Assignment.get w (width L) <;> simp [role,permitted]

theorem gate (e : head a L p <+: w) (h : i<L) :
    CNF.eval w (rule L i)=true ↔
    (i<p.length → Assignment.get w (variableAt L i)=Assignment.get p i) ∧
    (i=p.length → Assignment.get w (variableAt L i)=Assignment.get w (width L)) := by
  obtain ⟨l,r,t⟩ := data e h
  simp only [rule,CNF.eval_cons,CNF.eval_nil,Clause.eval,Lit.eval,force,
    Lit.negVar,Lit.pos,List.any_cons,List.any_nil,l,r,t,turn,mark]
  generalize Assignment.get w (variableAt L i) = x
  generalize Assignment.get w (width L) = y
  generalize Assignment.get p i = z
  rcases lt_trichotomy i p.length with lt|eq|gt
  · cases z <;> cases x <;> simp [lt,lt.ne]
  · cases x <;> cases y <;> simp [eq]
  simp [gt.ne',not_lt_of_ge gt.le]

structure Matches (a : Role) (L : ℕ) (p w : Bits) : Prop where
  sentry : Assignment.get w (width L+1)=true
  mode : permitted a (Assignment.get w (width L))
  prior : ∀ i, i<p.length → Assignment.get w (variableAt L i)=Assignment.get p i
  branch : Assignment.get w (variableAt L p.length)=Assignment.get w (width L)

theorem constraints (e : head a L p <+: w) (h : p.length<L) :
    CNF.eval w (controls L)=true ↔ Matches a L p w := by
  rw [controls,CNF.eval_append,Bool.and_eq_true,front e]
  have block : CNF.eval w ((List.range L).flatMap (rule L)) = true ↔
      ∀ i, i<L → CNF.eval w (rule L i)=true := by
    simp only [CNF.eval,List.all_eq_true,List.mem_flatMap,List.mem_range]
    constructor
    · exact fun ok i hi c m => ok c ⟨i,hi,m⟩
    rintro ok c ⟨i,hi,m⟩
    exact ok i hi c m
  rw [block]
  constructor
  · rintro ⟨⟨t,b⟩,f⟩
    have step (i) (hi : i<L) := (gate e hi).mp (f i hi)
    exact ⟨t,b,fun i hi => (step _ (hi.trans h)).1 hi,(step _ h).2 rfl⟩
  intro m
  exact ⟨⟨m.sentry,m.mode⟩,fun i hi => (gate e hi).mpr
    ⟨m.prior i,fun eq => eq.symm ▸ m.branch⟩⟩

theorem longer (e : Matches a L p w) : width L+1<w.length := by
  by_contra! h
  exact Bool.false_ne_true ((Assignment.get_of_length_le h).symm.trans e.sentry)

end
end KnotRoundTrip.Next.Ports
