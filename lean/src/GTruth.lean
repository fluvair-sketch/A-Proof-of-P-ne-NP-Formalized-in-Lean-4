import GCodec

/-! Empty is always an actual witness. Existence of a witness
whose first bit is true is equivalent to the arbitrary SAT source. -/
namespace KnotRoundTrip.Next.Guard
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section

theorem legal (φ : CNF) : (out φ).Is3CNF := CNF.to3Aux_is3CNF _ _

theorem empty_eval (φ : CNF) (shape : φ.Is3CNF) (j : ℕ) :
    CNF.evalTotal (Assignment.get []) (CNF.to3Aux j (guarded φ)).1=true := by
  induction φ generalizing j with
  | nil => simp only [guarded,List.map_nil,List.nil_append,tail,CNF.to3Aux,Clause.to3CNF];rfl
  | cons c t ih =>
    have r := CNF.is3CNF_cons.mp shape
    have l : c.length=3 := r.1
    change CNF.evalTotal _ (CNF.to3Aux j (prepend c::guarded t)).1=true
    rw [CNF.to3Aux];dsimp only
    rw [Pinned.eval_append,Bool.and_eq_true]
    refine ⟨?_,ih r.2 _⟩
    obtain _|⟨a,c⟩ := c
    · simp at l
    obtain _|⟨b,c⟩ := c
    · simp at l
    obtain _|⟨d,c⟩ := c
    · simp at l
    have z : c=[] := by simpa using l
    subst c
    simp only [prepend,Clause.mapVar,List.map_cons,List.map_nil,Clause.to3CNF]
    rfl

theorem empty (z : W) : ThreeSAT.Witness (word z) [] := by
  obtain ⟨φ,e,h⟩ := Lift.canonical z
  rw [exact e]
  exact ⟨⟨_,rfl,Nat.zero_le _,empty_eval φ h _⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal _)⟩

def rest (a : TotalAssignment) : TotalAssignment := fun j => a (j+1)
theorem renamed (c : Clause) (a : TotalAssignment) :
    Clause.evalTotal a (c.mapVar (·+1))=Clause.evalTotal (rest a) c := by
  simp only [Clause.mapVar,Clause.evalTotal,List.any_map];rfl

theorem semantics (φ : CNF) (a : TotalAssignment) :
    CNF.evalTotal a (guarded φ)=(!a 0 || CNF.evalTotal (rest a) φ) := by
  induction φ with
  | nil =>
    simp only [guarded,List.map_nil,List.nil_append,tail,pin,CNF.evalTotal,
      Clause.evalTotal,List.all_nil,List.all_cons,List.any_cons,List.any_nil,
      Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal]
    cases a 0 <;> rfl
  | cons c t ih =>
    have step : Clause.evalTotal a (prepend c)=(!a 0 || Clause.evalTotal (rest a) c) := by
      rw [← renamed];rfl
    change (Clause.evalTotal a (prepend c) && CNF.evalTotal a (guarded t))=
      (!a 0 || (Clause.evalTotal (rest a) c && CNF.evalTotal (rest a) t))
    rw [step,ih];cases a 0 <;> simp

def first (x : W) := ∃ w, ThreeSAT.Witness x w ∧ Assignment.get w 0=true

theorem gate (φ : CNF) : first (out φ).encode ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨w,⟨⟨ψ,u,_,s⟩,_⟩,bit⟩
    have eq := CNF.encode_injective u
    subst ψ
    have yes := CNF.evalTotal_to3Aux_sound_internal _ (counter φ) (guarded φ)
      (show CNF.evalTotal (Assignment.get w) (out φ)=true from s)
    rw [semantics,bit] at yes
    exact (CNF.satisfiable_iff_functionSatisfiable_internal φ).mpr ⟨_,yes⟩
  intro h
  obtain ⟨β,ok⟩ := (CNF.satisfiable_iff_functionSatisfiable_internal φ).mp h
  let a : TotalAssignment := fun j => if j=0 then true else β (j-1)
  have clean : rest a=β := by funext i;simp [a,rest]
  have hit : CNF.evalTotal a (guarded φ)=true := by rw [semantics,clean,ok];simp
  have fresh : ∀ c∈guarded φ, ∀ l∈c, l.var<counter φ := by
    intro c hc l hl
    exact Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
      (CNF.clause_maxVar_le_maxVar hc)).trans (CNF.maxVar_le_encode_length _))
  obtain ⟨g,match',done⟩ := CNF.exists_evalTotal_to3Aux_internal _ _ _ fresh hit
  let n := (out φ).encode.length+1
  let w := Assignment.ofFn n g
  have bounded : w.length=n := Assignment.ofFn_length _ _
  have sat : CNF.eval w (out φ)=true := by
    rw [←CNF.evalTotal_get_internal]
    refine Eq.trans (b:=CNF.evalTotal g (out φ)) ?_ done
    apply CNF.evalTotal_eq_of_agree_internal
    intro c hc l hl
    exact Assignment.ofFn_get _ (Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
      (CNF.clause_maxVar_le_maxVar hc)).trans (CNF.maxVar_le_encode_length _)))
  refine ⟨w,⟨⟨_,rfl,bounded.le,sat⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal _)⟩,?_⟩
  have e : Assignment.get w 0=g 0 := Assignment.ofFn_get _ (Nat.succ_pos _)
  rw [e,match' _ (Nat.succ_pos _)]
  rfl

theorem depends (z : W) : first (word z) ↔ z∈SAT.language := by
  obtain ⟨φ,e,s⟩ := Lift.canonical z
  have t : z∈SAT.language ↔ ThreeSAT.reduction z∈ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem z
  rw [t,e,ThreeSAT.encode_mem_language_iff,and_iff_right s,exact e,gate]
end
end KnotRoundTrip.Next.Guard
