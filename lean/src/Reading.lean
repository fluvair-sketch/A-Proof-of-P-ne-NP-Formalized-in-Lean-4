import Difficulty

/-!
# Recording a bit and reconstructing a compatible opposite history

Two observations of a public history are easy to read. Either one alone
admits a fixed transport to the opposite side. Preserving BOTH records
requires one positive verification ticket between the two sides. This is a
search task, not an assertion that the old physical data was destroyed.
-/
namespace Reading
open Complexity PNP LivePairs LiveFork FixedTests Follow
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

/-- A ticket is enabled explicitly, so a dummy ticket always exists, even
for formulas accepting the empty word. -/
abbrev Ticket := Bool × Word
def dummy : Ticket := (false,[])
def valid (q : Query) (u : Ticket) := u.1 = true ∧ Ext q u.2
def check (q : Query) (u : Ticket) := decide (valid q u)
def record (q : Query) (b t : Bool) (u : Ticket) : Bool × Bool :=
  (t, (t ^^ b) ^^ check q u)

theorem zero (q : Query) : check q dummy = false := by simp [check,valid,dummy]

theorem positive (q : Query) (w : Word) : check q (true,w) = true ↔ Ext q w := by
  simp [check,valid]

/-- Identity for the first coordinate, public bit flip for the second. -/
theorem either (q : Query) (t : Bool) (u : Ticket) :
    (record q false t u).1 = (record q true t u).1 ∧
    (record q false t u).2 = (record q true (!t) u).2 := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem both (q : Query) (t s : Bool) (u v : Ticket) :
    record q false t u = record q true s v ↔ t = s ∧ check q u ≠ check q v := by
  unfold record
  cases t <;> cases s <;> cases check q u <;> cases check q v <;> decide

theorem same_ticket (q : Query) (t s : Bool) (u : Ticket) :
    record q false t u ≠ record q true s u := by
  intro eq
  exact ((both _ _ _ _ _).mp eq).2 rfl

def recover (q : Query) (u v : Ticket) : Word := if valid q u then u.2 else v.2

theorem extract {q : Query} {t s : Bool} {u v : Ticket}
    (h : record q false t u = record q true s v) : Ext q (recover q u v) := by
  have ne := ((both _ _ _ _ _).mp h).2
  by_cases hu : valid q u
  · rw [recover,ite_eq_left hu]; exact hu.2
  · have hv : valid q v := by
      by_contra no
      exact ne ((decide_eq_false hu).trans (decide_eq_false no).symm)
    rw [recover,ite_eq_right hu]; exact hv.2

theorem compatible (q : Query) :
    (∃ t s u v, record q false t u = record q true s v) ↔ yes q := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact ⟨_,extract h⟩
  · rintro ⟨w,hw,pre⟩
    refine ⟨false,false,dummy,(true,w),(both _ _ _ _ _).mpr ⟨rfl,?_⟩⟩
    rw [zero,(positive q w).mpr ⟨hw,pre⟩]
    decide

/-- Reuse of a possible mate is allowed in this totality statement. It is
not an assertion of a measure-preserving permutation of all histories. -/
theorem every_history (q : Query) :
    (∀ t u, ∃ v, record q false t u = record q true t v) ↔ yes q := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h false dummy
    exact (compatible q).mp ⟨_,_,_,_,hv⟩
  · rintro ⟨w,hw,pre⟩ t u
    cases e : check q u with
    | false =>
      exact ⟨(true,w),(both _ _ _ _ _).mpr ⟨rfl,by rw [e,(positive q w).mpr ⟨hw,pre⟩];decide⟩⟩
    | true => exact ⟨dummy,(both _ _ _ _ _).mpr ⟨rfl,by rw [e,zero];decide⟩⟩

/-- A uniform machine allowed to return ANY opposite pair, not just a
prescribed mate, must still produce a witness in one component. -/
def Matcher := ∃ (f g : Word → Word), f ∈ FP ∧ g ∈ FP ∧ ∀ q, yes q →
    ∃ t s a b : Bool, record q false t (a,f (packed q)) = record q true s (b,g (packed q))

def FixedMate := ∃ g ∈ FP, ∀ q, yes q →
    record q false false dummy = record q true false (true,g (packed q))

theorem special (q : Query) (w : Word) :
    record q false false dummy = record q true false (true,w) ↔ Ext q w := by
  rw [both,zero,← positive]
  cases check q (true,w) <;> decide

theorem weaker (h : FixedMate) : Matcher := by
  obtain ⟨g,hg,ok⟩ := h
  exact ⟨fun _ => [],g,constFn_mem_FP [],hg,fun q l => ⟨false,false,false,true,ok q l⟩⟩

/-- Each candidate can be tested independently; union is a single P test. -/
theorem decides (h : Matcher) : PrefixLanguage.language ∈ P := by
  obtain ⟨f,g,hf,hg,ok⟩ := h
  have a : FPPred fun z => ∃ q, z = packed q ∧ Ext q (f z) := exists_decisionFn_of_mem_P (success hf)
  have b : FPPred fun z => ∃ q, z = packed q ∧ Ext q (g z) := exists_decisionFn_of_mem_P (success hg)
  apply FPPred.mem_P
  refine (a.or b).of_iff ?_
  intro z
  constructor
  · rintro (⟨q,rfl,w⟩|⟨q,rfl,w⟩)
    · exact ⟨q.1,q.2,rfl,_,w⟩
    · exact ⟨q.1,q.2,rfl,_,w⟩
  · rintro ⟨x,p,rfl,live⟩
    obtain ⟨t,s,c,d,e⟩ := ok (x,p) live
    have valid := extract e
    unfold recover at valid
    split at valid
    · exact Or.inl ⟨(x,p),rfl,valid⟩
    · exact Or.inr ⟨(x,p),rfl,valid⟩

theorem of_decision (h : PrefixLanguage.language ∈ P) : FixedMate := by
  have hp := mem_P_preimage (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [true])) h
  obtain ⟨g,hg,works⟩ := Follow.run _ hp
  refine ⟨g,hg,fun q l => (special q _).mpr (works q l ?_)⟩
  intro p _ b forced
  change pair q.1 p ++ [true] ∈ pairLang PrefixLanguage.Live ↔ b = true
  rw [show pair q.1 p ++ [true] = pair q.1 (p ++ [true]) by exact List.append_assoc _ _ _,mem_pairLang_pair]
  exact (forced.2 true).trans eq_comm

theorem criterion : ArithmeticTransfer.SourceTransfer ↔ ¬ Matcher := by
  rw [r1_language]
  exact ⟨fun h m => h (decides m),fun h p => h (weaker (of_decision p))⟩

theorem prescribed : ArithmeticTransfer.SourceTransfer ↔ ¬ FixedMate := by
  rw [r1_language]
  exact ⟨fun h m => h (decides (weaker m)),fun h p => h (of_decision p)⟩
end
end Reading
