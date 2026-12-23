import PlainFrame

/-! Control experiment as an infinite family of public 3-CNFs, not an
oracle. At width two, guard one binary clause and a string of repeated
binary literals. Every second ticket except 11 has to begin with the
same prescribed suffix. The resulting guarded clauses have width 3. -/
namespace BarrierRoundTrip.Plain.Control
open Complexity Complexity.SAT
open Stars (W edge live vertex stem)
open scoped Classical
noncomputable section

def pin (i : ℕ) (b : Bool) : Clause := [⟨b,i⟩,⟨b,i⟩]
def pins (i : ℕ) : W → CNF
  | [] => [pin i true]
  | b::s => pin i b :: pins (i+1) s
def source (s : W) : CNF := [Lit.negVar 0,Lit.negVar 1] :: pins 2 s
def formula (s : W) := Static.formula (source s) 2
def board (s : W) := Static.pack (source s) 2

theorem binary (s : W) (c : Clause) (m : c ∈ source s) : c.length=2 := by
  have fact (i : ℕ) (h : c ∈ pins i s) : c.length=2 := by
    clear m
    induction s generalizing i with
    | nil => rw [pins,List.mem_singleton] at h;subst c;rfl
    | cons b s ih =>
      rw [pins,List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact ih _ h
  rcases List.mem_cons.mp m with rfl | h
  · rfl
  · exact fact _ h

theorem guarded (s : W) : (Pinned.gated (source s)).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with m|m
  · simp only [Pinned.units,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> rfl
  · rcases List.mem_append.mp m with old|last
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp old
      simp [Pinned.translate,Clause.mapVar,binary s d hd]
    · rw [List.mem_singleton.mp last];rfl

theorem no_aux (s : W) : Pinned.exact3 (source s)=Pinned.gated (source s) := by
  have eq (φ : CNF) (h : φ.Is3CNF) (j : ℕ) : (CNF.to3Aux j φ).1=φ := by
    induction φ generalizing j with
    | nil => rfl
    | cons c cs ih =>
      have tail : CNF.Is3CNF cs := fun d hd => h d (List.mem_cons_of_mem _ hd)
      have len := h c List.mem_cons_self
      have single : c.to3CNF j = [c] := by
        rcases c with _|⟨a,_|⟨b,_|⟨u,_|⟨v,w⟩⟩⟩⟩ <;>
          simp only [List.length_cons,List.length_nil] at len <;> first | omega | rw [Clause.to3CNF]
      rw [CNF.to3Aux]
      simp only [single,ih tail,List.cons_append,List.nil_append]
  exact eq _ (guarded s) _

theorem fit (s : W) : s.length+4 ≤ (source s).encode.length := by
  have le (i : ℕ) : s.length+2 ≤ (pins i s).encode.length := by
    induction s generalizing i with
    | nil => simp [pins,CNF.encode_cons]
    | cons b s ih =>
      have := ih (i+1)
      rw [pins,CNF.encode_cons]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have := le 2
  rw [source,CNF.encode_cons]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem room (s : W) : 10+(s++[true]).length ≤ (formula s).encode.length+1 := by
  have cap := Static.counter_room (source s)
  have enough := fit s
  rw [Pinned.counter] at cap
  rw [formula,Static.formula_length,no_aux]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem linked (s : W) : Shores.linked (board s) := by
  have size : 2 ≤ (source s).encode.length := by have := fit s;omega
  have even : 2%2=0 := by decide
  intro a v
  have len := (Stars.fixed_length (source s) 2 a).mp v
  have all := Cut.read_cut _ _ size even a len SecondExchange.odd_k15 SecondExchange.odd_k15
  unfold board
  rw [Static.base_pack]
  exact ⟨(Static.valid_iff _ _ size even a).mpr len,
    ((Static.full _ _ size even).1 a len).2.2.1,Cut.address _ _ size a len,all.2.2.2.2.2.1⟩

private theorem pin_eval (w : W) (i : ℕ) (b : Bool) :
    Clause.evalTotal (Assignment.get w) (pin i b)=true ↔ b=((w.drop i)[0]?).getD false := by
  simp only [pin,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,Assignment.get,
    List.getElem?_drop,Nat.add_zero]
  cases w[i]?.getD false <;> cases b <;> decide

theorem required (i : ℕ) (s w : W) :
    CNF.evalTotal (Assignment.get w) (pins i s) = true ↔ s++[true] <+: w.drop i := by
  induction s generalizing i with
  | nil =>
    change (Clause.evalTotal (Assignment.get w) (pin i true) && true)=true ↔ _
    rw [Bool.and_true,pin_eval]
    cases w.drop i <;> simp [List.cons_prefix_cons]
  | cons b s ih =>
    change (Clause.evalTotal (Assignment.get w) (pin i b) &&
      CNF.evalTotal (Assignment.get w) (pins (i+1) s))=true ↔ _
    rw [Bool.and_eq_true,pin_eval,ih,← List.drop_drop]
    cases w.drop i <;> simp [List.cons_prefix_cons]

private theorem rest (w : W) : Pinned.rest (Assignment.get w) = Assignment.get (w.drop 8) := by
  funext i
  simp [Pinned.rest,Assignment.get,Nat.add_comm]

private theorem head (c d : Bool) (t : W) :
    Clause.evalTotal (Assignment.get (c::d::t)) [Lit.negVar 0,Lit.negVar 1]=true ↔
    [c,d]≠[true,true] := by
  cases c <;> cases d <;> simp [Clause.evalTotal,Lit.evalTotal,Lit.negVar,Assignment.get]

theorem evaluate (s : W) (c d : Bool) (t : W) :
    CNF.eval (stem [c,d] ++ t) (formula s) = true ↔
      [c,d]≠[true,true] ∧ s++[true] <+: t := by
  rw [← CNF.evalTotal_get_internal,formula,Static.eval,no_aux,Pinned.semantics,rest]
  change (true=true ∧ true=true ∧ false=false ∧ (false=true ∨
    (Clause.evalTotal (Assignment.get (c::d::t)) [Lit.negVar 0,Lit.negVar 1] &&
      CNF.evalTotal (Assignment.get (c::d::t)) (pins 2 s))=true)) ↔ _
  rw [Bool.and_eq_true,head,required]
  simp

theorem actual (s : W) (c d : Bool) (ne : [c,d] ≠ [true,true]) :
    edge (board s) [c,d] (stem [c,d] ++ (s++[true])) := by
  refine ⟨(Stars.fixed_length _ _ _).mpr rfl,?_,List.prefix_append _ _⟩
  rw [board,Static.pack,pairFst_pair]
  refine ⟨⟨formula s,rfl,?_,(evaluate s c d _).mpr ⟨ne,List.prefix_rfl⟩⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (Static.three _ _)⟩
  rw [List.length_append]
  exact room s

theorem forced_suffix (s : W) {c d : Bool} {w : W} (h : edge (board s) [c,d] w) :
    [c,d]≠[true,true] ∧ stem [c,d] ++ (s++[true]) <+: w := by
  obtain ⟨_,⟨⟨φ,code,_,good⟩,_⟩,t,rfl⟩ := h
  rw [board,Static.pack,pairFst_pair] at code
  have eq : formula s=φ := CNF.encode_injective code
  subst φ
  obtain ⟨ne,q⟩ := (evaluate _ _ _ _).mp good
  obtain ⟨a,e⟩ := q
  exact ⟨ne,a,by rw [List.append_assoc,e]⟩

theorem unique (s a : W) : spare (board s) a ↔ a=[true,true] := by
  rw [spare_iff (linked s)]
  constructor
  · rintro ⟨v,no⟩
    have e := (Stars.fixed_length _ _ _).mp v
    rcases a with _|⟨c,_|⟨d,_|⟨t,w⟩⟩⟩
    · simp at e
    · simp at e
    · exact Classical.byContradiction fun ne => no ⟨_,actual s c d ne⟩
    · simp at e
  · rintro rfl
    exact ⟨(Stars.fixed_length _ _ _).mpr rfl,fun ⟨w,h⟩ => (forced_suffix s h).1 rfl⟩

end
end BarrierRoundTrip.Plain.Control
#print axioms BarrierRoundTrip.Plain.Control.linked
#print axioms BarrierRoundTrip.Plain.Control.actual
#print axioms BarrierRoundTrip.Plain.Control.forced_suffix
#print axioms BarrierRoundTrip.Plain.Control.unique
