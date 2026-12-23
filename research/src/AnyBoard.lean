import AnyChoice

/-! An exact 3-CNF with eight independent copies. Three shared selector bits choose the only copy that must satisfy the source. All gates are private to a single clause of a single copy. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Fourth (letter)
variable {p q : Key}
def data (p : Key) (i : ℕ) := cell p i 0
def bit (q : Key) (z : W) (j : ℕ) (i : Fin 3) := (letter z j i).mapVar (data q)
def block (z : W) (q : Key) (j : ℕ) : CNF :=
  [[⟨!q.1,0⟩,⟨!q.2.1,1⟩,.pos (cell q j 1)],
   [.negVar (cell q j 1),⟨!q.2.2,2⟩,.pos (cell q j 2)],
   [.negVar (cell q j 2),bit q z j 0,.pos (cell q j 3)],
   [.negVar (cell q j 3),bit q z j 1,bit q z j 2]]
def branch (z : W) (q : Key) : CNF := (List.range (Tandem.span z)).flatMap (block z q)
def keys : List Key := (List.range 8).map readKey
def included (keep : Key → Prop) (z : W) : CNF := (keys.filter (fun p => decide (keep p))).flatMap (branch z)
def board := included (fun _ => True)
def text (z : W) := (board z).encode
def hit (a : TotalAssignment) (z : W) (q : Key) (j : ℕ) (i : Fin 3) :=
  a (data q (letter z j i).var)=(letter z j i).sign
def valid (a : TotalAssignment) (z : W) (q : Key) (j : ℕ) :=
  gate (key a) q (a (cell q j 1)) (a (cell q j 2)) ∧
  (a (cell q j 2)=true → hit a z q j 0 ∨ a (cell q j 3)=true) ∧
  (a (cell q j 3)=true → hit a z q j 1 ∨ hit a z q j 2)
def ok (z : W) (a : TotalAssignment) := ∀ q, ∀ j<Tandem.span z, valid a z q j
def partialOK (z : W) (p : Key) (a : TotalAssignment) :=
  key a=p ∧ ∀ q, q≠p → ∀ j<Tandem.span z, valid a z q j
theorem all_keys (q : Key) : q∈keys :=
  List.mem_map.mpr ⟨num q,List.mem_range.mpr (canonical q).2,(canonical q).1⟩
theorem typed (z : W) (keep : Key → Prop) : (included keep z).Is3CNF := by
  intro c h
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,e⟩ := List.mem_flatMap.mp v
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl <;> rfl
theorem parse (a : TotalAssignment) (z : W) (q : Key) (j : ℕ) :
    CNF.evalTotal a (block z q j)=true ↔ valid a z q j := by
  simp only [block,CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_eq_true,
    Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,Lit.negVar,Lit.pos,bit,Lit.mapVar,
    Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,and_true,or_false,valid,hit,gate,same2,key]
  have op : ∀ b c : Bool, b=(!c) ↔ b≠c := by decide
  have fl : ∀ b : Bool, b=false ↔ b≠true := by decide
  simp only [op,fl,ne_eq]
  tauto
theorem local_parse (z : W) (keep : Key → Prop) (a : TotalAssignment) :
    CNF.evalTotal a (included keep z)=true ↔ ∀ q, keep q → ∀ j<Tandem.span z, valid a z q j := by
  have e (q : Key) (j : ℕ) :
      (block z q j).all (Clause.evalTotal a)=true ↔ valid a z q j := parse a z q j
  simp only [included,branch,CNF.evalTotal,List.all_flatMap,List.all_eq_true,
    List.mem_filter,all_keys,true_and,decide_eq_true_eq,List.mem_range,e]
theorem check (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (board z)=true ↔ ok z a := by simp [board,local_parse,ok]
theorem forces (p : ok z a) : Tandem.test z := by
  apply (Tandem.exact _).mp
  refine ⟨fun i => a (data (key a) i),fun j l => ?_⟩
  obtain ⟨⟨r,s⟩,v,w⟩ := p (key a) _ l
  rcases v (s (r ⟨rfl,rfl⟩) rfl) with y|y
  · exact ⟨0,y⟩
  rcases w y with t|t
  · exact ⟨1,t⟩
  exact ⟨2,t⟩

end
end KnotRoundTrip.Next.AnyTicket
