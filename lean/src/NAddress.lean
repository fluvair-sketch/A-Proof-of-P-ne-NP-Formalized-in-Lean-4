import NFormula
import CCanonical

/-! A lexicographic bound in the original variable-length pairFst
encoding. Even a noncanonical trailing address is covered. The sentinel
will make the premise 'long' true on the positive branch. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n : ℕ}

def dominates (a : Block n) (w : W) :=
  ∀ i : Fin n, (∀ j : Fin n, j < i → Assignment.get w j.val=a j) → Assignment.get w i.val=true → a i=true

theorem inherits {a : Block (n+1)} {c : Bool} {w : W}
    (e : c=a 0) (d : dominates a (c::w)) : dominates (Fin.tail a) w := by
  intro j pre high
  apply d j.succ _ high
  intro i l
  cases i using Fin.cases with
  | zero => exact e
  | succ i => exact pre i (Fin.succ_lt_succ_iff.mp l)

theorem upper_word (s : ℕ) (a : Block n) (u : W)
    (len : u.length=2*n+2*s+2+1)
    (long : n≤(pairFst u).length) (cap : (pairFst u).length≤n+s)
    (hi : dominates a (pairFst u)) :
    u≤SAT.doubleBits (List.ofFn a) ++ Peak.endPart s 1 := by
  induction n generalizing u with
  | zero =>
    simp only [List.ofFn_zero,SAT.doubleBits,List.flatMap_nil,List.nil_append]
    apply Peak.upper s 1 u (by omega)
    rw [Assignment.get,List.getElem?_eq_none (by omega : (pairFst u).length ≤ s)];rfl
  | succ n ih =>
    obtain _|⟨c,_|⟨b,u⟩⟩ := u
    · contradiction
    · simp at len
    have eq : b=c := by
      by_contra ne
      cases c <;> cases b <;> first | contradiction | simp [pairFst] at long
    subst b
    have e : pairFst (c::c::u)=c::pairFst u := by cases c <;> rfl
    rw [e,List.length_cons] at long cap
    rw [e] at hi
    rw [List.ofFn_succ,SAT.doubleBits_cons,List.cons_append,List.cons_append]
    by_cases h : c=a 0
    · have r := ih (Fin.tail a) u (by simp only [List.length_cons] at len;omega)
        (by omega) (by omega) (inherits h hi)
      rw [h]
      exact Shape.prepend_le (Shape.prepend_le r)
    have z : c=true → a 0=true := hi 0 (fun j u => (Nat.not_lt_zero j.val u).elim)
    have f : c=false ∧ a 0=true :=
      (by decide : ∀ c b : Bool, c≠b → (c=true → b=true) → c=false ∧ b=true) _ _ h z
    rw [f.1,f.2]
    exact le_of_lt (List.Lex.rel (by decide))

def fill (a : Block n) (s : ℕ) := List.ofFn a ++ List.replicate s true
def column (a : Block n) (s : ℕ) :=
  Shape.encode (2*(n+s)+4) (fill a s)

theorem len_fill (a : Block n) (s : ℕ) : (fill a s).length=n+s := by simp [fill]
theorem read_fill (a : Block n) (s : ℕ) (j : Fin n) :
    Assignment.get (fill a s) j.val=a j := by
  simp [Assignment.get,fill,List.getElem?_append_left (by simp : j.val < (List.ofFn a).length)]
theorem tail_fill (a : Block n) (s j : ℕ) (lo : n≤j) (hi : j<n+s) :
    Assignment.get (fill a s) j=true := by
  rw [Assignment.get,fill,List.getElem?_append_right (by simp [lo]),List.length_ofFn,
    List.getElem?_replicate,ite_eq_left (by omega)]
  rfl
theorem col_form (a : Block n) (s : ℕ) :
    column a s=true::(SAT.doubleBits (List.ofFn a) ++ Peak.endPart s 1) := by
  have rest : 2*(n+s)+4-(2*(fill a s).length+3)=1 := by rw [len_fill];omega
  rw [column,Shape.encode,rest,fill]
  have app (x y : W) : SAT.doubleBits (x++y)=SAT.doubleBits x++SAT.doubleBits y :=
    List.flatMap_append
  rw [app,SAT.doubleBits_replicate_true,List.append_assoc];rfl

theorem largest {x : W} {a : Block n} {s : ℕ} (sz : x.length+1=n+s)
    (lit : ThreeSAT.Witness x (fill a s))
    (secure : ∀ w, ThreeSAT.Witness x w →
      n≤w.length ∧ dominates a w ∨ (Assignment.get w 0=false ∧
        ∃ v : W, SAT.doubleBits (List.ofFn a) ++ Peak.endPart s 1=true::true::v))
    : Thread.best x (column a s) := by
  have dim : Shores.span x=2*(n+s)+4 := by unfold Shores.span;omega
  have possible := Shape.accepted lit
  rw [dim] at possible
  refine ⟨possible,?_⟩
  rintro c ⟨l,t|⟨on',ok⟩⟩
  · rw [t]
    exact (Thread.preferred (Shores.repeated_side _ _)
      (show Shores.side (column a s)=true from rfl)
      (by rw [Shores.repeated,List.length_replicate,Shores.span];omega)).le
  cases c with
  | nil => simp [Shores.span] at l
  | cons b u =>
    change b=true at on';subst b
    have h : ThreeSAT.Witness x (pairFst u) := ok
    have top := ThreeSAT.witness_length_le _ _ h
    rw [List.length_cons,dim] at l
    rw [col_form]
    apply Shape.prepend_le
    rcases secure _ h with ⟨m,v⟩|small
    · exact upper_word _ _ _ (by omega) m (by omega) v
    rcases small with ⟨z,v,h'⟩
    have y : u≤Peak.endPart 0 (u.length-2) :=
      Peak.upper _ _ _ (by omega) z
    apply y.trans
    rw [Peak.endPart,List.replicate_zero,List.nil_append,h']
    exact Shape.prepend_le (le_of_lt (List.Lex.rel (by decide)))

end
end KnotRoundTrip.Next.Fan
