import ClipPrice

/-! A literal projection of inputs (wires or constants) preserves
formula size. High address bits will be tested only twice in the
whole formula, rather than once at every time. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

structure Route (w u : ℕ) (f g : X → Bits) : Prop where
  first : ∀ s, (f s).length=w
  last : ∀ s, (g s).length=u
  read : ∀ i<u, (∃ j<w, ∀ s, atBit (g s) i=atBit (f s) j) ∨
    ∃ b, ∀ s, atBit (g s) i=b

variable {f g a b : X → Bits}
theorem concat (h : Route w u f g) (l : Route n k a b) :
    Route (w+n) (u+k) (fun s => f s++a s) (fun s => g s++b s) := by
  refine ⟨fun s => by rw [List.length_append,h.first,l.first],
    fun s => by rw [List.length_append,h.last,l.last],fun i v => ?_⟩
  by_cases t : i<u
  · have e (s) : atBit (g s++b s) i=atBit (g s) i := by
      rw [atBit,List.getElem?_append_left (by rw [h.last];exact t)];rfl
    rcases h.read i t with ⟨j,q,r⟩|⟨c,z⟩
    · refine Or.inl ⟨j,by omega,fun s => ?_⟩
      rw [e,r,atBit,atBit,List.getElem?_append_left (by rw [h.first];exact q)]
    exact Or.inr ⟨c,fun s => (e s).trans (z s)⟩
  have e (s) : atBit (g s++b s) i=atBit (b s) (i-u) := by
    rw [atBit,List.getElem?_append_right (by rw [h.last];omega),h.last];rfl
  rcases l.read (i-u) (by omega) with ⟨j,q,r⟩|⟨c,z⟩
  · refine Or.inl ⟨w+j,by omega,fun s => ?_⟩
    rw [e,r,atBit,atBit,List.getElem?_append_right (by rw [h.first];omega),
      h.first,Nat.add_sub_cancel_left]
  exact Or.inr ⟨c,fun s => (e s).trans (z s)⟩

theorem same (h : ∀ s, (f s).length=w) : Route w w f f :=
  ⟨h,h,fun i v => .inl ⟨i,v,fun _ => rfl⟩⟩
theorem const (z : Bits) (h : ∀ s, (f s).length=w) (p : z.length=u) :
    Route w u f (fun _ => z) := ⟨h,fun _ => p,fun _ _ => .inr ⟨_,fun _ => rfl⟩⟩

theorem drop (s u n : ℕ) : (Nat.toBits (s+u) n).drop s=Nat.toBits u n := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_add,Nat.toBits,List.drop_succ_cons];exact ih
theorem low (v : u≤w) (p : X → ℕ) :
    Route w u (fun s => Nat.toBits w (p s)) (fun s => Nat.toBits u (p s)) := by
  refine ⟨fun _ => Nat.length_toBits _ _,fun _ => Nat.length_toBits _ _,fun i q =>
    .inl ⟨w-u+i,by omega,fun s => ?_⟩⟩
  have t := drop (w-u) u (p s)
  rw [Nat.sub_add_cancel v] at t
  rw [atBit,←t,List.getElem?_drop];rfl

def legal (w : ℕ) (G : BoolFormula) := ∀ i∈G.vars, i<w
theorem replace (h : Route w u f g) (G : BoolFormula) (v : legal u G) :
    ∃ F : BoolFormula, legal w F ∧ F.size=G.size ∧
      ∀ s, F.eval (atBit (f s))=G.eval (atBit (g s)) := by
  induction G with
  | var i =>
    rcases h.read _ (v i (Finset.mem_singleton_self _)) with ⟨j,l,t⟩|⟨c,z⟩
    · exact ⟨var j,by simp [legal,BoolFormula.vars,l],rfl,fun s => (t s).symm⟩
    cases c
    · exact ⟨fls,by simp [legal,BoolFormula.vars],rfl,fun s => (z s).symm⟩
    exact ⟨tru,by simp [legal,BoolFormula.vars],rfl,fun s => (z s).symm⟩
  | fls => exact ⟨fls,by simp [legal,BoolFormula.vars],rfl,fun _ => rfl⟩
  | tru => exact ⟨tru,by simp [legal,BoolFormula.vars],rfl,fun _ => rfl⟩
  | neg G ih =>
    obtain ⟨F,h,c,t⟩ := ih v
    exact ⟨neg F,h,congrArg (·+1) c,fun s => congrArg Bool.not (t s)⟩
  | conj p q i j =>
    simp only [legal,BoolFormula.vars,Finset.mem_union] at v
    obtain ⟨a,b,c,d⟩ := i (fun _ t => v _ (.inl t))
    obtain ⟨e,g,k,l⟩ := j (fun _ t => v _ (.inr t))
    refine ⟨conj a e,?_,by simp [BoolFormula.size,c,k],fun s => by simp [BoolFormula.eval,d,l]⟩
    intro x m
    rw [BoolFormula.vars,Finset.mem_union] at m
    exact m.elim (b _) (g _)
  | disj p q i j =>
    simp only [legal,BoolFormula.vars,Finset.mem_union] at v
    obtain ⟨a,b,c,d⟩ := i (fun _ t => v _ (.inl t))
    obtain ⟨e,g,k,l⟩ := j (fun _ t => v _ (.inr t))
    refine ⟨disj a e,?_,by simp [BoolFormula.size,c,k],fun s => by simp [BoolFormula.eval,d,l]⟩
    intro x m
    rw [BoolFormula.vars,Finset.mem_union] at m
    exact m.elim (b _) (g _)

end
end KnotRoundTrip.Next.Shore.Slim
