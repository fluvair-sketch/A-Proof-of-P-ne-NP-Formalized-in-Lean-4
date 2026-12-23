import UTrace

/-! Conditional reference selection on a single fixed diagram.
Only the first two reference strands are involved in the control twist.
No truth value of the predicate is used when choosing the two inputs. -/
namespace KnotRoundTrip.Next.Universal.Switch
open Frame (Ref joins)
noncomputable section
abbrev Code := Word (Fin 5)
def x : Code := [(0,true)]
def y : Code := [(1,true)]
def z : Code := [(2,true)]
def d := x++y
def byWord (a b : Code) := a++b++opposite a
def rho := byWord (byWord d z) (byWord (opposite d) z)
def phase := rho++x
def flip := phase ++ byWord (d++z) phase
def select (l h : Bool) : Code :=
  (if l then z else rho) ++ (if l=h then [] else flip)
def choice (b : Bool) : Fin 5 := if b then 2 else 0

def turned (r : Ref) (on' : Bool) : Ref := fun i =>
  if on' then
    if i=0 then conj (conj (r 0) (r 1)) (r 0)
    else if i=1 then conj (r 0) (r 1)
    else r i
  else r i

def interpret (r : Ref) (l h : Bool) : S :=
  let t := r 0*r 1
  let a := conj (conj t (r 2)) (conj t⁻¹ (r 2))
  let f := a*r 0
  (if l then r 2 else a)*(if l=h then 1 else f*conj (t*r 2) f)

theorem written (r : Ref) (l h : Bool) : value r (select l h)=interpret r l h := by
  have e (u v : Code) : value r (byWord u v)=conj (value r u) (value r v) := by
    rw [byWord,join,join,reverse,conj]
  have u : value r x=r 0 := by simp [x,value,factor]
  have v : value r y=r 1 := by simp [y,value,factor]
  have f : value r z=r 2 := by simp [z,value,factor]
  have off : value r ([] : Code)=1 := rfl
  cases l <;> cases h <;>
    simp only [select,flip,phase,rho,d,interpret,join,e,reverse,u,v,f,off,
      ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]

theorem length (l h : Bool) : (select l h).length≤53 := by
  cases l <;> cases h <;> decide +kernel

set_option maxRecDepth 16384 in
theorem standard (s l h : Bool) :
    value (turned ref s) (select l h)=ref (choice (if s then h else l)) := by
  have q : ∀ s l h, ∀ j, interpret (turned ref s) l h j=
      ref (choice (if s then h else l)) j := by decide +kernel
  rw [written]
  exact Equiv.ext (q s l h)

variable {I : Type}
theorem rename {f g : I → S} (p : S) (h : ∀ i, f i=conj p (g i)) (u : Word I) :
    value f u=conj p (value g u) := by
  induction u with
  | nil => simp [value,conj]
  | cons t u ih =>
    have a : factor f t=conj p (factor g t) := by
      rcases t with ⟨i,s⟩
      cases s <;> simp [factor,h,conj,mul_assoc]
    change factor f t*value f u=conj p (factor g t*value g u)
    rw [ih,a,Frame.mult]

theorem transfer {r : Ref} (p : S) (h : ∀ i, r i=conj p (ref i)) (s : Bool) :
    ∀ j, turned r s j=conj p (turned ref s j) := by
  intro j
  unfold turned
  cases s
  · exact h _
  by_cases a : j=0
  · simp only [a,ite_true,h]
    rw [sd p,sd p]
  by_cases b : j=1
  · simp only [b,ite_true,h];exact (sd _ _ _).symm
  simp [a,b,h]

theorem intended {r : Ref} (p : S) (eq : ∀ i, r i=conj p (ref i)) (s l h : Bool) :
    value (turned r s) (select l h)=r (choice (if s then h else l)) := by
  rw [rename p (transfer p eq s),standard,← eq]

theorem fixed {g : I → S} {p : S} (h : ∀ i, joins p (g i)) (u : Word I) :
    joins p (value g u) := by
  apply (Frame.fix _ _).mp
  exact (rename (f:=g) (g:=g) p (fun i => ((Frame.fix _ _).mpr (h i)).symm) u).symm

end
end KnotRoundTrip.Next.Universal.Switch
