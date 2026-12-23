import PanelSemantics

/-! The observed address is a restriction of a single fixed formula. It does not change the formula. The same valuation works at a slot for every sheet that allows it. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

variable {L : Layout n m} {H : Sheet n} {e : Test n} {a : State n m}
variable {s t h x y l : Bool}

def selection (L : Layout n m) (e : Test n) (a : State n m) :=
  (∀ j i, a (row j i)=decide ((L (atLane e j)).1=i)) ∧
  (∀ j i, a (col j i)=decide ((L (atLane e j)).2=i))
def labelled (s t h x y l : Bool) (a : State n m) :=
  a (bit 0)=s ∧ a (bit 1)=t ∧ a (bit 2)=h ∧ a (bit 3)=x ∧ a (bit 4)=y ∧
  a (bit 5)=l ∧ a (bit 6)=false
def sees (L : Layout n m) (H : Sheet n) (e : Test n) (s t h x y l : Bool) :=
  ∃ w : TotalAssignment, CNF.evalTotal w (formula L H)=true ∧
    selection L e (pull w) ∧ labelled s t h x y l (pull (n:=n) (m:=m) w)

theorem carry (p : selection L e a) (v : relay a) (d : target L a)
    (j : Lane) (g : a (feed j)=true) : a (data (atLane e j))=true :=
  d j _ (v _ _ ((p.1 j _).trans (decide_eq_true rfl)) g)
    ((p.2 j _).trans (decide_eq_true rfl))
theorem force (r : fits L H a) (p : selection L e a) (q : labelled s t h x y l a) :
    Apex.face (H e) s t h x y l := by
  obtain ⟨k,_,v,d,u⟩ := r
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := q
  refine ⟨fun f => s3.symm.trans (k.1 (s2.trans f)),fun f =>
    s4.symm.trans (k.2.1 (s2.trans f)),fun gh gl ge gs gt => u e ge ?_⟩
  intro j
  apply carry p v d
  fin_cases j
  · exact s1.trans gt
  · exact s2.trans gh
  · exact k.2.2.1 (s0.trans gs) (s5.trans gl)

def wires (s t h x y l : Bool) (i : Fin 11) : Bool :=
  match i.val with
  | 0 => s
  | 1 => t
  | 2 => h
  | 3 => x
  | 4 => y
  | 5 => l
  | 7 => s && l
  | 8 => true
  | _ => false
def flow (s t h l : Bool) (j : Lane) :=
  if j=0 then t else if j=1 then h else s && l
def lift (L : Layout n m) (e : Test n) (s t h x y l : Bool) : State n m
  | .inl i => decide (∃ j, atLane e j=i ∧ flow s t h l j=true)
  | .inr (.inl i) => wires s t h x y l i
  | .inr (.inr (k,j,i)) =>
    if k=0 then decide ((L (atLane e j)).1=i) else
    if k=1 then decide ((L (atLane e j)).2=i) else
    decide ((L (atLane e j)).1=i) && flow s t h l j

theorem reads (L : Layout n m) (e : Test n) (s t h x y l : Bool) :
    selection L e (lift L e s t h x y l) ∧ labelled s t h x y l (lift L e s t h x y l) :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem fed (j : Lane) :
    lift L e s t h x y l (feed j)=flow s t h l j := by fin_cases j <;> rfl
theorem support {i : Fin n} :
    lift L e s t h x y l (data i)=true ↔
      ∃ j, atLane e j=i ∧ flow s t h l j=true := decide_eq_true_iff
theorem issued {j : Lane} :
    lift L e s t h x y l (data (atLane e j))=true ↔ flow s t h l j=true := by
  simp only [support,(atLane e).injective.eq_iff,exists_eq_left]

theorem admissible (g : Apex.face (H e) s t h x y l) :
    fits L H (lift L e s t h x y l) := by
  refine ⟨⟨g.1,g.2.1,fun a b => Bool.and_eq_true_iff.mpr ⟨a,b⟩,.inl rfl⟩,
    fun _ u => (Bool.false_ne_true u).elim,?_,?_,?_⟩
  · intro j i p q
    exact Bool.and_eq_true_iff.mpr ⟨p,(fed j).symm.trans q⟩
  · intro j i p q
    change (decide ((L (atLane e j)).1=(L i).1) && flow s t h l j)=true at p
    change decide ((L (atLane e j)).2=(L i).2)=true at q
    obtain ⟨u,d⟩ := Bool.and_eq_true_iff.mp p
    exact support.mpr ⟨j,L.injective (Prod.ext (of_decide_eq_true u) (of_decide_eq_true q)),d⟩
  intro f m all
  have eq : f=e := into (fun j => by
    obtain ⟨k,d,_⟩ := support.mp (all j)
    exact ⟨k,d.symm⟩)
  subst f
  have v : (s && l)=true := issued.mp (all 2)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  exact g.2.2 (issued.mp (all 1)) b m a (issued.mp (all 0))
theorem original : sees L H e s t h x y l ↔ Apex.occupied (H e) s t h x y l := by
  rw [Apex.actual]
  constructor
  · rintro ⟨w,p,i,u⟩
    exact force ((actual _ _ _).mp p) i u
  intro g
  have r := reads L e s t h x y l
  exact ⟨_,(material _ _ _).mpr (admissible g),by rw [section_eq]; exact r⟩

end
end KnotRoundTrip.Next.Shore.Panel
