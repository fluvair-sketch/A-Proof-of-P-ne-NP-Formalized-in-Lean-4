import P2Packet

/-! Count addresses with at least one tagged record, not the number
of different witnesses. The direct section on the forward leg is
surjective. The exceptional tag is absent on the return leg. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip Finset
open Thread (Built Public candidate best ports allowed marks)
open Stars (W live)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open scoped Classical
noncomputable section
variable {x y a h : W} {D : Gate}

def firstSet (D : Gate) (x : W) := (ports x).filter (selected D x)
def lastSet (D : Gate) (x : W) := (ports x).filter (returned D x)
def tags (D : Gate) (x : W) (s t : Bool) := (ports x).filter fun a => track D x a s t
def count (D : Gate) (x : W) (s : Bool) := (tags D x s false).card+(tags D x s true).card

theorem first_mem : a∈firstSet D x ↔ selected D x a :=
  mem_filter.trans (and_iff_right_of_imp fun m => allowed.mpr m.2.1)
theorem last_mem : a∈lastSet D x ↔ returned D x a :=
  mem_filter.trans (and_iff_right_of_imp fun m => allowed.mpr ((active _ _ _).mp m).1.2.1)

theorem preserves (b : Built x y) (s : sound x y (D x)) : sound x y (norm D x) := by
  intro a m e
  apply (b.2.2 a ((b.2.1 _).mpr (allowed.mp m))).mpr
  intro top
  have hit := (obligatory b s).mpr top
  exact Bool.false_ne_true (e.symm.trans
    ((normalized D _ _).mpr ((yes01 _ _ _).mp hit.1)))

theorem agreement (b : Built x y) :
    lastSet D x=discarded x y (norm D x) := by
  ext a
  rw [lastSet,discarded,mem_filter,mem_filter]
  apply and_congr_right
  intro m
  rw [active,normalized,b.2.2 _ ((b.2.1 _).mpr (allowed.mp m))]

theorem no_more (b : Built x y) (D : Gate) :
    price x y (norm D x)≤price x y (D x) := by
  have sub : discarded x y (norm D x) ⊆ discarded x y (D x) := by
    intro a m
    obtain ⟨p,r,h⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,((normalized D _ _).mp r).1,h⟩
  rw [Plain.amount b,Plain.amount b]
  have z := card_le_card sub;omega

theorem split (b : Built x y) (s : sound x y (D x)) (m : best x h) :
    firstSet D x=insert h (lastSet D x) ∧ h∉lastSet D x := by
  have ht := (obligatory b s).mpr m
  refine ⟨?_,fun z => ht.2 (last_mem.mp z)⟩
  ext a
  rw [first_mem,mem_insert,last_mem,active]
  constructor
  · intro u
    by_cases good : best x a
    · exact .inl ((Thread.max_unique x).unique good m)
    exact .inr ⟨u,good⟩
  rintro (rfl|⟨k,_⟩)
  · exact (yes01 _ _ _).mp ht.1
  exact k

theorem original (b : Built x y) (s : sound x y (D x)) :
    (firstSet D x).card=(lastSet D x).card+1 ∧
    price x y (norm D x)=(firstSet D x).card+(lastSet D x).card ∧
    price x y (norm D x)=1+2*(lastSet D x).card ∧
    price x y (norm D x)≤price x y (D x) := by
  obtain ⟨h,m,_⟩ := Thread.max_unique x
  obtain ⟨v,n⟩ := split b s m
  refine ⟨by rw [v,card_insert_of_notMem n],?_,by rw [Plain.amount b,agreement b],no_more b _⟩
  rw [Plain.amount b,←agreement b,v,card_insert_of_notMem n];omega

theorem base_tag (D : Gate) (x : W) (s : Bool) :
    tags D x s false=firstSet D x := by
  ext a
  rw [tags,mem_filter,firstSet,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · exact fun ⟨_,q,_⟩ => q.1
  intro p
  have t := (first D x a).2.1.mp p
  have e := Positive.mandatory t.2
  exact ⟨_,t,by cases s;exact e.1;exact e.2.2.1⟩

theorem left_tag (D : Gate) (x : W) : tags D x false true=firstSet D x := by
  ext a;rw [tags,mem_filter,firstSet,mem_filter,yes01]

theorem amounts (b : Built x y) (s : sound x y (D x)) :
    count D x false=price x y (norm D x)+1 ∧ count D x true=price x y (norm D x) ∧
    (3≤price x y (norm D x) ↔ ∃ a, returned D x a) ∧
    (3≤price x y (norm D x) ↔ 2≤(firstSet D x).card) := by
  obtain ⟨l,p,z,_⟩ := original b s
  have e : 0<(lastSet D x).card ↔ ∃ a, returned D x a :=
    card_pos.trans (exists_congr fun _ => last_mem)
  have t : tags D x true true=lastSet D x := rfl
  rw [count,count,base_tag,base_tag,left_tag,t,←e]
  omega

theorem flat (b : Built x y) (s : sound x y (D x)) :
    exactSecond x y (norm D x) ↔ ∀ a, ¬returned D x a := by
  rw [Register.characterization,←Plain.tight b,and_iff_right (preserves b s)]
  rw [←not_exists,←(amounts b s).2.2.1]
  have e := (original b s).2.2.1
  omega

end
end KnotRoundTrip.Next.Reverse
