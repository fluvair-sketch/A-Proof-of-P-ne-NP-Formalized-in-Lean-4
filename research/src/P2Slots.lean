import P2Price

/-! Transport to the project's actual positive compiler. Both ways
of wiring the hidden tag use the SAME printed board, and all retained
slots are ordinary witness extensions on that board. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Stars (W live)
open Thread (Built best ports allowed)
open Plain (price sound)
open Register (Gate)
open Finset
open scoped Classical
noncomputable section
variable {x y a h w : W} {D : Gate}

def slots (D : Gate) (x y : W) (mode side : Bool) :=
  (Positive.slots x y mode side).filter fun t => selected D x t.1

theorem tag_record (c : Positive.compiled x y) (D : Gate) (a : W) (s t : Bool) :
    (a,t)∈slots D x y true s ↔ track D x a s t := by
  simp only [slots,Positive.slots,mem_filter,mem_product,mem_univ,and_true]
  constructor
  · rintro ⟨⟨p,hit⟩,choose⟩
    obtain ⟨w,q,v⟩ := (Positive.all_paths c p true s t).mpr hit
    exact ⟨w,⟨choose,q⟩,(Positive.complete_list q s t).mpr v⟩
  rintro ⟨w,⟨choose,q⟩,v⟩
  have atPort := allowed.mpr choose.2.1
  exact ⟨⟨atPort,Positive.real_labels c q s t v⟩,choose⟩

theorem ordinary (c : Positive.compiled x y) (D : Gate) (mode s : Bool)
    (ok : (mode && s)=false) :
    slots D x y mode s=(firstSet D x) ×ˢ (univ : Finset Bool) := by
  rw [slots,Positive.duplicate c mode s ok]
  ext ⟨a,t⟩
  simp only [mem_filter,Positive.supported,mem_product,mem_univ,and_true,first_mem]
  refine and_iff_right_of_imp fun p => ⟨allowed.mpr p.2.1,?_⟩
  exact ⟨a,p.2.1,p.2,le_rfl⟩

theorem lose_one (c : Positive.compiled x y) {z : W} (b : Built x z)
    (s : sound x z (D x)) (m : best x h) :
    slots D x y true false=insert (h,true) (slots D x y true true) ∧
    (h,true)∉slots D x y true true ∧ (h,false)∈slots D x y true true := by
  have t := (obligatory b s).mpr m
  obtain ⟨e,n,p⟩ := Positive.unmatched c m
  have ok := (yes01 _ _ _).mp t.1
  refine ⟨?_,fun f => n (mem_filter.mp f).1,mem_filter.mpr ⟨p,ok⟩⟩
  rw [slots,e,filter_insert,ite_eq_left (show selected D x (h,true).1 from ok)];rfl

theorem totals (c : Positive.compiled x y) {z : W} (b : Built x z)
    (s : sound x z (D x)) :
    let C := price x z (norm D x)
    (slots D x y true false).card=C+1 ∧ (slots D x y true true).card=C ∧
    (∀ t, (slots D x y false t).card=C+1) ∧
    count D x false=(slots D x y true false).card ∧
    count D x true=(slots D x y true true).card := by
  have u (i j : Bool) (e : (i && j)=false) :
      (slots D x y i j).card=(firstSet D x).card*2 := by
    rw [ordinary c D i j e,card_product,card_univ,Fintype.card_bool]
  obtain ⟨h,m,_⟩ := Thread.max_unique x
  obtain ⟨e,n,_⟩ := lose_one c b s m
  have first := u true false rfl
  have l := original b s
  have old := amounts b s
  have one : (slots D x y true false).card=(slots D x y true true).card+1 := by
    rw [e,card_insert_of_notMem n]
  dsimp only
  refine ⟨by omega,by omega,fun t => by rw [u false t rfl];omega,by omega,by omega⟩

theorem same_outside (c : Positive.compiled x y) (D : Gate) (i j : Bool) :
    ((ports x).filter fun a => ∃ t, (a,t)∈slots D x y i j)=firstSet D x := by
  ext a
  rw [mem_filter,first_mem]
  constructor
  · rintro ⟨_,t,v⟩;exact (mem_filter.mp v).2
  intro m
  have p := allowed.mpr m.2.1
  obtain ⟨t,ok⟩ := (Positive.both_sides c p i j).mpr (show Positive.yes x a from
    ⟨a,m.2.1,m.2,le_rfl⟩)
  exact ⟨p,t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p,mem_univ _⟩,ok⟩,m⟩⟩

end
end KnotRoundTrip.Next.Reverse
