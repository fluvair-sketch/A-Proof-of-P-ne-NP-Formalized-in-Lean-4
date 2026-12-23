import HLoop
import IContrast

/-! Feed the original two lists of charged positions to the ladder.
No prescribed order, aligned signs, or canonical choice of lane is
needed. Equal local flux for the two copies of an address is the
precise hypothesis used in cancellation. -/
namespace KnotRoundTrip.Next.Switch.Return
open TwistSeal BarrierRoundTrip Finset
open Thread (ports marks Built)
open Plain (discarded price sound)
open Stars (W live)
open scoped Classical
noncomputable section
variable {x y h : W} {d : W → Bool} {f r : W → Rail}

theorem partition (b : Built x y) (s : sound x y d) (u : Shores.hole y h) :
    marks x d=insert h (discarded x y d) ∧ h∉discarded x y d := by
  refine ⟨?_,fun a => u.2 ((mem_filter.mp a).2.2)⟩
  ext a
  constructor
  · intro m
    obtain ⟨p,t⟩ := mem_filter.mp m
    by_cases e : live y a
    · exact mem_insert_of_mem (mem_filter.mpr ⟨p,t,e⟩)
    have atH := (Thread.singleton b u a).mp ⟨(b.2.1 _).mpr (Thread.allowed.mp p),e⟩
    exact mem_insert.mpr (.inl atH)
  intro m
  rcases mem_insert.mp m with e|v
  · subst a
    exact mem_filter.mpr ⟨Thread.allowed.mpr ((b.2.1 _).mp u.1),Plain.says_no b u _ s⟩
  obtain ⟨p,t,_⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨p,t⟩

def ledger (x y : W) (d : W → Bool) (f r : W → Rail) :=
  (marks x d).toList.map f ++ ((discarded x y d).toList.map r).reverse

theorem length (b : Built x y) (s : sound x y d) :
    (ledger x y d f r).length=price x y d := by
  obtain ⟨_,u,_⟩ := Thread.unique b
  obtain ⟨e,n⟩ := partition b s u
  rw [ledger,List.length_append,List.length_reverse,List.length_map,List.length_map,
    length_toList,length_toList,e,card_insert_of_notMem n,Plain.amount b]
  omega

theorem mapped {l : List W} (agree : ∀ a∈l,flux (f a)=flux (r a)) :
    weight (l.map f)=weight (l.map r) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,step,step,agree x List.mem_cons_self,
      ih (fun a m => agree a (List.mem_cons_of_mem _ m))]

theorem measured (b : Built x y) (s : sound x y d) (u : Shores.hole y h)
    (align : ∀ a∈discarded x y d,flux (f a)=flux (r a)) :
    weight (ledger x y d f r)=flux (f h) := by
  obtain ⟨e,n⟩ := partition b s u
  have v := (Finset.toList_insert n).map f
  have eq : weight ((discarded x y d).toList.map f) =
      weight ((discarded x y d).toList.map r) :=
    mapped fun a m => align a (mem_toList.mp m)
  rw [ledger,e,append,same v,List.map_cons,step,eq,same (List.reverse_perm _),
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem transport_cost (b : Built x y) (s : sound x y d) (u : Shores.hole y h)
    (align : ∀ a∈discarded x y d,flux (f a)=flux (r a))
    {l : List Rail} (order : l.Perm (ledger x y d f r)) (p : Equiv.Perm Bool) (t : Rail) :
    l.length=price x y d ∧
    (loop (signed p t) l ↔ flux (f h)=flux t) := by
  have len := order.length_eq.trans (length b s)
  have nz : l≠[] := by
    intro z
    rw [z,List.length_nil,Plain.amount b] at len;omega
  exact ⟨len,by rw [change p t l nz,same order,measured b s u align]⟩

theorem invariant (b : Built x y) (s : sound x y d) (u : Shores.hole y h)
    (odd : flux (f h)=true) (align : ∀ a∈discarded x y d,flux (f a)=flux (r a))
    (p : Equiv.Perm Bool) :
    ¬ loop (fun l a => l (p a)) (ledger x y d f r) := by
  have nz : ledger x y d f r ≠ [] := by
    intro z
    have l := length (f:=f) (r:=r) b s
    rw [z,List.length_nil,Plain.amount b] at l;omega
  rw [criterion _ _ nz (ordinary p),measured b s u align,odd];decide

theorem contrast {g : W → W} (b : ∀ x, Built x (g x)) {k : ℕ} {u v : Inside.Data k}
    (ne : u≠v) (p : Equiv.Perm Bool) :
    let a := Floor.data u v
    let ls := fun D : Register.Gate => ledger a (g a) (D a) (fun _ => hit) (fun _ => hit)
    (ls Floor.rule).length=1 ∧ (ls Floor.extra).length=3 ∧
    ¬loop (fun l i => l (p i)) (ls Floor.rule) ∧
    ¬loop (fun l i => l (p i)) (ls Floor.extra) ∧
    JointLink.linked JointLink.Y a (g a) (Floor.rule a)=0 ∧
    JointLink.linked JointLink.Y a (g a) (Floor.extra a)=16 := by
  let a := Floor.data u v
  obtain ⟨h,t,_⟩ := Thread.unique (b a)
  have l := Floor.loud b ne
  have safe := Floor.safe (b a)
  have extra := Floor.safe_extra (b a)
  refine ⟨(length (b a) safe).trans (Floor.cost_one u v (b a)),
    (length (b a) extra).trans l.1,
    invariant (b a) safe t rfl (fun _ _ => rfl) p,
    invariant (b a) extra t rfl (fun _ _ => rfl) p,(Floor.quiet b u v).2.1 _,l.2.1⟩
end
end KnotRoundTrip.Next.Switch.Return
