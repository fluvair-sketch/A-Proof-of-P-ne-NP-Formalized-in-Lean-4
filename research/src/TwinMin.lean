import TwinPress
import P2Bridge

/-! The forced common cost and the genuine positive charge on the
second arm. All gates here are functions of a middle word and a trial
address. No map takes the old printed board as an extra argument. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Thread (best candidate Public Built ports allowed)
open Stars (W)
open Register (Gate)
open Guard (start)
open scoped Classical
noncomputable section
variable {g : W → W} {m x a h : W} {D : Gate}

theorem common_length (m : W) (i j : Bool) :
    Shores.span (text m i)=Shores.span (text m j) := by
  simp only [Shores.span,length]

theorem roots (l : best (text m false) a) (r : best (text m true) h) (i : Bool) :
    Center.roots paths m (text m i)={a,h} := by
  ext z
  rw [Center.roots,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,y,u,t⟩
    rcases alternatives.mp u with e|e
    · subst y;exact .inl ((Thread.max_unique _).unique t l)
    subst y;exact .inr ((Thread.max_unique _).unique t r)
  rintro (rfl|rfl)
  · exact ⟨allowed.mpr (l.1.1.trans (common_length _ _ _)),_,arm m false,l⟩
  exact ⟨allowed.mpr (r.1.1.trans (common_length _ _ _)),_,arm m true,r⟩

theorem supports (yes : m∈SAT.language)
    (l : best (text m false) a) (r : best (text m true) h) :
    Center.positive paths m (text m false)={a} ∧
    Center.positive paths m (text m true)={a,h} := by
  have hit := order yes l r
  have excluded : ({h}:Finset W).filter (candidate (text m false))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z q
    obtain ⟨u,v⟩ := mem_filter.mp q
    rw [mem_singleton.mp u] at v;exact hit.2.2 v
  constructor
  · rw [Center.positive,roots l r,filter_insert,ite_eq_left l.1,excluded];rfl
  rw [Center.positive,roots l r]
  exact filter_true_of_mem (by
    intro z q
    rcases mem_insert.mp q with e|e
    · exact e.symm ▸ hit.2.1
    exact (mem_singleton.mp e).symm ▸ r.1)

theorem optimal (b : ∀ x, Built x (g x)) (yes : m∈SAT.language) :
    let D := Center.issued paths
    (∀ i, Center.cost g D m (text m i)=3) ∧
    Center.observed g D m (text m false)=1 ∧ Center.observed g D m (text m true)=3 := by
  obtain ⟨a,l,_⟩ := Thread.max_unique (text m false)
  obtain ⟨h,r,_⟩ := Thread.max_unique (text m true)
  have different := (order yes l r).1.ne
  have t := supports yes l r
  have raw (i) := (Center.minimum b (arm m i)).1
  have left := (Center.minimum b (arm m false)).2.1
  have right := (Center.minimum b (arm m true)).2.1
  rw [t.1,card_singleton] at left
  rw [t.2,card_pair different] at right
  refine ⟨fun i => ?_,by omega,by omega⟩
  have v := raw i
  rw [roots l r,card_pair different] at v;omega

theorem necessary (b : ∀ x, Built x (g x)) (d : Center.safe g paths D)
    (yes : m∈SAT.language) :
    (∀ i, 3≤Center.cost g D m (text m i)) ∧
    3≤Center.observed g D m (text m true) := by
  obtain ⟨a,_,v⟩ := optimal b yes
  exact ⟨fun i => (a i).symm.le.trans ((Center.minimum b (arm _ _)).2.2 D d).1,
    v.symm.le.trans ((Center.minimum b (arm _ _)).2.2 D d).2⟩

theorem charged (b : ∀ x, Built x (g x)) (d : Center.safe g paths D)
    (yes : m∈SAT.language) (l : best (text m false) a) (r : best (text m true) h) :
    Reverse.Second g (Center.atCenter D m) (text m true) a h := by
  let x := text m true
  let A := Center.atCenter D m
  have safe : Plain.sound x (g x) (A x) := d m x (arm _ _)
  obtain ⟨lt,cp,_⟩ := order yes l r
  have low : Reverse.selected A x a := ⟨(Center.replies b).mp d m a ⟨_,arm _ _,l⟩,cp⟩
  have high : Reverse.selected A x h := ⟨(Center.replies b).mp d m h ⟨_,arm _ _,r⟩,r.1⟩
  have info {z : W} {i : Bool} (t : best (text m i) z) :
      z≠Register.origin x ∧ Sign.normal x z ∧ ThreeSAT.Witness x (Shores.payload z) := by
    have side := (Thread.answer t).1.mpr ((same_answer _ _).mpr yes)
    have a := (Thread.answer t).2.mpr ((same_answer _ _).mpr yes)
    have pos : ThreeSAT.Witness x (Shores.payload z) := by
      cases i
      · exact relax a
      exact a
    have ne : z≠Register.origin x := by
      intro eq
      rw [eq,Register.origin,Shores.repeated_side] at side;contradiction
    exact ⟨ne,⟨⟨t.1.1.trans (common_length _ _ _),.inr ⟨side,pos⟩⟩,
      (Sign.normalized t).2.imp (fun e => False.elim (by rw [e,Register.origin,Shores.repeated_side] at side;contradiction)) id⟩,pos⟩
  have p := (Positive.packed x a h).mpr ⟨cp.1,r.1,lt.le⟩
  have tag := (Positive.mandatory p).2.2.2.mpr
    (show a<pairFst (Positive.pack a h) by rw [(Positive.code _ _).1];exact lt)
  have extra : Reverse.returned A x a := ⟨_,⟨low,p⟩,tag⟩
  have fix := Reverse.exactly (b x) safe r
  have c := necessary b d yes
  exact ⟨r,lt,info l,info r,⟨(Reverse.first _ _ _).2.1.mp low,(Reverse.first _ _ _).2.1.mp high⟩,
    ⟨⟨low,p⟩,tag⟩,(Reverse.obligatory (b x) safe).mpr r,⟨fix.2.1,fix.2.2.1⟩,
    ⟨(Reverse.read_before (b x) safe).mpr extra,(Reverse.read_after _ _ _ _).mpr low⟩,
    c.2,c.1 true,fun j => (Reverse.detect (b x) safe j).1.mpr ⟨_,extra⟩⟩

end
end KnotRoundTrip.Next.Twin
