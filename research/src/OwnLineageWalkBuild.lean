import OwnLineageWalkStep

/-! The row and, when needed, the conflicting head are chosen from
the pair before a distinguished position is supplied. Consequently
the two walks are synchronized at every common pair, in particular
through the row at which they first take different mixed premises. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section

structure Pick (P : Packet) where
  row : Row P
  side : Option Bool

structure Sound (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr) (n : Node P)
    (d : Pick P) : Prop where
  keep : Kept P S t h a d.row
  out : d.row.post a=n
  reason : match d.side with
    | none => ¬d.row.pre.real t a
    | some b => ∃ f, Conflict P S t h a d.row f b

variable {P : Packet} {S : Set Bits} {t h : ℕ} {a : Addr} {n : Node P}

def Pick.apply (d : Pick P) (x : Focus P) : Focus P :=
  match d.side with
  | none => x.follow d.row
  | some b => x.replace d.row b

theorem Sound.hop {d : Pick P} {x : Focus P} (ok : Sound P S t h x.a x.n d) :
    Hop P S t h x (d.apply x) d.row := by
  have r := ok.reason
  refine ⟨ok.keep,ok.out,?_⟩
  unfold Pick.apply
  cases e : d.side with
  | none =>
    rw [e] at r
    exact .inl ⟨r,rfl⟩
  | some b =>
    rw [e] at r
    obtain ⟨f,k⟩ := r
    exact .inr ⟨f,b,k,rfl⟩

private def chooseRow (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr) (n : Node P) : Pick P :=
  if z : ∃ d, Sound P S t h a n d then z.choose
  else ⟨⟨[],n.ctrl,fun _ => .blank⟩,none⟩

private theorem choose_ok (width : P.D.w<P.w)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    {x : Focus P} (good : Valid P S (t+1) (h+1) x) :
    Sound P S t h x.a x.n (chooseRow P S t h x.a x.n) := by
  have can : ∃ d, Sound P S t h x.a x.n d := by
    obtain ⟨r,k,post⟩ := peel width good.fit good.support
    by_cases real : r.pre.real t x.a
    · obtain ⟨f,b,c⟩ := conflict space k real (post.symm ▸ good.bad)
      exact ⟨⟨r,some b⟩,k,post,⟨f,c⟩⟩
    exact ⟨⟨r,none⟩,k,post,real⟩
  rw [chooseRow,dite_eq_left can]
  exact can.choose_spec

structure Walk (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr) (n : Node P) where
  node : Fin 2 → ℕ → Focus P
  pick : Fin 2 → ℕ → Pick P
  bound : h≤t
  root : ∀ j, node j 0=⟨n,a,j⟩
  valid : ∀ j i, i≤h → Valid P S (t-i) (h-i) (node j i)
  sound : ∀ j i, i<h → Sound P S (t-(i+1)) (h-(i+1))
    (node j i).a (node j i).n (pick j i)
  next : ∀ j i, i<h → node j (i+1)=(pick j i).apply (node j i)
  common : ∀ j k i, i<h → (node j i).a=(node k i).a →
    (node j i).n=(node k i).n → pick j i=pick k i

private def thread (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr) (n : Node P) (j : Fin 2) :
    ℕ → Focus P
  | 0 => ⟨n,a,j⟩
  | i+1 =>
    let x := thread P S t h a n j i
    (chooseRow P S (t-(i+1)) (h-(i+1)) x.a x.n).apply x

theorem walk (width : P.D.w<P.w)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (base : closed P (view P S)) (bound : h≤t) (time : t≤P.d)
    {m : Meta P.D.toTM.Q} {v : Ink} (fit : NativeFits P.w t m a)
    (support : query P.D P.w t m a v∈layer P S h)
    (bad : ¬ActualTraceInv P.D.toTM P.cfg t m a v) :
    Nonempty (Walk P S t h a ⟨m,v⟩) := by
  let f := thread P S t h a ⟨m,v⟩
  let choose := fun (j : Fin 2) (i : ℕ) =>
    chooseRow P S (t-(i+1)) (h-(i+1)) (f j i).a (f j i).n
  have step (j : Fin 2) (i : ℕ) (l : i<h) (g : Valid P S (t-i) (h-i) (f j i)) :
      Sound P S (t-(i+1)) (h-(i+1)) (f j i).a (f j i).n (choose j i) := by
    apply choose_ok (x:=f j i) width space
    rw [show t-(i+1)+1=t-i by omega,show h-(i+1)+1=h-i by omega]
    exact g
  have valid (j : Fin 2) (i : ℕ) (le : i≤h) : Valid P S (t-i) (h-i) (f j i) := by
    induction i with
    | zero => exact ⟨time,fit,support,descend base _ support,bad⟩
    | succ i ih =>
      have ok := step j i le (ih (by omega))
      exact ok.hop.valid base
  refine ⟨f,choose,bound,fun _ => rfl,valid,
    fun j i l => step j i l (valid _ _ l.le),fun _ _ _ => rfl,?_⟩
  intro j k i _ addr eq
  unfold choose
  rw [addr,eq]

namespace Walk
variable (W : Walk P S t h a n)

def log (j : Fin 2) (i : ℕ) := (W.pick j i).row

theorem edge (j : Fin 2) (i : ℕ) (l : i<h) :
    Hop P S (t-(i+1)) (h-(i+1)) (W.node j i) (W.node j (i+1)) (W.log j i) := by
  rw [W.next j i l]
  exact (W.sound j i l).hop

theorem loc (j : Fin 2) (i : ℕ) (l : i≤h) : (W.node j i).location=a j := by
  induction i with
  | zero => rw [W.root];rfl
  | succ i ih => exact (W.edge j i l).old.1.trans (ih (by omega))

theorem update (j : Fin 2) (i : ℕ) (l : i<h) :
    t-(i+1)+1=t-i ∧ h-(i+1)+1=h-i ∧
    (W.node j (i+1)).letter=(W.log j i).old (.inl (W.node j i).slot) ∧
    (W.node j i).letter=((W.log j i).put (a j)).getD (W.node j (i+1)).letter := by
  have b := W.bound
  have e := W.edge j i l
  exact ⟨by omega,by omega,e.old.2,by rw [←W.loc j i l.le];exact e.updated⟩

end Walk
end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.walk
#print axioms CoastlineQ.Own.Lineage.Walk.update
