import Backward
import Mathlib.Order.Interval.Finset.Nat

/-! A finite backward region in the original bit-string query space.
The time is not wrapped on a valid transition. Writable coordinates
can wrap at the field boundary, so both ends of their range are kept. -/
namespace CoastlineQ.Own.Cone
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast
open Native (Bits Meta Addr Ink Writable NativeFits query addressAtMost moveIndex extendAddr)
open Quant
open scoped Classical
noncomputable section

def base (j : ℕ) := 3*j+3
def near (w B d y : ℕ) := y<2^w ∧ (y≤B+d ∨ 2^w≤y+d)

theorem near_mono {w B d e y : ℕ} (h : near w B d y) (le : d≤e) : near w B e y := by
  unfold near at *
  omega

theorem rewind {w B d y : ℕ} (s : Dir3) (old : y<2^w)
    (h : near w B d (Stop.clip w (moveIndex y s))) : near w B (d+1) y := by
  refine ⟨old,?_⟩
  by_cases fits : moveIndex y s<2^w
  · rw [Stop.clip,Nat.fromBits_toBits fits] at h
    unfold near at h
    cases s <;> simp only [moveIndex] at * <;> omega
  right
  cases s <;> simp only [moveIndex] at fits <;> omega

variable {j : ℕ} (A : TM j) (x : Qualified A) (τ H : ℕ)

def region (k : ℕ) (z : Bits) : Prop :=
  k≤H ∧ ∃ (t : ℕ) (m : Meta (packet A x).D.toTM.Q) (a : Addr) (v : Ink),
    z=query (packet A x).D (packet A x).w t m a v ∧
    NativeFits (packet A x).w t m a ∧ t+(H-k)=τ ∧ m.inputHead=Park.origin A ∧
    near (packet A x).w (base j) (H-k) m.workHead ∧
    near (packet A x).w (base j) (H-k) m.outHead ∧
    ∀ i, near (packet A x).w (base j) (H-k) (Own.index (a i))

private theorem finitePool (R : ℕ → Bits → Prop) (w : ℕ)
    (fit : ∀ k z, R k z → z.length=w) :
    ∃ P : Finset Bits, ∀ z, z∈P ↔ ∃ k, R k z := by
  refine ⟨(Native.words w).filter (fun z => ∃ k, R k z),?_⟩
  intro z
  rw [Finset.mem_filter,Native.words_iff]
  exact ⟨And.right,fun ⟨k,h⟩ => ⟨fit k z h,k,h⟩⟩

private theorem bounded : ∀ k z, region A x τ H k z → z.length=Native.width (packet A x).w := by
  rintro k z ⟨_,t,m,a,v,rfl,_⟩
  exact Native.fixed (raw:=(packet A x).D) (w:=(packet A x).w) (t:=t) m a v

/-- The exact union of the layers, specified extensionally. -/
def pool : Finset Bits :=
  Classical.choose (finitePool _ _ (bounded A x τ H))

theorem root (ready : Time.ready j A≤length A x) (time : τ<(packet A x).d) :
    region A x τ H H (Time.word A (length A x) τ) := by
  have fit := Time.fits A x ready τ time
  refine ⟨le_rfl,τ,Park.header A,high (verdictAddr j),ink,rfl,fit,by omega,rfl,
    ⟨fit.2.2.1,.inl ?_⟩,⟨fit.2.2.2.1,.inl ?_⟩,?_⟩
  · change 3*j+2 ≤ 3*j+3+(H-H)
    omega
  · change 1 ≤ 3*j+3+(H-H)
    omega
  intro i
  have q := fit.2.2.2.2 i
  have pos := Nat.two_pow_pos (packet A x).w
  fin_cases i
  · change 3*j+2+1 ≤ 2^(packet A x).w-1 at q
    change near (packet A x).w (3*j+3) (H-H) (3*j+2+1)
    unfold near
    omega
  · change 3*j+2 ≤ 2^(packet A x).w-1 at q
    change near (packet A x).w (3*j+3) (H-H) (3*j+2)
    unfold near
    omega

theorem mem_pool {z : Bits} : z∈pool A x τ H ↔ ∃ k, region A x τ H k z :=
  Classical.choose_spec (finitePool _ _ (bounded A x τ H)) z

theorem subset (k : ℕ) (z : Bits) (h : region A x τ H k z) : z∈pool A x τ H := by
  rw [mem_pool]
  exact ⟨k,h⟩

theorem fields_iff {z : Bits} : z∈pool A x τ H ↔
    ∃ (t : ℕ) (m : Meta (packet A x).D.toTM.Q) (a : Addr) (v : Ink),
      z=query (packet A x).D (packet A x).w t m a v ∧
      NativeFits (packet A x).w t m a ∧ τ-H≤t ∧ t≤τ ∧ m.inputHead=Park.origin A ∧
      near (packet A x).w (base j) (τ-t) m.workHead ∧
      near (packet A x).w (base j) (τ-t) m.outHead ∧
      ∀ i, near (packet A x).w (base j) (τ-t) (Own.index (a i)) := by
  rw [mem_pool]
  constructor
  · rintro ⟨k,le,t,m,a,v,e,fit,time,origin,u,w,bound⟩
    refine ⟨t,m,a,v,e,fit,by omega,by omega,origin,?_⟩
    rw [show τ-t=H-k by omega]
    exact ⟨u,w,bound⟩
  · rintro ⟨t,m,a,v,e,fit,lo,hi,origin,u,w,bound⟩
    refine ⟨H-(τ-t),by omega,t,m,a,v,e,fit,by omega,origin,?_⟩
    rw [show H-(H-(τ-t))=τ-t by omega]
    exact ⟨u,w,bound⟩

theorem fields {z : Bits} (h : z∈pool A x τ H) :
    ∃ (t : ℕ) (m : Meta (packet A x).D.toTM.Q) (a : Addr) (v : Ink),
      z=query (packet A x).D (packet A x).w t m a v ∧
      NativeFits (packet A x).w t m a ∧ τ-H≤t ∧ t≤τ ∧ m.inputHead=Park.origin A ∧
      near (packet A x).w (base j) H m.workHead ∧
      near (packet A x).w (base j) H m.outHead ∧
      ∀ i, near (packet A x).w (base j) H (Own.index (a i)) := by
  rw [mem_pool] at h
  obtain ⟨k,le,t,m,a,v,e,fit,time,origin,u,w,bound⟩ := h
  have l := Nat.sub_le H k
  exact ⟨t,m,a,v,e,fit,by omega,by omega,origin,near_mono u l,near_mono w l,
    fun i => near_mono (bound i) l⟩

def pinned (C : RawCircuit) : Prop :=
  ∀ t m a v, NativeFits (packet A x).w t m a →
    inv (packet A x) C t m a v=true → m.inputHead=Park.origin A

theorem follows (C : RawCircuit) (fixed : pinned A x C) :
    Backward.follows (packet A x) (Backward.allowed C) (region A x τ H) := by
  intro k r t m a v _ dec active prev next f _
  let P := packet A x
  obtain ⟨le,u,q,b,l,eq,fit,timing,_,work,out,loc⟩ := next
  obtain ⟨old,heads⟩ := Early.oldFits (P:=P) dec
  rw [Backward.encoded] at prev
  have input := fixed t m _ _ heads (NativeJoin.heads_available prev)
  have cap : P.d < 2^P.w := by
    obtain ⟨B,_,room⟩ := (Own.legal A x).2.space
    exact (Nat.le_add_left _ _).trans_lt room
  have time : t+1<2^P.w := lt_of_le_of_lt active.1 cap
  have small (n : ℕ) : Stop.clip P.w n < 2^P.w := by
    rw [Stop.clip,Nat.fromBits_toBits_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have good : NativeFits P.w (t+1) (Stop.project P.w (Staged.after P m v)) a :=
    ⟨time,small _,small _,small _,old.2.2.2.2⟩
  have same := Stop.sameQuery P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)
  rw [show Stop.clip P.w (t+1)=t+1 from Nat.fromBits_toBits time] at same
  have identity := Native.injective (raw:=P.D) (Own.legal A x).1.fit good fit (same.trans eq)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := identity
  let move := P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead)
    (fun _ => v (.inr false)) (v (.inr true))
  have prevWork : near P.w (base j) (H-k) m.workHead := by
    rw [show H-k=H-(k+1)+1 by omega]
    exact rewind (move.2.2.2.2.1 0) old.2.2.1 work
  have prevOut : near P.w (base j) (H-k) m.outHead := by
    rw [show H-k=H-(k+1)+1 by omega]
    exact rewind move.2.2.2.2.2 old.2.2.2.1 out
  have bound (i : Fin 2 ⊕ Bool) : near P.w (base j) (H-k) (Own.index (extendAddr m a i)) := by
    cases i with
    | inl i => exact near_mono (loc i) (by omega)
    | inr s => cases s;exact prevWork;exact prevOut
  refine ⟨by omega,t,m,fun i => extendAddr m a (f i),fun i => v (f i),rfl,
    ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,?_⟩,by omega,input,prevWork,prevOut,fun i => bound _⟩
  intro i
  have n := Nat.le_sub_one_of_lt (bound (f i)).1
  change addressAtMost (2^P.w-1) (extendAddr m a (f i))
  cases e : extendAddr m a (f i) <;> rw [e] at n <;> exact n

private def numbers (w B H : ℕ) : Finset ℕ :=
  Finset.range (B+H+1) ∪ Finset.Ico (2^w-H) (2^w)

private theorem member {w B H i : ℕ} (h : near w B H i) : i∈numbers w B H := by
  rw [numbers,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
  unfold near at h
  omega

private theorem number_cost (w B H : ℕ) :
    (numbers w B H).card ≤ (B+2)*(H+1) := by
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_range,Nat.card_Ico]
  have h : 2^w-(2^w-H)≤H := by omega
  nlinarith

private def ports (s : Finset ℕ) :=
  s.image Writable.work ∪ s.image Writable.out

private theorem port {s : Finset ℕ} {a : Writable} (h : Own.index a∈s) : a ∈ ports s := by
  cases a with
  | work i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  | out i => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private theorem port_cost (s : Finset ℕ) : (ports s).card ≤ 2*s.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private abbrev Entry (Q : Type) := ℕ × Q × ℕ × ℕ × Writable × Writable × Ink

private def entries (P : Packet) (B τ H : ℕ) : Finset (Entry P.D.toTM.Q) :=
  let y := numbers P.w B H
  Finset.Icc (τ-H) τ ×ˢ Finset.univ ×ˢ y ×ˢ y ×ˢ ports y ×ˢ ports y ×ˢ Finset.univ

private def build (P : Packet) (origin : ℕ) : Entry P.D.toTM.Q → Bits
  | (t,q,i,o,x,y,v) => query P.D P.w t ⟨q,origin,i,o⟩ (Tickets.two x y) v

private theorem contained : pool A x τ H ⊆
    (entries (packet A x) (base j) τ H).image (build (packet A x) (Park.origin A)) := by
  intro z h
  obtain ⟨t,m,a,v,rfl,_,lo,hi,origin,u,o,s⟩ := fields A x τ H (z:=z) h
  rw [Finset.mem_image]
  refine ⟨(t,m.state,m.workHead,m.outHead,a 0,a 1,v),?_,?_⟩
  · simp only [entries,Finset.mem_product,Finset.mem_Icc]
    exact ⟨⟨lo,hi⟩,Finset.mem_univ _,member u,member o,port (member (s 0)),port (member (s 1)),
      Finset.mem_univ _⟩
  have pair : Tickets.two (a 0) (a 1)=a := by funext i;fin_cases i <;> rfl
  rw [build,pair,←origin]

def factor := 64*Fintype.card (machine A).toTM.Q*(base j+2)^4

theorem price : (pool A x τ H).card ≤ factor A*(H+1)^5 := by
  let P := packet A x
  let y := numbers P.w (base j) H
  let n := (base j+2)*(H+1)
  have days : (Finset.Icc (τ-H) τ).card≤H+1 := by rw [Nat.card_Icc];omega
  have small : y.card≤n := number_cost _ _ _
  have addr : (ports y).card ≤ 2*n := (port_cost _).trans (Nat.mul_le_mul_left _ small)
  have letters : (Finset.univ : Finset Ink).card=16 := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,show Fintype.card Γ=4 by decide]
    decide
  apply (Finset.card_le_card (contained A x τ H)).trans
  apply Finset.card_image_le.trans
  simp only [entries,Finset.card_product]
  apply (Nat.mul_le_mul days (Nat.mul_le_mul (le_refl _)
    (Nat.mul_le_mul small (Nat.mul_le_mul small (Nat.mul_le_mul addr
      (Nat.mul_le_mul addr letters.le)))))).trans
  rw [Finset.card_univ]
  change (H+1)*(Fintype.card (machine A).toTM.Q*(n*(n*(2*n*(2*n*16))))) ≤ _
  unfold n factor
  exact le_of_eq (by ring)

theorem count : ∃ K, ∀ x τ H, (pool A x τ H).card ≤ K*(H+1)^5 :=
  ⟨factor A,price A⟩

end
end CoastlineQ.Own.Cone
#print axioms CoastlineQ.Own.Cone.root
#print axioms CoastlineQ.Own.Cone.subset
#print axioms CoastlineQ.Own.Cone.fields_iff
#print axioms CoastlineQ.Own.Cone.fields
#print axioms CoastlineQ.Own.Cone.follows
#print axioms CoastlineQ.Own.Cone.count
