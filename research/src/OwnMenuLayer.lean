import OwnMenuFixed
import OwnMenuRow
import OwnLongWalk

/-! Reuse the paid cone with a different center state and the
two mandatory read heads. The old pair has no donor anywhere on
the specified negative run, even at a different time. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (q : (machine A).toTM.Q) (x : Qualified A)
  {τ s B h b k : ℕ}

theorem absent (h : Entry A q x τ s B) (t : ℕ) (a : Addr) (v : Ink) :
    ¬ActualTraceInv (machine A).toTM (packet A x).cfg t (metaAt A q) a v := by
  rintro ⟨z,path,eq,_⟩
  have bad := h.outside t z ((probeExact_iff _ _ _ _).mp path)
  have e : q=z.state := congrArg Meta.state eq
  exact bad (e ▸ h.signed)

theorem fit (wide : Time.ready j A≤length A x) (time : s<(packet A x).d) (dir : Bool) :
    NativeFits (packet A x).w s (metaAt A q) (addr j dir) := by
  have r := Time.fits A x wide s time
  have f : NativeFits (packet A x).w s (metaAt A q) (high (verdictAddr j)) :=
    ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩
  exact Row.fits f dir

theorem center (wide : Time.ready j A≤length A x) (time : s<(packet A x).d) (dir : Bool) (H : ℕ) :
    Cone.region A x s H H (nodeKey A q x s dir) := by
  have f := fit A q x wide time dir
  refine ⟨le_rfl,s,metaAt A q,addr j dir,ink ((family A).packet x) dir,rfl,f,by omega,rfl,
    ⟨f.2.2.1,.inl ?_⟩,⟨f.2.2.2.1,.inl ?_⟩,?_⟩
  · change 3*j+2 ≤ 3*j+3+(H-H)
    omega
  · change 1 ≤ 3*j+3+(H-H)
    omega
  intro i
  have wk : Cone.near (packet A x).w (Cone.base j) (H-H) (verdictAddr j) :=
    ⟨f.2.2.1,.inl (by unfold verdictAddr Cone.base;omega)⟩
  have out : Cone.near (packet A x).w (Cone.base j) (H-H) 1 :=
    ⟨f.2.2.2.1,.inl (by unfold Cone.base;omega)⟩
  cases dir <;> fin_cases i <;> first | exact wk | exact out

def support (s h b : ℕ) := ∀ dir, nodeKey A q x s dir∈layer (packet A x) (AllBack.jointly (packet A x) b) h

open AllBack in
theorem paid {D : RawCircuit}
    (base : candidate (packet A x) D) (pin : Cone.pinned A x D)
    (short : D.length≤k*((packet A x).w+1)) (held : Entry A q x τ s B)
    (wide : Time.ready j A≤length A x)
    (budget : (constant A k*total (length A x) h b)^2≤B) :
    Menu.support A q x s h b := by
  let P := packet A x
  let n := length A x
  let U := Cone.pool A x s h
  obtain ⟨C,valid,t,sub,all⟩ := pool base U b
  have pinned : Cone.pinned A x C := fun i m a v f read =>
    pin i m a v f (sub i m a v read)
  have loc := Cone.follows A x s h C pinned
  obtain ⟨G,g,l,hits⟩ := Box.single A x s h valid pinned
  have pay : Contest.penalty n G.encode.length≤B := by
    have table := crude (Cone.base j) (machine A) P.w h
    have cost := price (b:=b) short (Size.clock A x) (Cone.price A x s h) table
    have size : G.length≤D.length+U.card*b+Box.price A x h :=
      l.trans (Nat.add_le_add_right t _)
    refine (AllBack.charge (Size.clock A x) g.1).trans ((Nat.pow_le_pow_left ?_ 2).trans budget)
    exact le_trans (Nat.mul_le_mul_left 8192 (Nat.add_le_add_right
      (Nat.add_le_add_right size n) 1)) cost
  intro dir
  have got := accepted A q held G g pay dir
  have bound := Menu.fit A q x wide held.time dir
  have y := (hits _ _ _ (ink ((family A).packet x) dir) bound).mp got
  have root := center A q x wide held.time dir h
  apply transfer (S:=allowed C) (R:=Cone.region A x s h) (by rw [encoded];exact valid.2)
      loc _ root (y.2 h le_rfl root)
  intro z m good
  have mem := Cone.subset A x s h 0 z m
  obtain ⟨i,m,a,v,e,_⟩ := Cone.fields A x s h mem
  exact all z mem ⟨i,m,a,v,e⟩ good

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.absent
#print axioms CoastlineQ.Own.Menu.center
#print axioms CoastlineQ.Own.Menu.paid
