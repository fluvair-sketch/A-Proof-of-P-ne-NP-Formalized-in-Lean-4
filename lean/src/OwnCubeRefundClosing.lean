import OwnCubeRefundAllRounds

/-! One actual representative table starts the positive cycle.
Input prices include that one height-zero bill. The same source
also supports all later precisions. Prefix and group choices are
spelled out so that neither an input-factor discount nor a rate
change can be mistaken for strict_joint_replay. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

open PNP.Replay (Slot)
open Bundle (Process Record)
open Weave.OddCube (Corner)
open Port (Board Dialogue)
open _root_.CoastlineQ.Own.Cube.Observation (visible)

variable {p : Bits} {n u : ℕ} {s : Supply} {P : Pairs p n} {F : Bits → Bits} {z : Bits}
    {T : Finset Bits} {f : Slot (3*u) → Input n} {b : Fin (4*(3*u)) → Fin n}

theorem first_bill (inj : Function.Injective f) (sat : z∈Complexity.SAT.language) (s : Supply)
    (P : Pairs p n) :
    ∃ a : Bill (E:=3*u) (answers s P z f (n+n)), a.G=0 ∧ a.L=0 ∧ ∀ q, a.price q=q := by
  rw [before s P z f inj,ite_eq_left sat]
  let one : Piece (3*u) :=
    { width := 1
      height := 0
      left := Matrix.of fun _ _ => 1
      right := Matrix.of fun _ _ => 1
      clears := fun _ _ => ⟨1,by simp [Matrix.mul_apply]⟩ }
  have exact : one.matrix=allOn (3*u) := by
    ext i j
    simp [one,Piece.matrix,allOn,Matrix.mul_apply]
  let initial : Bill (E:=3*u) (allOn (3*u)) :=
    ⟨1,fun _ => one,0,0,by rw [Fin.sum_univ_one,exact,add_zero,add_zero]⟩
  exact ⟨initial,rfl,rfl,fun q => by simp [initial,Bill.price,one]⟩

def Active (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)
    (b : Fin (4*(3*u)) → Fin n) :=
  (∃ seed : Bill (E:=3*u) (answers s P z f (n+n)), ∃ parts : ∀ a, Bill (E:=3*u) (test s P f b a),
    seed.G=0 ∧ seed.L=0 ∧ (∀ i, (parts i).G=0 ∧ (parts i).L=0) ∧
    ∀ q>0, seed.price q=q ∧
      seed.price q+(∑ a, (parts a).price q)≤q*(1+24*u) ∧
      seed.price q+(∑ a, (parts a).price q)<q*2^(3*u)) ∧
  (∀ r, 1≤r → AtLevel (pulse (changeAtEnd s P z f) r) r ∧
      Divisible r (1-pulse (changeAtEnd s P z f) r) ∧
      ¬Divisible (r+1) (1-pulse (changeAtEnd s P z f) r)) ∧
  (∀ r, 2≤r → AtLevel (value s P z f r) r ∧
      (value s P z f r).rank=2^(3*u) ∧
      (delta s P z f r).rank=1 ∧
      (∀ i j l, value s P z f r i l-value s P z f r j l=
        (1 : Square (3*u)) i l-(1 : Square (3*u)) j l)) ∧
  Upgrade s P z f (4*(3*u)) ∧
  ∀ r, 4*(3*u)<r → Settlement s P z f (4*(3*u)) r

theorem activated (sel : Selected s P F T z f b) (wide : 2≤u)
    (v : Bits) (sat : v∈Complexity.SAT.language) : Active s P v f b := by
  have inj := sel.matching.distinct
  obtain ⟨start,a,c,unit⟩ := first_bill inj sat s P
  obtain ⟨tests,clean,bound⟩ := discount s P f b (by omega)
  refine ⟨⟨start,tests,a,c,clean,fun q paid => ?_⟩,?_,?_,
    first_upgrade s P v f inj sat wide,?_⟩
  · rw [unit,show 1+24*u=1+2*(4*(3*u)) by omega]
    exact ⟨rfl,bound q paid⟩
  · intro r pos
    obtain ⟨low,ok,stop,_⟩ := on_actual s P v f inj sat (by omega) pos
    exact ⟨low,ok,stop⟩
  · intro r large
    obtain ⟨w,_,d⟩ := increment s P v f inj (by omega) large
    rw [ite_eq_left sat] at d
    exact ⟨strong s P v f inj sat (by omega) large,w,d,gaps s P v f inj (by omega) large⟩
  intro r high
  have size := Block.cheap (by omega : 6≤3*u)
  exact rounds s P v f inj sat (by omega) le_rfl (by omega) high

theorem quiet (inj : Function.Injective f) (s : Supply) (P : Pairs p n)
    (v : Bits) (no : v∉Complexity.SAT.language) (r : ℕ) :
    changeAtEnd s P v f=0 ∧ value s P v f r=1 :=
  ⟨by rw [raw s P v f inj,ite_eq_right no],
    by rw [value,power,start_negative s P v f inj no,one_pow]⟩

set_option maxHeartbeats 2900000 in
theorem closing (s : Supply) :
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (board : Board (3*u)) (y : Bits) (h : ℕ)
        (T : Finset Bits) (r : Record q m.A x.val board) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0),
        Plate.Aligned s m q G K u x board y h T r e d ∧ Integrated m q G C u x board h T r e ∧
        ∃ P : Pairs (Shore.page m.A x.val) (dimension (Shore.page m.A x.val)),
          Agreement m (Shore.page m.A x.val) T (visible board e) C P ∧
          ∀ z : Bits, ∃ (f : Slot (3*u) → Input (dimension (Shore.page m.A x.val)))
            (b : Fin (4*(3*u)) → Fin (dimension (Shore.page m.A x.val))),
            OnGroup s P m.D.fn T z f b ∧
            (∀ v, v∈Complexity.SAT.language → Active s P v f b) ∧
            (∀ v, v∉Complexity.SAT.language → ∀ t, changeAtEnd s P v f=0 ∧ value s P v f t=1) := by
  obtain ⟨m,q,G,K,D,N,programs,k,pos,all⟩ := endpoint s
  refine ⟨m,q,G,K,D,max N 2,programs,k,pos,fun u limit => ?_⟩
  obtain ⟨x,board,y,h,T,r,e,d,aligned,link,P,same,choose⟩ := all u (by omega)
  refine ⟨x,board,y,h,T,r,e,d,aligned,link,P,same,fun z => ?_⟩
  obtain ⟨f,b,group⟩ := choose z
  exact ⟨f,b,group,activated group.1 (by omega),quiet group.1.matching.distinct s P⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.first_bill
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.activated
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.quiet
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.closing
