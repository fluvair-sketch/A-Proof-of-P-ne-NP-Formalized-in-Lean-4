import IUnified

/-! An upper control for the physical cube. A witness beginning with
one forces all old selector and sentinel positions. The ten front bits
can then all be set to one, and all unused positions filled. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open Inside (Data last plan)
open Thread (candidate)
open Ports (Bits)
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {k : ℕ} {u v : Data k} {w : Bits}

def endIndex (k : ℕ) := last k+10
def profile (k i j l : ℕ) : Fan.Block (endIndex k+1) := fun r =>
  if r.val<10 then true else plan k i j l (r.val-10)

def trial (x : Bits) (k i j l : ℕ) :=
  Shape.encode (Shores.span x) (Fan.fill (profile k i j l) (x.length-endIndex k))

theorem fits (u v : Data k) : endIndex k ≤ (data u v).length := by
  have t := room (show Inside.source u v=(Inside.formula u v).encode from rfl) (Inside.exact3 u v)
  have s := Inside.fits u v
  unfold data endIndex;omega

theorem indices {i j : Fin k} {l : Fin (2*k)} {d : ℕ}
    (eq : ∀ r, r≤last k → Assignment.get w (r+10)=plan k i.val j.val l.val r) :
    let f := profile k i.val j.val l.val
    Fan.dominates f w ∧ Allowed (Fan.fill f d) ∧
      ∀ r, r≤last k → Assignment.get (Fan.fill f d) (r+10)=Assignment.get w (r+10) := by
  let f := profile k i.val j.val l.val
  have lo (r : ℕ) (a : r<10) : Assignment.get (Fan.fill f d) r=true := by
    have e := Fan.read_fill f d ⟨r,by unfold endIndex;omega⟩
    exact e.trans (ite_eq_left a)
  have high (r : ℕ) (a : r≤last k) :
      Assignment.get (Fan.fill f d) (r+10)=plan k i.val j.val l.val r := by
    have e := Fan.read_fill f d ⟨r+10,by unfold endIndex;omega⟩
    refine e.trans ?_
    change (if r+10<10 then true else plan _ _ _ _ (r+10-10))=_
    rw [ite_eq_right (by omega),Nat.add_sub_cancel]
  have on' : Assignment.get (Fan.fill f d) 10=true :=
    (high 0 (Nat.zero_le _)).trans (Inside.chart i j l).start
  refine ⟨?_,⟨(lo 4 (by decide)).trans (lo 8 (by decide)).symm,(lo 8 (by decide)).trans on'.symm,
      fun _ => on',fun _ => lo 9 (by decide)⟩,fun r h => (high r h).trans (eq _ h).symm⟩
  intro r _ high'
  have hi := r.isLt
  unfold endIndex at hi
  unfold profile
  split
  · rfl
  have e := eq (r.val-10) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e
  exact e.symm.trans high'

theorem expand (t : ThreeSAT.Witness (data u v) w)
    (head : Assignment.get w 0=true) :
    ∃ (i j : Fin k) (l : Fin (2*k)),
    endIndex k+1≤w.length ∧ Fan.dominates (profile k i.val j.val l.val) w ∧
      candidate (data u v) (trial (data u v) k i.val j.val l.val) := by
  let x := Inside.source u v
  have actual : Original x (Inside.formula u v) := ⟨rfl,Inside.exact3 u v⟩
  obtain ⟨m,sub⟩ := decode actual t
  obtain ⟨φ,e,_,a⟩ := sub.1
  have id := CNF.encode_injective (actual.code.symm.trans e)
  subst φ
  have on' := (value x w 0 (Nat.zero_le _)).trans (m.active head)
  obtain ⟨i,j,l,h⟩ := Inside.structure_high
    (a:=Assignment.get (small x w)) (u:=u) (v:=v) a on'
  have all (r) (p : r≤last k) :
      Assignment.get w (r+10)=plan k i.val j.val l.val r :=
    (value x w r (p.trans (Inside.fits u v))).symm.trans (Inside.agrees h r p)
  have stop : Assignment.get w (last k+10)=true :=
    (value x w _ (Inside.fits u v)).symm.trans h.stop
  have length : endIndex k+1≤w.length := by
    by_contra! lt
    have b : w.length≤last k+10 := by unfold endIndex at lt;omega
    rw [Assignment.get_of_length_le b] at stop;contradiction
  let f := profile k i.val j.val l.val
  let d := (data u v).length-endIndex k
  obtain ⟨order,ok,same⟩ := indices (i:=i) (j:=j) (l:=l) (d:=d) all
  have valid : ThreeSAT.Witness (data u v) (Fan.fill f d) := by
    refine ⟨⟨_,built actual.code,?_,(eval _ _).mpr ⟨ok,?_⟩⟩,t.2⟩
    · have y := fits u v
      rw [Fan.len_fill];unfold d;omega
    have match' := CNF.eval_mapVar_eq (Fan.fill f d) (small x w) (·+10) (Inside.formula u v)
      (fun c hc z hz =>
        let z' := Inside.all_small u v c hc z hz
        (same _ z').trans (value x w z.var (z'.trans (Inside.fits _ _))).symm)
    exact match'.trans a
  exact ⟨i,j,l,length,order,Shape.accepted valid⟩

end
end KnotRoundTrip.Next.Floor
