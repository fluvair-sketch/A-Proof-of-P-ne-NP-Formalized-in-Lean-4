import FWQuantJoint

/-! One set of sites and one family of row lists, chosen before
    any invoice. The only probes used are the native coordinate tests. -/
namespace FinalWeave.Weft
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open _root_.CoastlineQ.Own.Cube.Observation (cover)
open Feedback.Native (defend)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate)
open PNP.Weaving (Supply)
open Paid (Vec signal)
open QuantDirection (target)
open scoped Classical
noncomputable section
variable {p z : Bits} {n E K : ℕ} {m : Cube.Machines} {s : Supply}
    {P : Pairs p n} {T V : Finset Bits} {S U : Finset (Slot E)}

structure Panel (s : Supply) (m : Cube.Machines) (P : Pairs p n) (z : Bits) (E : ℕ) where
  site : Slot E ↪ Fin n
  code : Vec E → Input n
  read : ∀ v i, Mask.bit (code v (site i))=v i
  tail : ∀ v, ∃ a : Input (n/2), Pairs.extend n a=code v
  current : ∀ v w, P.now m.D.fn (code v)=P.now m.D.fn (code w)
  initial : ∀ v w, IndexSAT.report s P (code v) []=IndexSAT.report s P (code w) []
  guarded : ∀ v w, Refund.view s P z (code v)=Refund.view s P z (code w)

variable (a : Panel s m P z E)
theorem Panel.inj : Function.Injective a.code := by
  intro x y eq
  funext i
  rw [←a.read x i,eq,a.read]

theorem Panel.probe (x : Vec E) (i : Slot E) :
    Mask.bit (IndexSAT.reply s P (a.code x) (IndexSAT.probe (a.site i)))=x i := by
  rw [IndexSAT.one,a.read]

theorem Panel.sum (x : Vec E) (D : Finset (Slot E)) :
    (∑ i ∈ D, Mask.bit (IndexSAT.reply s P (a.code x) (IndexSAT.probe (a.site i))))=
      StopParity.part D x :=
  Finset.sum_congr rfl (fun i _ => a.probe x i)

theorem Panel.early (i : Slot E) : (a.site i).val<n/2 := by
  by_contra! no
  have v := a.read (Mask.pin i) i
  obtain ⟨t,eq⟩ := a.tail (Mask.pin i)
  rw [←eq] at v
  simp [Pairs.extend,no.not_gt,Mask.bit,Mask.pin] at v

def collision (w : Book E) (x y : Vec E) :=
  signal w.first x=signal w.first y ∨ signal w.second x=signal w.second y

theorem adversary {i j k : Slot E} {q : ℕ} {w : Book E}
    (sub : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uk : k∉U)
    (wide : 2≤E) (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E) :
    ∃ x y : Vec E, MergeLimit.half x ∧ MergeLimit.half y ∧
      collision w x y ∧ target S U x≠target S U y ∧
      ∃ D ∈ ({S,U} : Finset (Finset (Slot E))), StopParity.part D x≠StopParity.part D y ∧
        ∃ l∈D, x l≠y l := by
  obtain ⟨v,hit,⟨x,y,hx,hy,eq⟩,fail⟩ := QuantSwap.trap sub si sj uj uk wide bits ok cheap
  have ne := (QuantDirection.diff S U hx.1 hy.1).mp (by rw [eq];exact hit)
  refine ⟨x,y,hx,hy,?_,ne,?_⟩
  · by_contra miss
    exact fail x y eq ⟨(QuantDirection.fit_iff _).mpr (fun e => (miss (.inl e)).elim),
      (QuantDirection.fit_iff _).mpr (fun e => (miss (.inr e)).elim)⟩
  have someCut : ∃ D ∈ ({S,U} : Finset (Finset (Slot E))),
      StopParity.part D x≠StopParity.part D y := by
    by_contra! h
    exact ne (Prod.ext (h S (by simp)) (h U (by simp)))
  obtain ⟨D,d,change⟩ := someCut
  refine ⟨D,d,change,?_⟩
  by_contra! same
  exact change (Finset.sum_congr rfl same)

def answer (m : Cube.Machines) (P : Pairs p n) (X : Input n) (i : Fin n) :=
  Query.result P X i (Query.pick m.F)

structure Check (m : Cube.Machines) (P : Pairs p n) (V T : Finset Bits)
    (X : Input n) (i : Fin n) : Prop where
  retained : V⊆(P.full X i T).toFinset
  size : (Query.ask P X i).length≤153*p.length^7
  fault : Cube.Fault p (answer m P X i) (P.row i (!(X i)))
  row : defend m.R.fn p (answer m P X i)=P.row i (!(X i))
  success : answer m P X i∈cover p (P.full X i T).toFinset

theorem check (valid : p∈Shore.dom) (no : p∉Shore.Q) (core : Cube.Core p T)
    (agree : Agreement m p T V K P) (X : Input n) (i : Fin n) :
    Check m P V T X i := by
  obtain ⟨_,given⟩ := agree.ordinary
  exact ⟨given.held X i,(agree.bill X i).2,
    Query.unique_fault P X i valid no agree.algorithm.2,
    (agree.recovered X i).1,(agree.recovered X i).2 T core⟩

structure Contrast (s : Supply) (m : Cube.Machines) (P : Pairs p n) (z : Bits)
    (V T : Finset Bits) (X Y : Input n) (i : Fin n) : Prop where
  different : X i≠Y i
  equalLength : (Query.ask P X i).length=(Query.ask P Y i).length
  left : Check m P V T X i
  right : Check m P V T Y i
  exclusive : Disjoint (cover p (P.full X i T).toFinset) (cover p (P.full Y i T).toFinset)
  now : P.now m.D.fn X=P.now m.D.fn Y
  later : P.later m.D.fn T X i≠P.later m.D.fn T Y i
  answers : answer m P X i≠answer m P Y i
  refutes : defend m.R.fn p (answer m P X i)≠defend m.R.fn p (answer m P Y i)
  replies : IndexSAT.reply s P X (IndexSAT.probe i)≠IndexSAT.reply s P Y (IndexSAT.probe i)
  locked : ∀ d, Press.observe s d true (Press.middle P z) (Press.queryWord P X X)=true ∧
    Press.observe s d true (Press.middle P z) (Press.queryWord P Y X)≠true
  free : ∀ d, Press.observe s d false (Press.middle P z) (Press.queryWord P X X)=true ∧
    Press.observe s d false (Press.middle P z) (Press.queryWord P Y X)=true

theorem Panel.contrast (valid : p∈Shore.dom) (no : p∉Shore.Q) (core : Cube.Core p T)
    (agree : Agreement m p T V K P) (sat : z∈SAT.language)
    {x y : Vec E} {l : Slot E} (ne : x l≠y l) :
    Contrast s m P z V T (a.code x) (a.code y) (a.site l) := by
  let X := a.code x
  let Y := a.code y
  let i := a.site l
  have diff : X i≠Y i := fun e =>
    ne ((a.read x l).symm.trans ((congrArg Mask.bit e).trans (a.read y l)))
  have dis := P.incompatible X Y i core diff
  have h := check valid no core agree X i
  have k := check valid no core agree Y i
  refine ⟨diff,(Query.length P X i).trans (Query.length P Y i).symm,h,k,dis,a.current x y,
    ?_,?_,?_,?_,fun d => ?_,fun d => ?_⟩
  · intro eq
    have mem : P.later m.D.fn T (a.code x) (a.site l)∈cover p (P.full X i T).toFinset :=
      P.winner X i core m.chooses
    rw [eq] at mem
    exact Set.disjoint_left.mp dis mem (P.winner Y i core m.chooses)
  · intro eq
    exact Set.disjoint_left.mp dis h.success (eq.symm ▸ k.success)
  · intro eq
    have same := (P.different _ _ _ _ (h.row.symm.trans (eq.trans k.row))).2
    exact diff ((by decide : ∀ b c : Bool, (!b)=(!c) → b=c) _ _ same)
  · rw [IndexSAT.one,IndexSAT.one]
    exact diff
  · exact ⟨(Press.locked_bit s P z X X d).mpr rfl,fun e =>
      diff (congrFun ((Press.locked_bit s P z Y X d).mp e).symm i)⟩
  exact ⟨(Press.free_bit s P z X X d).mpr (.inr sat),
    (Press.free_bit s P z Y X d).mpr (.inr sat)⟩

/-- The pair selected by the invoice is also the pair in the physical
    memory versus reread alternative. The time here is actual tape travel. -/
theorem Panel.motion (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (rates : Rates p K n) (pos : 0<K)
    {x y : Vec E} {l : Slot E} (ne : x l≠y l)
    {k : ℕ} {M : TM k} {H : Bits → Bits} {W : ℕ → ℕ}
    (gives : Query.Gives H) (run : M.ComputesInTime H W) (C : Query.Boundary P M) :
    let X := a.code x
    let Y := a.code y
    let i := a.site l
    C.record X≠C.record Y ∨ (C.record X=C.record Y ∧ Query.Again C X Y i (n/2) ∧
      ∃ d r, p.length^7<10*K*d ∧ Pairs.Read M p (Query.payload P X i) (C.clock X+d) r ∧
        Pairs.Read M p (Query.payload P Y i) (C.clock Y+d) r) := by
  intro X Y i
  by_cases same : C.record X=C.record Y
  · have diff : X i≠Y i := fun e =>
      ne ((a.read x l).symm.trans ((congrArg Mask.bit e).trans (a.read y l)))
    have past : ∀ r, (Query.payload P X i)[r]?≠(Query.payload P Y i)[r]? →
        r<Query.startAt n+(n/2)*Shore.width p := by
      obtain ⟨u,ex⟩ := a.tail x
      obtain ⟨v,ey⟩ := a.tail y
      unfold X Y
      rw [←ex,←ey]
      exact fun _ d => Query.changed P (Nat.div_le_self ..) u v i d
    have again := C.return_at X Y i valid no gives run same diff (Nat.div_le_self ..) past
    refine .inr ⟨same,again,?_⟩
    obtain ⟨d,r,far,_,_,_,left,right⟩ := again
    exact ⟨d,r,rates.travel.trans_lt (Nat.mul_lt_mul_of_pos_left far (by positivity)),left,right⟩
  exact .inl same

end
end FinalWeave.Weft
#print axioms FinalWeave.Weft.Panel.inj
#print axioms FinalWeave.Weft.Panel.sum
#print axioms FinalWeave.Weft.Panel.early
#print axioms FinalWeave.Weft.adversary
#print axioms FinalWeave.Weft.Panel.contrast
#print axioms FinalWeave.Weft.Panel.motion
