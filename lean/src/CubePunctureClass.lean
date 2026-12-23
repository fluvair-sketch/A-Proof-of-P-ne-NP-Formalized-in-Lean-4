import CubePuncture

/-! Each original active page supports a short witness separating the
ordered head class from every other row. On the masked family the
semantic one-class promise is exactly the unsatisfiable case. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.CircuitCode Complexity.SAT
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {j pad : ℕ} {M : TM j} {x r : W} {φ : CNF}

theorem isolator (alive : M.qstart≠M.qhalt) (big : 131072≤(Shore.page M pad).length) :
    ∃ C, Head.sole M pad C := by
  let P := Select.packet M pad
  have go := active alive pad
  have safe : Stop.safeStart P := fun halt => (go halt).elim
  obtain ⟨C,wf,bound,ok⟩ := Head.build P (Select.codec M pad).fit
  have price := Head.small (P:=P) (Shore.time_level M pad) big wf bound
  exact ⟨C,⟨wf,price⟩,fun r => (not_congr (Head.test_iff M pad _ r)).trans
    (Head.miss safe (Select.space M pad) ok r)⟩

theorem head_always (alive : M.qstart≠M.qhalt) (size : x.length<Shore.span M pad)
    (h : Head.home M pad r) :
    ¬demand (Shore.page M pad) (guardAt (Select.packet M pad) x).encode r :=
  (literal_failure alive size r).mpr ⟨_,h,Head.distinct _,Or.inl rfl⟩

def split (p c : W) :=
  c.length≤p.length^3 ∧ ∃ r s d : W, r.length=Shore.width p ∧ s.length=Shore.width p ∧
    d.length≤p.length^3 ∧ ¬demand p c r ∧ ¬demand p c s ∧ ¬demand p d r ∧ demand p d s

theorem distinguish (h : split x r) :
    ∃ a b, ¬demand x r a ∧ ¬demand x r b ∧ ¬Semantic.same x a b := by
  obtain ⟨_,a,b,c,_,_,l,k,t,no,yes⟩ := h
  exact ⟨a,b,k,t,fun e => no ((e c l).mpr yes)⟩

def focused (M : TM j) (pad : ℕ) (x : W) := guardAt (Select.packet M pad) x

theorem other (alive : M.qstart≠M.qhalt) (shape : φ.Is3CNF)
    (room : φ.encode.length≤(Shore.page M pad).length) (sat : φ.Satisfiable) :
    ∃ z, z.length=Shore.width (Shore.page M pad) ∧ ¬Head.home M pad z ∧
      ¬demand (Shore.page M pad) (focused M pad φ.encode).encode z := by
  let P := Select.packet M pad
  have l : φ.encode.length<Shore.span M pad := by rw [Shore.time_level];omega
  obtain ⟨u,len,eval⟩ := (CNF.satisfiable_iff_short_witness φ).mp sat
  have enough : u.length≤Shore.span M pad := by
    have b := CNF.maxVar_le_encode_length φ
    rw [Shore.time_level];omega
  obtain ⟨i,h⟩ := padded enough
  let k : Wide.Index P.w := (i.1,⟨0,Nat.two_pow_pos _⟩)
  have hit : enabled P.w φ.encode (Wide.target k) := by
    apply (recognized shape k).mpr
    change CNF.eval (Nat.toBits (Shore.span M pad) i.1.val) φ=true
    rw [h,CNF.eval_append_replicate_false,eval]
  refine ⟨Wide.row k,(Head.frame_size _ _ _).trans (Shore.packet_length _ _).symm,
    fun home => ?_,(literal_failure alive l _).mpr
      ((spelling P k).mpr (Or.inr hit))⟩
  have e := Trial.initial.inj (Option.some.inj ((Wide.encoded P k).symm.trans home))
  have impossible := Writable.out.inj (congrFun e 1)
  change 0=(Shore.page M pad).length+1 at impossible
  omega

theorem only (alive : M.qstart≠M.qhalt) (shape : φ.Is3CNF)
    (room : φ.encode.length≤(Shore.page M pad).length) (no : ¬φ.Satisfiable)
    (v : ¬demand (Shore.page M pad) (focused M pad φ.encode).encode r) :
    Head.home M pad r := by
  have size : φ.encode.length<Shore.span M pad := by rw [Shore.time_level];omega
  obtain ⟨loc,eq,_,bad⟩ := (literal_failure alive size r).mp v
  rcases bad with a|⟨_,_,use⟩
  · subst loc;exact eq
  exact (no ⟨_,(Shore.Pick.read_all shape (Shore.Pick.sufficient φ) _).mp use⟩).elim

theorem split_iff (alive : M.qstart≠M.qhalt) (shape : φ.Is3CNF)
    (room : φ.encode.length≤(Shore.page M pad).length)
    (big : 131072≤(Shore.page M pad).length) :
    let p := Shore.page M pad
    let c := (focused M pad φ.encode).encode
    split p c ↔ φ.Satisfiable := by
  have l : φ.encode.length<Shore.span M pad := by rw [Shore.time_level];omega
  constructor
  · intro block
    by_contra no
    obtain ⟨r,s,a,b,n⟩ := distinguish block
    exact n (Semantic.lift (Head.same (only alive shape room no a) (only alive shape room no b)))
  intro yes
  obtain ⟨C,one⟩ := isolator alive big
  obtain ⟨s,h,diff,bad⟩ := other alive shape room yes
  have anchor := Head.actual M pad
  have fee := minus_bill (Shore.time_level M pad) (by omega) room (Select.codec M pad).fit
  exact ⟨fee.2,_,s,C.encode,Head.size anchor,h,one.1.2,head_always alive l anchor,bad,
    (one.2 _).mpr anchor,Classical.byContradiction fun z => diff ((one.2 s).mp z)⟩

end
end KnotRoundTrip.Next.Saturation.Mask
