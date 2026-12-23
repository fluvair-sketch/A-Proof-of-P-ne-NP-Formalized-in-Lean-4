import EMatch

/-! Translation in both directions on the native variable-length
witness type. In particular no condition is imposed on unspecified
positions of a short old assignment. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT SixPorts LivePairs LiveFork
open scoped Classical
noncomputable section

variable {p x w : Bits} {b : Bool} {a : Role} {L : ℕ} {φ : CNF}

structure Source (x p : Bits) (φ : CNF) : Prop where
  code : x=φ.encode
  three : φ.Is3CNF
  short : p.length<limit x

theorem has_source (h : Forced (x,p) b) : ∃ φ, Source x p φ := by
  obtain ⟨v,⟨⟨ψ,e,l,_⟩,s⟩,j⟩ := (h.2 b).mpr rfl
  change x=ψ.encode at e
  change x∈ThreeSAT.Syntax.language at s
  change p++[b] <+: v at j
  have len : p.length+1≤v.length := by simpa using j.length_le
  exact ⟨ψ,e,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (e ▸ s),lt_of_lt_of_le len l⟩

theorem specify : p++[b] <+: w ↔ p.length<w.length ∧
    (∀ i, i<p.length → Assignment.get w i=Assignment.get p i) ∧
    Assignment.get w p.length=b := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [List.append_assoc]
    refine ⟨by simp,fun i h => Assignment.get_append_left p _ i h,?_⟩
    rw [Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rintro ⟨l,prev,hit⟩
  refine List.prefix_iff_getElem?.mpr ?_
  intro i h
  have hi : i≤p.length := by simpa using h
  rw [List.getElem?_eq_getElem (hi.trans_lt l)]
  rcases hi.eq_or_lt with eq|lt
  · subst i
    rw [List.getElem_append_right le_rfl]
    simp only [Assignment.get,List.getElem?_eq_getElem l,Option.getD_some] at hit
    simpa using hit
  rw [List.getElem_append_left lt]
  apply congrArg some
  have a := prev i lt
  simpa only [Assignment.get,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem
    (lt.trans l),Option.getD_some] using a

def down (L : ℕ) (w : Bits) :=
  Assignment.ofFn L (fun i => Assignment.get w (variableAt L i))

theorem readback (h : Source x p φ) (hw : ThreeSAT.Witness (paper x) w)
    (e : head a (limit x) p <+: w) :
    let b := Assignment.get w (width (limit x))
    Matches a (limit x) p w ∧ yes (child (x,p) b) := by
  obtain ⟨ψ,eq,_,ev⟩ := hw.1
  have same := CNF.encode_injective (eq.symm.trans (builds h.code))
  subst ψ
  obtain ⟨l,r⟩ := (semantics _ _ _).mp ev
  have m := (constraints e h.short).mp l
  have t : x∈ThreeSAT.Syntax.language := by
    rw [h.code,ThreeSAT.Syntax.encode_mem_language_iff];exact h.three
  refine ⟨m,down (limit x) w,⟨⟨φ,h.code,(Assignment.ofFn_length _ _).le,?_⟩,t⟩,?_⟩
  · refine Eq.trans (b:=CNF.eval w (φ.mapVar (·+offset (limit x)))) ?_ r
    symm
    apply CNF.eval_mapVar_eq
    intro c mem l hl
    have low := (Clause.var_le_maxVar hl).trans
      ((CNF.clause_maxVar_le_maxVar mem).trans (CNF.maxVar_le_encode_length _))
    have q : l.var<limit x := by rw [limit,h.code];exact Nat.lt_succ_of_le low
    exact (Assignment.ofFn_get (fun j => Assignment.get w (variableAt (limit x) j)) q).symm
  refine specify.mpr ⟨by rw [down,Assignment.ofFn_length];exact h.short,?_,?_⟩
  · intro i hi
    exact (Assignment.ofFn_get _ (hi.trans h.short)).trans (m.prior _ hi)
  exact (Assignment.ofFn_get _ h.short).trans m.branch

def up (a : Role) (L : ℕ) (p : Bits) (b : Bool) (w : Bits) :=
  (head a L p ++ [b,true]) ++ w

theorem lift_get (a : Role) (L : ℕ) (p : Bits) (b : Bool) (w : Bits) (i : ℕ) :
    Assignment.get (up a L p b w) (variableAt L i)=Assignment.get w i := by
  have r : (head a L p++[b,true]).length = offset L := by simp [length,offset]
  rw [up,variableAt,Assignment.get,List.getElem?_append_right (by rw [r];omega),r,
    Nat.add_sub_cancel];rfl

theorem kept (a : Role) (L : ℕ) (p : Bits) (b : Bool) (w : Bits) :
    head a L p++[b] <+: up a L p b w := by
  refine ⟨true::w,?_⟩
  simp [up]

theorem extension (h : Source x p φ) (allow : permitted a b)
    (hw : ThreeSAT.Witness x w) (pref : p++[b] <+: w) :
    ThreeSAT.Witness (paper x) (up a (limit x) p b w) := by
  let L := limit x
  let v := up a L p b w
  have f := kept a L p b w
  have e : head a L p <+: v := (List.prefix_append _ _).trans f
  have s := specify.mp f
  have branch : Assignment.get v (width L)=b := by simpa only [length] using s.2.2
  have old := specify.mp pref
  have m : Matches a L p v := by
    constructor
    · change Assignment.get ((head a L p++[b,true])++w) (width L+1)=true
      rw [List.append_assoc,Assignment.get,List.getElem?_append_right (by rw [length];omega),
        length,Nat.add_sub_cancel_left];rfl
    · rwa [branch]
    · exact fun i hi => (lift_get a L p b w i).trans (old.2.1 i hi)
    rw [branch]
    exact (lift_get a L p b w p.length).trans old.2.2
  have len := ThreeSAT.witness_length_le _ _ hw
  have typed : paper x∈ThreeSAT.Syntax.language := by
    rw [builds h.code,ThreeSAT.Syntax.encode_mem_language_iff];exact exact3 h.three _
  refine ⟨⟨_,builds h.code,?_,(semantics _ _ _).mpr ⟨(constraints e h.short).mpr m,?_⟩⟩,typed⟩
  · apply le_trans _ (room x)
    simp only [up,List.length_append,List.length_cons,List.length_nil,length,offset]
    unfold limit;omega
  obtain ⟨ψ,eq,_,ev⟩ := hw.1
  have same := CNF.encode_injective (eq.symm.trans h.code)
  subst ψ
  exact (CNF.eval_mapVar_eq _ w _ φ (fun _ _ lit _ => lift_get a L p b w lit.var)).trans ev

end
end KnotRoundTrip.Next.Ports
