import OpenReturn

/-! Cut the two constructive legs as well as the graph. No strategy on
the other side is assumed. These are uniform functions on ordinary
encodings, with no oracle and no advice. -/
namespace BarrierRoundTrip.Stars
open Complexity
open scoped Classical
noncomputable section

def FindHole := ∃ f ∈ FP, ∀ y ∈ isolated, vertex y (f y) ∧ ¬live y (f y)

def FillAll := ∃ f ∈ FP, ∀ y ∉ isolated, ∀ a, vertex y a → edge y a (f (pair y a))

theorem find_of_eq (eq : P = NP) : FindHole := by
  obtain ⟨f,fp,ok⟩ := ReturnSearch.sigma_selector eq Polynomial.X (Polynomial.X+1) check_P
  rw [← shape] at ok
  refine ⟨f,fp,fun y hit => ?_⟩
  have all (w : W) (cap : w.length ≤ (pair y (f y)).length+1) :
      vertex y (f y) ∧ ¬Follow.Ext (pairFst y,stem (f y)) w := by
    simpa only [check,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using
      (ok y hit).2 w (by simpa using cap)
  refine ⟨(all [] (Nat.zero_le _)).1,?_⟩
  rintro ⟨w,_,win⟩
  have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ win.1
  have := pairFst_length_le y
  exact (all w (by rw [pair_length];omega)).2 win

theorem fill_of_eq (eq : P = NP) : FillAll := by
  let V : Language := {t | edge (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have easy : V ∈ P :=
    FPPred.mem_P ((vertex_fp y a).and (extension_fp y a pairSnd_mem_FP))
  obtain ⟨f,fp,ok⟩ := ReturnSearch.selector eq (Polynomial.X+1) easy
  refine ⟨f,fp,fun z no b valid => ?_⟩
  have yes : live z b := Classical.byContradiction (fun bad => no ⟨b,valid,bad⟩)
  obtain ⟨w,h⟩ := yes
  have le : w.length ≤ (pairFst z).length+1 := SAT.ThreeSAT.witness_length_le _ _ h.2.1
  have := pairFst_length_le z
  have v : pair z b ∈ polyExistsLang (Polynomial.X+1) V :=
    ⟨w,by rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pair_length];omega,
      by simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using h⟩
  have r : pair (pair z b) (f (pair z b)) ∈ V := (ok _ v).2
  simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using r

/-- For the 'all addresses have a witness' player the length-zero
address slice suffices. The chosen witness can be checked in P. -/
theorem fill_iff : FillAll ↔ P = NP := by
  refine ⟨?_,fill_of_eq⟩
  rintro ⟨f,fp,all⟩
  have read := mem_FP_comp (mem_FP_pair Pinned.input_fp (constFn_mem_FP [])) fp
  have test := extension_fp Pinned.input_fp (constFn_mem_FP []) read
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply test.of_iff
  intro z
  obtain ⟨v,hit⟩ := pin z
  constructor
  · exact fun h => hit.mp ⟨_,v,h⟩
  · intro yes
    have no : Pinned.input z ∉ isolated := by
      rintro ⟨a,ha,miss⟩
      have len := (address_length ha).symm.trans (address_length v)
      have same : a=[] := List.length_eq_zero_iff.mp len
      exact miss (same.symm ▸ hit.mpr yes)
    exact (all _ no [] v).2

/-- A reduction with a decoder, not just equality of the two decisions.
For a P-verifiable witness language, ANY isolated address found by
the procedure can be converted into an accepted witness. -/
theorem recoverable (p : Polynomial ℕ) {S : Language} (easy : S ∈ P) :
    ∃ g ∈ FP, ∀ x, (x ∈ polyExistsLang p S ↔ g x ∈ isolated) ∧
      ∀ a, vertex (g x) a → ¬live (g x) a → AddressNormal.normalize p (pair x a) ∈ S := by
  let D := AddressNormal.normalize p ⁻¹' Sᶜ
  have dec : D ∈ NP := P_subset_NP (mem_P_preimage (AddressNormal.normalize_fp p) (P_compl easy))
  obtain ⟨N,q,run⟩ := AddressNormal.machine dec
  let m := AddressNormal.room p
  let φ := fun x => AddressNormal.program N q x (m x)
  let g := fun x => Static.pack (φ x) (m x)
  have fp : g ∈ FP := Static.pack_fp (AddressNormal.program_fp N q p) (AddressNormal.room_fp p)
  refine ⟨g,fp,fun x => ?_⟩
  have size : m x ≤ (φ x).encode.length := TapeCuts.address_fits _ _ _ _
  have addr (a) : vertex (g x) a ↔ a.length=m x := fixed_length _ _ _
  have correct (a : W) (len : a.length=m x) : live (g x) a ↔ pair x a ∈ D := by
    have h := AddressNormal.arithmetic (q:=q) run x a
    rw [len] at h
    exact (support _ _ size a len).trans h
  constructor
  · rw [AddressNormal.exact_addresses]
    simp only [isolated,Set.mem_ofPred_eq,addr]
    exact exists_congr fun a => and_congr_right fun len => (not_congr (correct a len)).symm
  · intro a valid no
    exact Classical.byContradiction fun neg => no ((correct _ ((addr a).mp valid)).mpr neg)

/-- A positive selector is not generally a decider for an existential-
universal formula. Here its restriction to the recoverable slice is
enough to decide every ordinary NP language. -/
theorem find_iff : FindHole ↔ P = NP := by
  refine ⟨?_,find_of_eq⟩
  rintro ⟨f,fp,yes⟩
  apply Set.Subset.antisymm P_subset_NP
  intro T h
  rw [← sigma_one,SigmaP_one] at h
  obtain ⟨p,S,easy,rfl⟩ := h
  obtain ⟨g,hg,ok⟩ := recoverable p easy
  have eval := mem_FP_comp (mem_FP_pair id_mem_FP (mem_FP_comp hg fp))
    (AddressNormal.normalize_fp p)
  apply FPPred.mem_P
  have test : FPPred (fun x => x ∈ S) := exists_decisionFn_of_mem_P easy
  apply (test.comp eval).of_iff
  intro x
  change AddressNormal.normalize p (pair x (f (g x))) ∈ S ↔ _
  constructor
  · intro pass
    rw [AddressNormal.normalize,pairFst_pair,pairSnd_pair] at pass
    exact ⟨_,List.length_take_le _ _,pass⟩
  · intro pass
    obtain ⟨v,miss⟩ := yes _ ((ok x).1.mp pass)
    exact (ok x).2 _ v miss

theorem separate :
    (FindHole ↔ Static.RoundTrip) ∧ (FillAll ↔ Static.RoundTrip) ∧
    (FindHole ↔ FillAll) :=
  ⟨find_iff.trans Static.roundtrip_iff.symm,fill_iff.trans Static.roundtrip_iff.symm,
    find_iff.trans fill_iff.symm⟩

end
end BarrierRoundTrip.Stars
#print axioms BarrierRoundTrip.Stars.fill_iff
#print axioms BarrierRoundTrip.Stars.recoverable
#print axioms BarrierRoundTrip.Stars.find_iff
#print axioms BarrierRoundTrip.Stars.separate
