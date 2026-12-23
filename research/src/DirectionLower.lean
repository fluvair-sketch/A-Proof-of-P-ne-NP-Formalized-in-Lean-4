import DirectionUpper

/-! Place the second-level descriptions of T and its complement on
opposite sides of one address space. Neither sheet is chosen by the
generator. Every generated instance has both occupied and empty stars. -/
namespace BarrierRoundTrip.Shores
open Complexity
open Stars (W vertex live)
open scoped Classical
noncomputable section

abbrev Bounds := Bool → Polynomial ℕ
abbrev Bodies := Bool → Language

def widthBoth (p : Bounds) (x : W) :=
  AddressNormal.room (p false) x + AddressNormal.room (p true) x + 2

theorem length_fp (p : Bounds) : UnaryFn (widthBoth p) :=
  ((AddressNormal.room_fp _).add (AddressNormal.room_fp _)).add (UnaryFn.const 2)

theorem ample (p : Bounds) (b : Bool) (x : W) :
    2 * (p b).eval x.length + 3 ≤ widthBoth p x := by
  unfold widthBoth AddressNormal.room
  cases b <;> omega

def unpack (p : Bounds) (b : Bool) (t : W) :=
  AddressNormal.normalize (p b) (pair (pairFst t) ((pairSnd t).drop 1))

theorem unpack_fp (p : Bounds) (b : Bool) : unpack p b ∈ FP :=
  mem_FP_comp (mem_FP_pair pairFst_mem_FP (drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)))
    (AddressNormal.normalize_fp (p b))

def counter (p : Bounds) (S : Bodies) : Language :=
  {t | let b := side (pairSnd t)
       unpack p b t ∉ S b}

theorem counter_np (p : Bounds) (S : Bodies) (hs : ∀ b, S b ∈ coNP) : counter p S ∈ NP := by
  have each (b : Bool) : unpack p b ⁻¹' (S b)ᶜ ∈ NP :=
    mem_NP_preimage (unpack_fp p b) (mem_complClass.mp (hs b))
  choose f fp ok using fun b => SAT.NPHard_language _ (each b)
  let choose := fun t => if side (pairSnd t) then f true t else f false t
  have run : choose ∈ FP := (side_fp pairSnd_mem_FP).ite_mem_FP (fp true) (fp false)
  have eq : counter p S = choose ⁻¹' SAT.language := by
    ext t
    simp only [counter,Set.mem_ofPred_eq,Set.mem_preimage,choose]
    cases side (pairSnd t)
    · exact ok false t
    · exact ok true t
  rw [eq]
  exact mem_NP_preimage run SAT.language_mem_NP

theorem exact_at (p : Bounds) (S : Bodies) (x : W) (b : Bool) :
    x ∈ polyExistsLang (p b) (S b) ↔
    ∃ a : W, a.length = widthBoth p x ∧ side a=b ∧ pair x a ∉ counter p S := by
  constructor
  · rintro ⟨w,le,ok⟩
    let pad := List.replicate (widthBoth p x - (2*w.length+3)) false
    let a := b :: pair w pad
    have size : a.length = widthBoth p x := by
      have big := ample p b x
      rw [show a = b :: pair w pad from rfl,List.length_cons,pair_length,
        show pad.length = _ from List.length_replicate]
      omega
    have s : side a=b := rfl
    refine ⟨a,size,s,?_⟩
    simp only [counter,Set.mem_ofPred_eq,pairSnd_pair,s,not_not,unpack,pairFst_pair,
      AddressNormal.normalize,AddressNormal.read]
    change pair x ((pairFst (pair w pad)).take ((p b).eval x.length)) ∈ S b
    rw [pairFst_pair,List.take_of_length_le le]
    exact ok
  · rintro ⟨a,_,s,no⟩
    simp only [counter,Set.mem_ofPred_eq,pairSnd_pair,s,not_not,unpack,pairFst_pair,
      AddressNormal.normalize,AddressNormal.read] at no
    exact ⟨_,List.length_take_le _ _,no⟩

theorem lower {T : Language} (h : T ∈ SigmaP 2 ∩ PiP 2) : Expresses T := by
  have both (b : Bool) : (if b then T else Tᶜ) ∈ SigmaP 2 := by
    cases b
    · exact mem_complClass.mp h.2
    · exact h.1
  have form (b : Bool) : (if b then T else Tᶜ) ∈ polyExistsClass coNP := by
    have top := both b
    rwa [show 2=1+1 by rfl,SigmaP_succ,CoLevel.pi_one] at top
  have data (b : Bool) : ∃ p S, S ∈ coNP ∧
      (if b then T else Tᶜ) = polyExistsLang p S := form b
  choose p S hs eq using data
  have even (x) : widthBoth p x % 2=0 := by unfold widthBoth AddressNormal.room;omega
  have big (x) : 0 < widthBoth p x := by unfold widthBoth;omega
  obtain ⟨g,fp,ok⟩ := free_family (counter_np p S hs) (length_fp p) big even
  refine ⟨g,fp,fun x => ?_⟩
  obtain ⟨links,len,edge⟩ := ok x
  let ans := decide (x ∈ T)
  have winner (b : Bool) : (∃ a, hole (g x) a ∧ side a=b) ↔ b=ans := by
    have target : x ∈ polyExistsLang (p b) (S b) ↔ b=ans := by
      rw [← eq b]
      cases b <;> simp [ans,eq_comm]
    rw [exact_at] at target
    refine Iff.trans ?_ target
    constructor
    · rintro ⟨a,⟨v,no⟩,s⟩
      exact ⟨a,(len a).mp v,s,mt (edge a v).mpr no⟩
    · rintro ⟨a,z,s,no⟩
      have v := (len a).mpr z
      exact ⟨a,⟨v,mt (edge a v).mp no⟩,s⟩
  obtain ⟨a,va,_⟩ := (winner ans).mpr rfl
  have code (b : W) (hb : hole (g x) b) : side b=ans :=
    (winner _).mp ⟨b,hb,rfl⟩
  have hasEdge : ∃ b, live (g x) b := by
    let b := (!ans) :: List.replicate (widthBoth p x - 1) false
    have positive := big x
    have v : vertex (g x) b := (len _).mpr (by
      simp only [b,List.length_cons,List.length_replicate];omega)
    refine ⟨b,Classical.byContradiction (fun no => ?_)⟩
    have bad : (!ans)=ans := code b ⟨v,no⟩
    exact (by decide : ∀ r : Bool, (!r) ≠ r) ans bad
  have size : 2 ≤ (pairSnd (g x)).length := by
    rw [Stars.address_length va.1,(len a).mp va.1]
    unfold widthBoth;omega
  refine ⟨⟨⟨links,⟨a,va⟩,hasEdge⟩,size,
    fun u v hu hv => (code u hu).trans (code v hv).symm⟩,fun b hb => ?_⟩
  rw [code b hb]
  exact decide_eq_true_iff

theorem characterization (T : Language) : Expresses T ↔ T ∈ SigmaP 2 ∩ PiP 2 :=
  ⟨upper,lower⟩

end
end BarrierRoundTrip.Shores
#print axioms BarrierRoundTrip.Shores.counter_np
#print axioms BarrierRoundTrip.Shores.exact_at
#print axioms BarrierRoundTrip.Shores.lower
#print axioms BarrierRoundTrip.Shores.characterization
