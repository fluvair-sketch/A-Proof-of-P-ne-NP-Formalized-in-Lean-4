import UnjoinedGame

/-! Make BOTH sides present on every single generated input, even
when the source formula is malformed or unsatisfiable. The common input
is a fixed true 3-CNF, built before the address is chosen. -/
namespace BarrierRoundTrip.Shores
open Complexity
open Stars (W live vertex isolated)
open scoped Classical
noncomputable section

abbrev SAT3 := SAT.ThreeSAT.language
def side (a : W) := a[0]?.getD false
def payload (a : W) := pairFst (a.drop 1)
def sideCheck (x a : W) :=
  if side a then ¬SAT.ThreeSAT.Witness x (payload a) else x ∈ SAT3

def test : Language := {t | sideCheck (pairFst t) (pairSnd t)}
def span (x : W) := 2*x.length+6
def repeated (x : W) (b : Bool) := List.replicate (span x) b

theorem span_fp : UnaryFn span :=
  ((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 6)

theorem side_fp {a : W → W} (ha : a ∈ FP) : FPPred (fun z => side (a z) = true) :=
  FPPred.getBit ha (UnaryFn.const 0)

theorem repeated_fp (b : Bool) : (fun x => repeated x b) ∈ FP :=
  span_fp.replicate_mem_FP b

theorem repeated_side (x : W) (b : Bool) : side (repeated x b) = b := by
  simp [side,repeated,span]

theorem test_np : test ∈ NP := by
  let yes := PanelFormula.formula.encode
  let no := SAT.ThreeSAT.fallbackEncoding
  have pos : yes ∈ SAT3 :=
    (SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨_,PanelFormula.accepted⟩
  have neg : no ∉ SAT3 := SAT.ThreeSAT.fallbackEncoding_not_mem_language
  have read : FPPred (fun z => z ∈ pairLang SAT.ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  have tail := mem_FP_comp (drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)) pairFst_mem_FP
  have valid : FPPred (fun t => SAT.ThreeSAT.Witness (pairFst t) (payload (pairSnd t))) :=
    (read.comp (mem_FP_pair pairFst_mem_FP tail)).of_iff fun _ => mem_pairLang_pair _ _ _
  let g := fun t => if side (pairSnd t) then
    (if SAT.ThreeSAT.Witness (pairFst t) (payload (pairSnd t)) then no else yes)
    else pairFst t
  have fp : g ∈ FP := (side_fp pairSnd_mem_FP).ite_mem_FP
    (valid.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)) pairFst_mem_FP
  have eq : test = g ⁻¹' SAT3 := by
    ext t
    simp only [test,Set.mem_ofPred_eq,Set.mem_preimage,sideCheck,g]
    cases side (pairSnd t)
    · rfl
    · by_cases hit : SAT.ThreeSAT.Witness (pairFst t) (payload (pairSnd t)) <;>
        simp [hit,pos,neg]
  rw [eq]
  exact mem_NP_preimage fp SAT.ThreeSAT.language_mem_NP

theorem true_address {x : W} (hit : x ∈ SAT3) :
    ∃ a : W, a.length = span x ∧ side a = true ∧ SAT.ThreeSAT.Witness x (payload a) := by
  obtain ⟨w,ok⟩ := (SAT.ThreeSAT.mem_language_iff_witness _).mp hit
  have le := SAT.ThreeSAT.witness_length_le _ _ ok
  let pad := List.replicate (span x - (2*w.length+3)) false
  refine ⟨true :: pair w pad,?_,rfl,?_⟩
  · rw [List.length_cons,pair_length,show pad.length = _ from List.length_replicate]
    unfold span;omega
  · simp only [payload,List.drop_succ_cons,List.drop_zero,pairFst_pair]
    exact ok

/-- This extra condition records the original geometry at every address,
including the two routes for the subsequent support calculation. -/
def linked (y : W) := ∀ a, vertex y a →
    Static.valid y a ∧ SecondExchange.Square 2 (Static.base y) (Static.other a) ∧
    Cut.Routes (Static.base y) (Static.main a) (live y a) ∧
    (Static.value (Static.base y) a = 1 ↔ ¬ live y a)

def Instance (x y : W) :=
  linked y ∧ (∀ a, vertex y a ↔ a.length = span x) ∧
  ∀ a, vertex y a → (live y a ↔ sideCheck x a)

/-- Same generator g for both decisions and for all witnesses. -/
theorem build : ∃ g ∈ FP, ∀ x, Instance x (g x) := by
  obtain ⟨N,q,run⟩ := AddressNormal.machine test_np
  let φ := fun x => AddressNormal.program N q x (span x)
  have fp : (fun x => (φ x).encode) ∈ FP :=
    TapeCuts.free_fp N q (mem_FP_pair id_mem_FP (constFn_mem_FP [])) span_fp
      (by intro x;unfold span;omega)
  refine ⟨fun x => Static.pack (φ x) (span x),Static.pack_fp fp span_fp,fun x => ?_⟩
  have size : span x ≤ (φ x).encode.length := TapeCuts.address_fits _ _ _ _
  have even : span x % 2 = 0 := by unfold span;omega
  have length := Stars.fixed_length (φ x) (span x)
  refine ⟨?_,length,?_⟩
  · intro a v
    have len := (length a).mp v
    have all := Cut.read_cut (φ x) _ size even a len SecondExchange.odd_k15 SecondExchange.odd_k15
    rw [Static.base_pack]
    exact ⟨(Static.valid_iff _ _ size even a).mpr len,
      ((Static.full _ _ size even).1 a len).2.2.1,Cut.address (φ x) _ size a len,all.2.2.2.2.2.1⟩
  · intro a v
    have len := (length a).mp v
    have h := AddressNormal.arithmetic (q:=q) run x a
    rw [len] at h
    apply (Stars.support _ _ size a len).trans
    exact h.trans (by simp only [test,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair])

def mixed (y : W) := y ∈ isolated ∧ ∃ a, live y a
def region (y : W) := linked y ∧ mixed y

theorem both {x y : W} (h : Instance x y) : region y := by
  have valid (b) : vertex y (repeated x b) := (h.2.1 _).mpr List.length_replicate
  have zero : live y (repeated x false) ↔ x ∈ SAT3 := by
    rw [h.2.2 _ (valid false),sideCheck,repeated_side];rfl
  refine ⟨h.1,?_⟩
  by_cases sat : x ∈ SAT3
  · obtain ⟨a,len,s,ok⟩ := true_address sat
    have v := (h.2.1 a).mpr len
    refine ⟨⟨a,v,?_⟩,_,zero.mpr sat⟩
    rw [h.2.2 _ v,sideCheck,s];simp [ok]
  · refine ⟨⟨_,valid false,mt zero.mp sat⟩,repeated x true,?_⟩
    rw [h.2.2 _ (valid true),sideCheck,repeated_side]
    exact fun ok => sat ((SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨_,ok⟩)

theorem bit {x y a : W} (h : Instance x y) (v : vertex y a) (miss : ¬live y a) :
    side a = true ↔ x ∈ SAT3 := by
  rw [h.2.2 _ v,sideCheck] at miss
  cases e : side a
  · rw [e] at miss
    exact ⟨fun t => (Bool.false_ne_true t).elim,fun yes => (miss yes).elim⟩
  · rw [e] at miss
    exact ⟨fun _ => (SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨_,not_not.mp miss⟩,fun _ => rfl⟩

end
end BarrierRoundTrip.Shores
#print axioms BarrierRoundTrip.Shores.build
#print axioms BarrierRoundTrip.Shores.both
#print axioms BarrierRoundTrip.Shores.bit
