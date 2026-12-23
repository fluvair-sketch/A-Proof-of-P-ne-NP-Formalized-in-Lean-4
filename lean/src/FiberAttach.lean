import FiberEscape

/-! Attach a labelled address to the actual historical lift. This is an
extra gluing rule: the old K15 corner exchange alone does not impose it.
The payload is carried literally through a change of orientation. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Stars (W vertex live edge)
open Shores (side SAT3)
open Cut (phase)
open scoped Classical
noncomputable section

def attach (X : Memory.Table) (p : W) : W := phase X :: p

theorem acted (X : Memory.Table) (p : W) :
    attach (TwoLaps.other X) p = flip (attach X p) := by
  rw [attach,Cut.turns];rfl

theorem even (X : Memory.Table) (p : W) :
    attach (TwoLaps.other (TwoLaps.other X)) p = attach X p := by
  rw [TwoLaps.square]

def baseTable : Memory.Table := Memory.fromMask (fun _ => false) (false,false)

theorem table_at (b : Bool) : ∃ X : Memory.Table, phase X=b := by
  by_cases same : phase baseTable=b
  · exact ⟨baseTable,same⟩
  · exact ⟨TwoLaps.other baseTable,(Cut.turns _).trans
      ((by decide : ∀ a b : Bool, a≠b → (!a)=b) _ _ same)⟩

theorem strip {a : W} (pos : 0<a.length) :
    side a :: a.drop 1 = a := by cases a with
  | nil => contradiction
  | cons => rfl

/-- For EVERY pair of histories and the remaining address bits of h,
exactly one history selects h and the other selects the escaping fibre.
Selecting the correct history is a separate choice. -/
theorem sewn {x y h : W} (build : Built x y) (one : Shores.hole y h) (X : Memory.Table) :
    let p := h.drop 1
    let a := attach X p
    let b := attach (TwoLaps.other X) p
    (a=h ∧ b=flip h ∧ Shores.hole y a ∧ escapes y flip b) ∨
    (b=h ∧ a=flip h ∧ Shores.hole y b ∧ escapes y flip a) := by
  have back := strip (pos build one)
  have lost := (directed build one (flip h)).1.mpr rfl
  change (attach X _ = h ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _)
  by_cases eq : phase X = side h
  · have a : attach X (h.drop 1) = h := by rw [attach,eq,back]
    left
    simpa only [acted,a,true_and] using And.intro one lost
  · have opposite : phase (TwoLaps.other X) = side h := (Cut.turns _).trans
      ((by decide : ∀ a b : Bool, a≠b → (!a)=b) _ _ eq)
    have b : attach (TwoLaps.other X) (h.drop 1) = h := by rw [attach,opposite,back]
    have a : attach X (h.drop 1) = flip h :=
      (even X _).symm.trans ((acted _ _).trans (congrArg flip b))
    right
    simpa only [a,b,true_and] using And.intro one lost

def Couple (g : W → W) := ∃ (X : W → Memory.Table) (p : W → W),
  FPPred (fun x => phase (X x) = true) ∧ p ∈ FP ∧
  ∀ x, Shores.hole (g x) (attach (X x) (p x))

theorem phase_recover {x y : W} (h : Built x y) (X : Memory.Table) (p : W)
    (matchAt : Shores.hole y (attach X p)) :
    (phase X = true ↔ x ∈ SAT3) ∧ (verifies x (false::p) ↔ x ∈ SAT3) := by
  have v := raw_pair h matchAt
  exact ⟨v.1,v.2.1⟩

/-- Only the phase and the tail are required to be readable, not
the entire infinite history. -/
theorem couple_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    Couple g ↔ P = NP := by
  constructor
  · rintro ⟨X,p,bit,_,hit⟩
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    exact bit.of_iff fun x => (phase_recover (ok x) _ _ (hit x)).1
  · intro eq
    obtain ⟨f,ff,all⟩ := Stars.find_of_eq eq
    let addr := f ∘ g
    have ha : addr ∈ FP := mem_FP_comp fp ff
    have yes (x) : Shores.hole (g x) (addr x) := all _ (original_domain (ok x)).1.2.1
    choose X phaseAt using table_at
    refine ⟨fun x => X (side (addr x)),fun x => (addr x).drop 1,?_,
      drop_mem_FP ha (UnaryFn.const 1),fun x => ?_⟩
    · exact (Shores.side_fp ha).of_iff fun x => by rw [phaseAt]
    · simp only [attach,phaseAt,strip (pos (ok x) (yes x))]
      exact yes _

/-- A concrete witness on the losing side, without its port name. -/
def Produce (g : W → W) := ∃ f ∈ FP, ∀ x, ∃ a,
    edge (g x) a (f x) ∧ ¬live (g x) (flip a)

theorem produce_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    Produce g ↔ P = NP := by
  constructor
  · rintro ⟨f,ff,loss⟩
    apply (locator_iff fp ok).1.mp
    refine ⟨_,mem_FP_comp (mem_FP_pair fp ff) Stars.owner_fp,fun x => ?_⟩
    obtain ⟨a,hit,no⟩ := loss x
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,Stars.owned hit]
    exact (neither_needs_order (ok x) _).mpr
      (Or.inr ⟨(preserves_vertices _ _).mpr hit.1,no⟩)
  · intro eq
    obtain ⟨f,ff,all⟩ := Stars.find_of_eq eq
    let a := fun x => flip (f (g x))
    have ha := mem_FP_comp (mem_FP_comp fp ff) public_flip
    have escaped (x) : escapes (g x) flip (a x) :=
      (directed (ok x) (all _ (original_domain (ok x)).1.2.1) _).1.mpr rfl
    let V : Language := {u | edge (g (pairFst u)) (a (pairFst u)) (pairSnd u)}
    have yy := mem_FP_comp pairFst_mem_FP fp
    have aa := mem_FP_comp pairFst_mem_FP ha
    have quick : V ∈ P := FPPred.mem_P ((Stars.vertex_fp yy aa).and
      (Stars.extension_fp yy aa pairSnd_mem_FP))
    obtain ⟨p,limit⟩ := Cobham.output_length_poly_of_mem_FP fp
    obtain ⟨s,fs,gives⟩ := ReturnSearch.selector eq (p+1) quick
    refine ⟨s,fs,fun x => ⟨a x,?_,(escaped x).2⟩⟩
    obtain ⟨w,hit⟩ := (escaped x).1
    have cap : w.length ≤ (pairFst (g x)).length+1 :=
      SAT.ThreeSAT.witness_length_le _ _ hit.2.1
    have yes : x ∈ polyExistsLang (p+1) V := by
      refine ⟨w,?_,by simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using hit⟩
      rw [Polynomial.eval_add,Polynomial.eval_one]
      exact cap.trans (Nat.succ_le_succ ((pairFst_length_le _).trans (limit x)))
    have good : pair x (s x) ∈ V := (gives x yes).2
    simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using good

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.sewn
#print axioms BarrierRoundTrip.Thread.phase_recover
#print axioms BarrierRoundTrip.Thread.couple_iff
#print axioms BarrierRoundTrip.Thread.produce_iff
