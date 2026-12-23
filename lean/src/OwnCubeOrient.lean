import OwnCubeKernel
import OwnCubeRings

/-! A signed edge tested by actual native rows. Fix one sign for
each physical bit. Choose the endpoint with normalized input bit
one and the returned row with normalized output bit zero. These
are two readings of actual calls to the same procedures. -/
namespace CoastlineQ.Own.Cube.Orient
open KnotRoundTrip.Next
open Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {w : ℕ} {a d : W → W} (u : Feedback.Native.Ring w a d)
  (g : Fin w → Bool) (i : Fin u.n)

def source (bit : Bool) : Feedback.Bits (Fin w) :=
  if signAt u g i=bit then u.first i else u.second i

def destination (bit : Bool) : Feedback.Bits (Fin w) :=
  if signAt u g (i.val+1)=bit then u.first i else u.second i

def code (bit : Bool) := a (word (source u g i bit))
def check (bit : Bool) := d (a (word (destination u g i bit)))

theorem sign (bit : Bool) :
    (source u g i bit (u.steps i).1 ^^ g (u.steps i).1)=bit ∧
    (operation w a d (destination u g i bit) (u.steps (i.val+1)).1 ^^
      g (u.steps (i.val+1)).1)=bit := by
  obtain ⟨toggle,first,out,diff⟩ := u.change i
  have chooseBit (x y z goal : Bool) (neq : x≠y) :
      ((if (x ^^ z)=goal then x else y) ^^ z)=goal := by
    revert neq; cases x <;> cases y <;> cases z <;> cases goal <;> decide
  constructor
  · rw [source,signAt,←first,ite_apply]
    exact chooseBit _ _ _ _ toggle.1
  rw [destination,signAt,←out,apply_ite (operation w a d),ite_apply]
  exact chooseBit _ _ _ _ diff

theorem targets (bit : Bool) : check u g i bit∈u.failures := by
  refine Finset.mem_image.mpr ⟨_,?_,rfl⟩
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  unfold destination
  split <;> simp

theorem different : check u g i true≠check u g i false := by
  have diff := u.distinct i
  unfold check destination
  cases signAt u g (i.val+1) <;> simp [diff,Ne.symm diff]

theorem routing (left right : Bool) :
    d (code u g i left)=check u g i right ↔
      (signAt u g i=left ↔ signAt u g (i.val+1)=right) := by
  have diff := u.distinct i
  unfold code source check destination
  by_cases h : signAt u g i=left <;> by_cases k : signAt u g (i.val+1)=right <;>
    simp [h,k,diff,Ne.symm diff]

theorem switch : d (code u g i true)=check u g i false ↔ fault u g i := by
  rw [routing,fault]
  cases signAt u g i <;> cases signAt u g (i.val+1) <;> decide

theorem reverse_switch : d (code u g i false)=check u g i false ↔ ¬fault u g i := by
  rw [routing,fault]
  cases signAt u g i <;> cases signAt u g (i.val+1) <;> decide

variable {p : W} {S : List W} {A R : W → W}

def Strong (p : W) (S : List W) (a d : W → W) :=
  ∀ v : W, v.length=Shore.width p →
    agrees p (a v) (v::S) ∧ Fault p (a v) (d (a v)) ∧ d (a v)∈forcedSet p ∧
    d (a v)∉(v::S).toFinset

theorem strong (valid : p∈Shore.dom) (no : p∉Shore.Q) (fav : Prefers A)
    (audit : Crossing.contest R) (typed : widthOK p S)
    (avail : S.toFinset.card+1<(forcedSet p).card) :
    Strong p S (offer A p S) (defend R p) := by
  intro v size
  have extend : widthOK p (v::S) := by
    intro z m
    rcases List.mem_cons.mp m with rfl|l
    · exact size
    exact typed _ l
  apply respond valid no fav audit extend
  rw [List.toFinset_cons]
  exact fun h => avail.not_ge ((Finset.card_le_card h).trans (Finset.card_insert_le _ _))

variable (u : Feedback.Native.Ring (Shore.width p) a d) (g : Fin (Shore.width p) → Bool)
  (i : Fin u.n)

theorem pair (good : Strong p S a d) (bit : Bool) :
    agrees p (code u g i bit) S ∧ Fault p (code u g i bit) (d (code u g i bit)) := by
  obtain ⟨valid,miss,_⟩ := good (word (source u g i bit)) (nbits _)
  exact ⟨⟨valid.1,fun _ h => valid.2 _ (List.mem_cons_of_mem _ h)⟩,miss⟩

theorem actual (good : Strong p S a d) (bit : Bool) :
    check u g i bit∈forcedSet p ∧ check u g i bit∉S := by
  obtain ⟨_,_,m,out⟩ := good (word (destination u g i bit)) (nbits _)
  exact ⟨m,fun h => out (List.mem_toFinset.mpr (List.mem_cons_of_mem _ h))⟩

theorem crossing (good : Strong p S a d) :
    (¬demand p (code u g i true) (check u g i false) ↔ fault u g i) ∧
    (¬demand p (code u g i false) (check u g i false) ↔ ¬fault u g i) := by
  have len := (member.mp (actual u g i good false).1).1
  have h (bit : Bool) := (pair u g i good bit).2.2.2 (check u g i false) len
  exact ⟨(h true).trans (eq_comm.trans (switch u g i)),
    (h false).trans (eq_comm.trans (reverse_switch u g i))⟩

end
end CoastlineQ.Own.Cube.Orient
#print axioms CoastlineQ.Own.Cube.Orient.sign
#print axioms CoastlineQ.Own.Cube.Orient.crossing
