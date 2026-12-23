import OwnCubeBundleChoose
import OwnCubeInspect

/-! A trail has a row list and the serialized witnesses in the
same order, newest first. Both lists are real inputs and are
charged. A successful update only adds one item to each list. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

structure Trail where
  tests : List W
  archive : W

namespace Trail
variable {p : W} {F H : W → W} {a : Trail} {n : ℕ} {T : Finset W}

def start : Trail := ⟨[],[]⟩
def word (a : Trail) (p : W) := session p a.tests a.archive
def code (a : Trail) (p : W) (F : W → W) := F (a.word p)
def issue (a : Trail) (p : W) (F H : W → W) := H (pair (a.word p) (a.code p F))
def push (a : Trail) (p c r : W) : Trail :=
  ⟨r::a.tests,pad p c++a.archive⟩
def update (a : Trail) (p : W) (F H : W → W) :=
  if agrees p (a.code p F) a.tests then a.push p (a.code p F) (a.issue p F H) else a
def log (F H : W → W) (p : W) : ℕ → Trail
  | 0 => start
  | n+1 => (log F H p n).update p F H
def tick (F H : W → W) (w : W) :=
  let u := pairFst w
  let c := F w
  let r := H (pair w c)
  if pair u c∈Feedback.Native.body then pair (addRow u r) (pad (page u) c++pairSnd w) else w

structure Valid (p : W) (a : Trail) : Prop where
  typed : widthOK p a.tests
  distinct : a.tests.Nodup
  size : a.archive.length=stride p*a.tests.length
  cert : certificate (pack p a.tests) a.archive

theorem Valid.coherent (v : Valid p a) :
    ∃ T, Core p T ∧ AllAt p a.tests a.archive T := (frozen v.typed).mp v.cert

theorem Valid.extends (v : Valid p a) : Extend p a.tests := by
  obtain ⟨T,core,inside⟩ := v.coherent
  exact ⟨T,core,inside.sub⟩

theorem init (valid : p∈Shore.dom) (no : p∉Shore.Q) : Valid p start := by
  obtain ⟨T,g⟩ := core_exists valid no
  have ok : widthOK p start.tests := by simp [start,widthOK]
  exact ⟨ok,List.nodup_nil,by simp [start],(frozen ok).mpr
    ⟨T,g,fun _ m => (Nat.not_lt_zero _ m).elim⟩⟩

def Running (a : Trail) (p : W) := ¬Core p a.tests.toFinset

theorem Valid.reply (v : Valid p a) (works : Prints H F) (live : a.Running p) :
    let c := a.code p F
    let r := a.issue p F H
    agrees p c a.tests ∧ Continue p a.tests a.archive c r ∧
    ¬demand p c r ∧ r∉a.tests := by
  obtain ⟨h,g⟩ := works p _ _ v.typed v.cert (v.extends.open_iff.mpr live)
  obtain ⟨_,_,alone,_⟩ := (tied v.typed).mp g
  have bad := (alone.2.2 _ alone.1).mpr rfl
  exact ⟨h,g,bad,fun m => bad (h.2 _ m)⟩

theorem Valid.halt (v : Valid p a) (dead : Core p a.tests.toFinset) (F H : W → W) :
    a.update p F H=a :=
  ite_eq_right (fun yes => v.extends.open_iff.mp ⟨_,yes⟩ dead)

theorem Valid.grow (v : Valid p a) (works : Prints H F) (live : a.Running p) :
    a.update p F H=a.push p (a.code p F) (a.issue p F H) :=
  ite_eq_left (v.reply works live).1

theorem Valid.advance (v : Valid p a) (works : Prints H F) : Valid p (a.update p F H) := by
  by_cases live : a.Running p
  · obtain ⟨pass,plus,_,fresh⟩ := v.reply works live
    rw [v.grow works live]
    refine ⟨?_,List.nodup_cons.mpr ⟨fresh,v.distinct⟩,?_,plus.2.2⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|l
      · exact plus.1
      exact v.typed _ l
    simp only [push,List.length_append,padded pass.1,v.size,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _
  rw [v.halt (not_not.mp live)]
  exact v

theorem price (v : Valid p a) :
    (a.word p).length=4*p.length+10+
      (2*(Shore.width p+2)+(2*p.length^3+2))*a.tests.length := by
  rw [word,session,pair_length,Inspect.size v.typed,v.size,stride]
  ring

theorem procedure (fast : F∈FP) (quick : H∈FP) : tick F H∈FP := by
  have ok : FPPred (fun z => z∈Feedback.Native.body) :=
    exists_decisionFn_of_mem_P Feedback.Native.cheap
  have body := ok.comp (mem_FP_pair pairFst_mem_FP fast)
  have r := mem_FP_comp (mem_FP_pair id_mem_FP fast) quick
  have u := addRow_fp pairFst_mem_FP r
  have b := Cobham.appendFn_mem_FP (pad_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) fast)
    pairSnd_mem_FP
  exact body.ite_mem_FP (mem_FP_pair u b) id_mem_FP

theorem execution (v : Valid p a) (F H : W → W) :
    tick F H (a.word p)=(a.update p F H).word p := by
  have fst : pairFst (a.word p)=pack p a.tests := pairFst_pair _ _
  have snd : pairSnd (a.word p)=a.archive := pairSnd_pair _ _
  by_cases good : agrees p (a.code p F) a.tests
  · have grow : a.update p F H=a.push p (a.code p F) (a.issue p F H) := ite_eq_left good
    have yes : pair (pack p a.tests) (F (a.word p))∈Feedback.Native.body :=
      (Feedback.Native.check v.typed).mpr good
    rw [grow]
    simp only [tick,fst,snd,page_pack,updated,ite_eq_left yes]
    rfl
  have halt : a.update p F H=a := ite_eq_right good
  have miss : pair (pack p a.tests) (F (a.word p))∉Feedback.Native.body :=
    mt (Feedback.Native.check v.typed).mp good
  rw [halt]
  simp only [tick,fst,ite_eq_right miss]

end Trail
end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.Valid.advance
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.price
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.procedure
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.execution
