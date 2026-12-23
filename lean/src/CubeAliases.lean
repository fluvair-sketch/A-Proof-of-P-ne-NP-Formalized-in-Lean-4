import CubeCenter

/-! The INIT tag ignores the five header fields. This equality is on
the actual outer worker for every candidate byte string, with no
well-formedness assumption. -/
namespace KnotRoundTrip.Next.Saturation.Aliases
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open Feedback.Native
open scoped Classical
noncomputable section
variable {w n : ℕ} {x y p z : W}

def clock (p : W) := uniformShortClockWidth (rawStepPrefixWidth (pairFst p)) 2 (pairFst p) (pairSnd p)
def init (p x : W) := rawInitTagOK (clock p) 2 x
def eqRow (p x y : W) := y.length=x.length ∧ ∀ c, demand p c y ↔ demand p c x
def vary (w : ℕ) (x a : W) := [false,false] ++ a ++ x.drop (2+5*w)

theorem tag (h : rawInitTagOK w 2 x) (l : z.length=5*w) :
    rawInitTagOK w 2 (vary w x z) := by
  have len := h.1
  unfold trialBitLength at len
  constructor
  · simp only [vary,List.length_append,List.length_drop,List.length_cons,List.length_nil,
      trialBitLength]
    omega
  rfl

theorem back (l : z.length=5*w) :
    (vary w x z).drop (2+5*w)=x.drop (2+5*w) := by
  rw [vary,List.drop_left' (by simp [l];omega)]

theorem get_free (l : z.length=5*w) : ((vary w x z).drop 2).take (5*w)=z := by
  rw [vary,List.append_assoc,List.drop_left' (by simp),List.take_left' l]

theorem beyond (g : y.drop n=x.drop n) (i : ℕ) (h : n ≤ i) :
    y.drop i = x.drop i ∧ y[i]? = x[i]? := by
  have a := congrArg (List.drop (i-n)) g
  simp only [List.drop_drop,Nat.add_sub_of_le h] at a
  have k := congrArg (fun b : W => b[0]?) a
  exact ⟨a,by simpa only [List.getElem?_drop,Nat.add_zero] using k⟩

theorem pos (g : y.drop (2+5*w)=x.drop (2+5*w)) (i : ℕ) :
    let j := 2+5*w+i*(w+1)
    y[j]?=x[j]? ∧ readNatField y (j+1) w=readNatField x (j+1) w := by
  dsimp only
  exact ⟨(beyond g _ (Nat.le_add_right ..)).2,
    by rw [readNatField,readNatField,(beyond g (2+5*w+i*(w+1)+1) (by omega)).1]⟩

theorem arm (a : rawInitTagOK w 2 x) (b : rawInitTagOK w 2 y)
    (g : y.drop (2+5*w)=x.drop (2+5*w)) (c phase d l : W) :
    virtualInitArm w 2 c phase d l y=virtualInitArm w 2 c phase d l x := by
  have addr : initialAddr (k:=2) w y=initialAddr w x := by
    funext i
    simp only [initialAddr,(pos g i.val).1,(pos g i.val).2]
  have slots : virtualInitSlot w d l y=virtualInitSlot w d l x := by
    funext i
    simp only [virtualInitSlot,(pos g i).1,(pos g i).2]
  have arg : virtualInitPayload w 2 phase d l y=virtualInitPayload w 2 phase d l x := by
    rw [virtualInitPayload,virtualInitPayload,g,slots]
  have guard := (initGuard_exact w c y b.1).trans
    ((show distinctB (initialAddr (k:=2) w y)=true ↔
      distinctB (initialAddr (k:=2) w x)=true by rw [addr]).trans (initGuard_exact w c x a.1).symm)
  unfold virtualInitArm
  rw [arg,propext guard]

theorem answer (a : init p x) (b : init p y)
    (g : y.drop (2+5*clock p)=x.drop (2+5*clock p)) : eqRow p x y := by
  refine ⟨b.1.trans a.1.symm,fun c => ?_⟩
  have value : Shore.rawTest p c y=Shore.rawTest p c x := by
    simp only [Shore.rawTest,uniformCompactWorker,pairFst_pair,pairSnd_pair]
    unfold init clock at a b
    unfold virtualTrialDispatcher
    rw [ite_eq_left b,ite_eq_left a]
    exact arm a b g _ _ _ _
  unfold demand
  rw [Shore.applies,Shore.applies,value]

theorem count (w : ℕ) (x : W) :
    ((Coast.Native.words (5*w)).image (vary w x)).card=2^(5*w) := by
  apply Eq.trans _ (CoastlineQ.Own.Cylinder.card (5*w))
  apply Finset.card_image_of_injOn
  intro y u z v eq
  have l := (Coast.Native.words_iff (5*w) y).mp u
  have m := (Coast.Native.words_iff (5*w) z).mp v
  have a := congrArg (fun t : W => (t.drop 2).take (5*w)) eq
  exact (get_free (w:=w) (x:=x) (z:=y) l).symm.trans
    (a.trans (get_free (w:=w) (x:=x) (z:=z) m))

theorem group (a : init p x) :
    ∃ S : Finset W, S.card=2^(5*clock p) ∧ ∀ y∈S, eqRow p x y := by
  refine ⟨_,count (clock p) x,fun y e => ?_⟩
  obtain ⟨z,u,rfl⟩ := Finset.mem_image.mp e
  have k := (Coast.Native.words_iff (5*clock p) z).mp u
  exact answer a (tag (w:=clock p) (x:=x) (z:=z) a k)
    (back (w:=clock p) (x:=x) (z:=z) k)

end
end KnotRoundTrip.Next.Saturation.Aliases
