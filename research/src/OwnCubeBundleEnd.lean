import OwnCubeBundleTrail

/-! The terminal core is selected by the actual run. Not even
the auxiliary witnesses are re-optimized at the end. The horizon
is the first blocked list, not the size of the word universe. -/
namespace CoastlineQ.Own.Cube.Bundle.Trail
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p : W} {H F : W → W} {n t : ℕ} {T : Finset W} {a : Trail}

theorem backward (v : Valid p a) (works : Prints H F)
    (after : AllAt p (a.update p F H).tests (a.update p F H).archive T) :
    AllAt p a.tests a.archive T := by
  by_cases live : a.Running p
  · rw [v.grow works live] at after
    exact ((extend_table (v.reply works live).1.1).mp after).2
  rw [v.halt (not_not.mp live)] at after
  exact after

theorem states (works : Prints H F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (n : ℕ) : Valid p (log F H p n) ∧ Position p n (log F H p n).tests := by
  induction n with
  | zero =>
    have v := init valid no
    exact ⟨v,v.extends,v.distinct,le_rfl,fun _ => rfl⟩
  | succ n ih =>
    let a := log F H p n
    have v := ih.1
    have w := v.advance works
    refine ⟨w,w.extends,w.distinct,?_,?_⟩
    · change (a.update p F H).tests.length≤n+1
      by_cases live : a.Running p
      · rw [v.grow works live]
        exact Nat.succ_le_succ ih.2.size
      rw [v.halt (not_not.mp live)]
      exact ih.2.size.trans (Nat.le_succ _)
    change ¬Core p (a.update p F H).tests.toFinset → (a.update p F H).tests.length=n+1
    by_cases live : a.Running p
    · rw [v.grow works live]
      exact fun _ => congrArg Nat.succ (ih.2.active live)
    have final := not_not.mp live
    rw [v.halt final]
    exact fun absent => (absent final).elim

theorem earlier (works : Prints H F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (less : t≤n) (past : AllAt p (log F H p n).tests (log F H p n).archive T) :
    AllAt p (log F H p t).tests (log F H p t).archive T := by
  induction n,less using Nat.le_induction with
  | base => exact past
  | succ n _ ih => exact ih (backward (states works valid no n).1 works past)

theorem eventually (works : Prints H F) (valid : p∈Shore.dom) (no : p∉Shore.Q) :
    ∃ n, Core p (log F H p n).tests.toFinset := by
  let N := 2^Shore.width p+1
  have pos := (states works valid no N).2
  refine ⟨N,?_⟩
  by_contra live
  have cap := pos.cap
  rw [pos.active live] at cap
  exact Nat.not_succ_le_self _ cap

def answer (F H : W → W) (p : W) (t : ℕ) := (log F H p t).code p F
def failure (F H : W → W) (p : W) (t : ℕ) := (log F H p t).issue p F H

structure Final (F H : W → W) (p : W) (n : ℕ) (T : Finset W) : Prop where
  core : Core p T
  stop : (log F H p n).tests.toFinset=T
  time : T.card=n
  cap : n≤2^Shore.width p
  size : (word (log F H p n) p).length=4*p.length+10+(2*(Shore.width p+2)+(2*p.length^3+2))*n
  keep : AllAt p (log F H p n).tests (log F H p n).archive T
  prefixAt : ∀ t≤n, Valid p (log F H p t) ∧ (log F H p t).tests.length=t ∧
    AllAt p (log F H p t).tests (log F H p t).archive T
  rows : ∀ t<n, let a := log F H p t
    a.Running p ∧ Alone p T (answer F H p t) (failure F H p t) ∧
      failure F H p t∉a.tests ∧
      log F H p (t+1)=a.push p (answer F H p t) (failure F H p t) ∧
      tick F H (a.word p)=(log F H p (t+1)).word p

set_option maxHeartbeats 900000 in
theorem finish (works : Prints H F) (valid : p∈Shore.dom) (no : p∉Shore.Q) :
    ∃ n T, Final F H p n T := by
  have existsEnd := eventually works valid no
  let n := Nat.find existsEnd
  let a := log F H p n
  have prior (t : ℕ) (lt : t<n) : (log F H p t).Running p := Nat.find_min existsEnd lt
  have state := states works valid no n
  have core : Core p a.tests.toFinset := Nat.find_spec existsEnd
  have size : a.tests.length=n := by
    cases en : n with
    | zero => simp [a,en,log,start]
    | succ t =>
      have l : t<n := by omega
      have v := states works valid no t
      unfold a
      rw [en,log,v.1.grow works (prior t l)]
      exact congrArg Nat.succ (v.2.active (prior t l))
  obtain ⟨T,h,kept⟩ := state.1.coherent
  have id : a.tests.toFinset=T := antichain core h kept.sub
  have cnt : T.card=n := by rw [←id,List.toFinset_card_of_nodup state.1.distinct,size]
  have cost := price state.1
  rw [show (log F H p n).tests.length=n from size] at cost
  refine ⟨n,T,⟨h,id,cnt,size.symm.trans_le state.2.cap,cost,kept,?_,?_⟩⟩
  · intro t le
    have v := states works valid no t
    refine ⟨v.1,?_,earlier works valid no le kept⟩
    rcases le.eq_or_lt with rfl|lt
    · exact size
    exact v.2.active (prior _ lt)
  intro t less
  have v := (states works valid no t).1
  have live := prior t less
  have hit := v.reply works live
  have after := earlier works valid no (show t+1≤n from less) kept
  rw [log,v.grow works live] at after
  exact ⟨live,((extend_table hit.1.1).mp after).1,hit.2.2.2,v.grow works live,
    execution v F H⟩

end
end CoastlineQ.Own.Cube.Bundle.Trail
#print axioms CoastlineQ.Own.Cube.Bundle.Trail.finish
