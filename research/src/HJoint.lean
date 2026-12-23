import HAdapt
import EFixed

/-! One infinite answer sequence for two opposed live parents on
one formula. Each query has its own one actual witness, independent
of all phases, policies and seeds. These are hypotheses about access,
not a restriction on a uniform program that receives the full bits. -/
namespace KnotRoundTrip.Next.Switch
open PNP LivePairs LiveFork ForkCover DoubleRail OpenRail RingPlay
open scoped Classical
noncomputable section

def Both (q : Query) (b : Bool) (w : PrefixLanguage.Word) (u : Schedule) (n : ℕ) :=
  Follow.Ext (child q b) w ∧
  HiddenPhase.history q n (half (route u) n b) ∧
  Boundary.total (half (route u) n b) (2*n+2)=b ∧
  realizes u n b ∧
  ∀ s, RingBridge.supported q (n+1) (wire (mask u) s (n+1) b) (rung (mask u) s)

theorem using_one {q : Query} {b : Bool} {w : PrefixLanguage.Word}
    (ok : Follow.Ext (child q b) w) (u : Schedule) (n : ℕ) : Both q b w u n := by
  have v := DoubleRail.valid (route u) n b
  refine ⟨ok,HiddenPhase.realize (q:=q) (b:=b) ⟨w,ok⟩ _ _,
    ?_,replay u n b,fun s => ⟨b,w,ok,RingPlay.valid _ _ _ (Nat.succ_pos _) _⟩⟩
  have e := Boundary.reads _ _ (n+1) (by rw [Nat.mul_succ];exact v.1) v.2
  rwa [Nat.mul_succ] at e

def collision (S : Set Query) :=
  (∀ b, ∃ q∈S, Forced q b ∧ ∃ w, ∀ A n, Both q b w (play A) n) ∧
  (∀ n, ¬HiddenPhase.joint S n) ∧
  (∀ r, 0<r → ¬RingBridge.commonRing S r)

theorem reduction (S : Set Query) : collision S ↔ mixed S := by
  constructor
  · intro h
    exact fun b => by
      obtain ⟨q,m,f,_⟩ := h.1 b
      exact ⟨q,m,f⟩
  intro h
  refine ⟨?_,fun n => by rw [HiddenPhase.exact,no_common_iff];exact h,
    fun r pos => by rw [RingBridge.common_iff _ pos,no_common_iff];exact h⟩
  intro b
  obtain ⟨q,m,f⟩ := h b
  obtain ⟨w,c⟩ := (f.2 b).mpr rfl
  exact ⟨q,m,f,w,fun A n => using_one c (play A) n⟩

def pairSet (u v : Query) := ({u,v} : Set Query)
theorem opposed {u v : Query} (l : Forced u false) (r : Forced v true) :
    collision (pairSet u v) := by
  apply (reduction _).mpr
  intro b
  cases b
  · exact ⟨u,by simp [pairSet],l⟩
  exact ⟨v,by simp [pairSet],r⟩

theorem sat (z : Ports.Bits) :
    collision (Ports.family (Guard.word z)) ↔ z∈Complexity.SAT.language :=
  (reduction _).trans ((Ports.conflict (Guard.empty z)).trans (Guard.depends z))

theorem direction {q : Query} {b : Bool} (h : Forced q b) (A : Policy) :
    ∃ w, ∀ n, Both q b w (play A) n := by
  obtain ⟨w,c⟩ := (h.2 b).mpr rfl
  exact ⟨w,fun n => using_one c _ _⟩

end
end KnotRoundTrip.Next.Switch
