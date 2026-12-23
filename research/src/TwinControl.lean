import TwinMeasure
import TwinTime
import TwinRelative

/-! A complete public, middle-only control. The full family used in
the time lower bound admits the same optimal lift at every size. This
coexistence does not assume P=NP. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Thread (best candidate Built Public)
open Register (Gate origin)
open Stars (W)
open Inside (Data)
open scoped Classical
noncomputable section

variable {m : W} {g : W → W} {D : Gate} {k n : ℕ}
theorem clean (b : ∀ x, Built x (g x)) (s : ∀ x, Plain.sound x (g x) (D x))
    (yes : m∈SAT.language) (free : Plain.price (centre m) (g (centre m)) (D (centre m))=1) :
    fallback D m=0 ∧ num D m=1 := by
  let x := centre m
  have sat := (middle_sat m).mpr yes
  have all := (Plain.cheapest (b x) _).mp free
  have at0 : D x (origin x)=false :=
    all _ (Thread.allowed.mpr List.length_replicate) ((Plain.zero_live (b x)).mpr sat)
  obtain ⟨h,u,_⟩ := Thread.unique (b x)
  obtain ⟨e,no,sub⟩ := TwistWord.separate (b x) (s x) sat u
  have c := (TwistWord.exact (b x) (s x) sat Weave.OddCube.origin).2.2.1
  have l := c.trans_eq free
  have a : (TwistWord.surplus x (g x) D).card=0 := by omega
  refine ⟨?_,?_⟩
  · change (if D x (origin x) then 1 else 0)=0
    rw [at0];rfl
  change (TwistWord.positive x D).card=1
  rw [e,card_insert_of_notMem no,a]

theorem optimal_lift (b : ∀ x, Built x (g x)) (s : ∀ x, Plain.sound x (g x) (D x))
    (yes : m∈SAT.language) (free : Plain.price (centre m) (g (centre m)) (D (centre m))=1) :
    Center.observed g (joint D) m (text m false)=1 ∧ price g (joint D) m=3 ∧
    (∀ (G : Type) [Group G] (X F : G), corrected X F (joint D) m=1) ∧
    (∀ j, Reverse.backward JointLink.x0 (JointLink.Artin.lock JointLink.x0 JointLink.y0 j)
      (Center.atCenter (joint D) m) (text m true)≠1) := by
  obtain ⟨e,f⟩ := clean b s yes free
  have t := measure b s m
  rw [e,f] at t
  have q : price g (joint D) m=3 := by unfold price;omega
  have r := (numbers b (safe b s) yes).2.2
  have z : excess (joint D) m=0 := by omega
  have law : Plain.sound (text m true) (g (text m true)) (Center.atCenter (joint D) m (text m true)) :=
    safe b s _ _ (arm _ _)
  refine ⟨by omega,q,fun G inst X F => ?_,fun j => (Reverse.detect (b _) law j).1.mpr
    ((Reverse.amounts (b _) law).2.2.1.mp q.ge)⟩
  rw [reduced b (safe b s) yes,z,pow_zero,JointLink.Artin.tie];group

def control := joint Inside.rule
theorem uniform_control : Public control := public_joint Inside.public_rule
theorem guaranteed (b : ∀ x, Built x (g x)) : Center.safe g paths control :=
  safe b (fun x => Inside.safe (b x))

theorem cube (b : ∀ x, Built x (g x)) (u v : Data k) :
    let m := Inside.source u v
    Center.observed g control m (text m false)=1 ∧ price g control m=3 ∧
    (∀ (G : Type) [Group G] (X F : G), corrected X F control m=1) ∧
    (∀ j, Reverse.backward JointLink.x0 (JointLink.Artin.lock JointLink.x0 JointLink.y0 j)
      (Center.atCenter control m) (text m true)≠1) := by
  have yes : Inside.source u v∈SAT.language :=
    (SAT.mem_language_iff_witness _).mpr ⟨_,(Inside.blank u v).1⟩
  apply optimal_lift b (fun x => Inside.safe (b x)) yes
  rw [show centre (Inside.source u v)=Inside.source u v from
    direct (m:=Inside.source u v) rfl (Inside.exact3 u v)]
  exact Inside.exact u v (b _)

theorem coexist {M : TM n} {T S : ℕ → ℕ} (b : ∀ x, Built x (g x))
    (h : M.DecidesInTimeSpace (permits control) T S) (k : ℕ) :
    permits control∈P ∧
    (∀ u v : Data k, price g control (Inside.source u v)=3) ∧
    32*k^7≤Multiple.exponent M (S (Inside.span k))*T (Inside.span k) := by
  refine ⟨quick_permits uniform_control,fun u v => (cube b u v).2.1,?_⟩
  rcases alternative b (guaranteed b) h k with ⟨u,v,_,_,l⟩|r
  · exact ((by decide : ¬(7:ℕ)≤3) (l.trans_eq (cube b u v).2.1)).elim
  exact r
end
end KnotRoundTrip.Next.Twin
