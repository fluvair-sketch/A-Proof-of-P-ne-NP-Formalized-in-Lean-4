import VPrice

/-! Exact tradeoff on a fixed input. The optimal construction uses a
prefix of the actual maximum. It provides no uniform way of finding it.
On the other hand, the already constructed uniform Peak predictor
does reach the maximal possible degree on infinitely many genuine inputs. -/
namespace KnotRoundTrip.Next.Cube
open BarrierRoundTrip
open Thread (Built ports marks allowed Public)
open Plain (price sound)
open Shores (span hole)
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n : ℕ} {x y u : W}

def test (p : W) (w : W) := decide (p <+: w)

theorem empty (K : Type) [Field K] : indicator K (test [])=(fun _ => 1) := by
  funext w
  simp [indicator,test]

theorem section_bit (K : Type) [Field K] (b c : Bool) (p : W) :
    atBit (indicator K (test (b::p))) c =
      if b=c then indicator K (test p) else fun _ => 0 := by
  funext w
  by_cases h : b=c <;> simp [h,atBit,indicator,test]

theorem degree_prefix (K : Type) [Field K] (p : W) (n : ℕ) :
    Low n p.length (indicator K (test p)) := by
  induction p generalizing n with
  | nil => rw [empty];exact constant _ _
  | cons b p ih =>
    cases n with
    | zero => exact Or.inl (by positivity)
    | succ n =>
      rw [Low,List.length_cons]
      constructor
      · intro c;rw [section_bit];split
        · exact increase (ih n) (by omega)
        exact zero _ _
      · change Low n _ (fun w => atBit (indicator K (test (b::p))) true w -
          atBit (indicator K (test (b::p))) false w)
        rw [section_bit,section_bit,show ((p.length+1:ℕ):ℤ)-1=p.length by omega]
        apply subtract <;> split <;> first | exact ih _ | exact zero _ _

theorem cube_size (K : Type) [Field K] (n : ℕ) :
    (support n (fun _ => (1:K))).card=2^n := by
  induction n with
  | zero =>
    have e : support 0 (fun _ => (1:K))={[]} := by ext a;simp [member]
    rw [e,Finset.card_singleton,pow_zero]
  | succ n ih =>
    rw [count,pow_succ,Nat.mul_two]
    exact congrArg₂ Nat.add ih ih

theorem pref_size (K : Type) [Field K] (p : W) (h : p.length≤n) :
    (support n (indicator K (test p))).card=2^(n-p.length) := by
  have z (m : ℕ) : (support m (fun _ => (0:K))).card=0 := by
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    simp [member]
  induction p generalizing n with
  | nil => rw [empty,List.length_nil,Nat.sub_zero,cube_size]
  | cons b p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [count,section_bit,section_bit,List.length_cons,Nat.succ_sub_succ_eq_sub]
      rw [List.length_cons] at h
      cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,z,
        Nat.zero_add,Nat.add_zero,ih (n:=n) (by omega)]

theorem sharp (K : Type) [Field K] (b : Built x y) (p : hole y u)
    (k : ℕ) (lim : k≤span x) :
    let d := test (u.take k)
    sound x y d ∧ Low (span x) k (indicator K d) ∧
    price x y d+1=2^(span x-k+1) := by
  have width := (b.2.1 _).mp p.1
  have len : (u.take k).length=k := by rw [List.length_take,width,min_eq_left lim]
  have g : sound x y (test (u.take k)) := by
    intro a mem no
    by_contra bad
    have e := (Thread.singleton b p a).mp ⟨(b.2.1 _).mpr (allowed.mp mem),bad⟩
    subst a
    exact Bool.false_ne_true (no.symm.trans (decide_eq_true (List.take_prefix k u)))
  have h := degree_prefix K (u.take k) (span x)
  rw [len] at h
  refine ⟨g,h,?_⟩
  have eq : marks x (test (u.take k))=support (span x) (indicator K (test (u.take k))) := by
    ext a;simp [marks,member,allowed,indicator]
  rw [← marked_count b g,eq,pref_size K _ (by omega),len,pow_succ']

theorem fp_full (K : Type) [Field K] :
    ∃ d, Public d ∧ (∀ x y, Built x y → sound x y (d x)) ∧
      ∀ n (i : Fin n) y, Built (Peak.source i) y →
        price (Peak.source i) y (d (Peak.source i))=1 ∧
        ∀ k : ℕ, Low (span (Peak.source i)) k (indicator K (d (Peak.source i))) ↔
          span (Peak.source i)≤k := by
  exact ⟨Peak.refusal,Peak.public_gate,fun _ _ b => Peak.globally b,
    fun _ i _ b => ⟨Peak.one i b,minimum_order K b (Peak.globally b) (Peak.one i b)⟩⟩

end
end KnotRoundTrip.Next.Cube
