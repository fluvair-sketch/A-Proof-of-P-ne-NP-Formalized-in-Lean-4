import ERack
import GTruth
import HiddenPhase
import RingBridge

/-! An unconditional family of opposed parents. One flag demands the
zero child, the other the one child. At an inactive parent no decision
is required. Deciding the presence of the conflict and choosing the
right child at a promised forced parent are different questions. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT LivePairs LiveFork EqualReturn SixPorts
open FixedTests ForkCover
open scoped Classical
noncomputable section
variable {x : Bits}

def parent (x : Bits) (b : Bool) := stage (some b) (x,[])
def family (x : Bits) := Set.range (parent x)
def splitAt (x : Bits) (n r : ℕ) :=
  HiddenPhase.dynamic (family x) n ∧ ¬ RingBridge.commonRing (family x) r

theorem empty_src (blank : ThreeSAT.Witness x []) : ∃ φ, Source x [] φ := by
  obtain ⟨φ,e,_,_⟩ := blank.1
  exact ⟨φ,e,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (e ▸ blank.2),Nat.succ_pos _⟩

theorem open_left (blank : ThreeSAT.Witness x []) : yes (child (x,[]) false) := by
  obtain ⟨φ,e,_,ok⟩ := blank.1
  have s : CNF.eval [false] φ=true := (CNF.eval_append_replicate_false [] 1 φ).trans ok
  exact ⟨[false],⟨⟨_,e,Nat.succ_le_succ (Nat.zero_le _),s⟩,blank.2⟩,List.prefix_rfl⟩

theorem open_right (x : Bits) : yes (child (x,[]) true) ↔ Guard.first x := by
  constructor
  · rintro ⟨w,t,h⟩
    exact ⟨w,t,((specify (p:=[]) (b:=true)).mp h).2.2⟩
  rintro ⟨w,t,h⟩
  cases w with
  | nil => contradiction
  | cons a w =>
    change a=true at h;subst a
    exact ⟨_,t,w,rfl⟩

theorem branches (blank : ThreeSAT.Witness x []) (i b : Bool) :
    yes (child (parent x i) b) ↔ b=i ∧ (i=false ∨ Guard.first x) := by
  obtain ⟨_,h⟩ := empty_src blank
  rw [parent,kids h]
  cases i <;> cases b <;> simp [permitted,open_left blank,open_right]

theorem forced (blank : ThreeSAT.Witness x []) (i b : Bool) :
    Forced (parent x i) b ↔ b=i ∧ (i=false ∨ Guard.first x) := by
  constructor
  · intro h
    exact (branches blank i b).mp ((h.2 b).mpr rfl)
  rintro ⟨rfl,active'⟩
  obtain ⟨_,h⟩ := empty_src blank
  exact ⟨nonterminal h,fun a => (branches blank _ a).trans (and_iff_left active')⟩

theorem conflict (blank : ThreeSAT.Witness x []) :
    mixed (family x) ↔ Guard.first x := by
  constructor
  · intro h
    obtain ⟨_,⟨i,rfl⟩,p⟩ := h true
    obtain ⟨e,t⟩ := (forced blank _ _).mp p
    exact t.resolve_left (fun e' => Bool.false_ne_true (e.trans e').symm)
  intro t b
  exact ⟨_,⟨b,rfl⟩,(forced blank _ _).mpr ⟨rfl,.inr t⟩⟩

theorem simultaneous (blank : ThreeSAT.Witness x []) (n : ℕ) {r : ℕ} (pos : 0<r) :
    (HiddenPhase.dynamic (family x) n ↔ Guard.first x) ∧
    (¬ RingBridge.commonRing (family x) r ↔ Guard.first x) ∧
    (splitAt x n r ↔ Guard.first x) := by
  have d := (HiddenPhase.mixed_iff (family x) n).trans (conflict blank)
  have w := (not_congr (RingBridge.common_iff (family x) pos)).trans
    ((no_common_iff _).trans (conflict blank))
  exact ⟨d,w,by rw [splitAt,d,w,and_self]⟩

theorem same_input {φ : CNF} (e : x=φ.encode) (p q : Bits) (a b : Role) :
    Physical (stage a (x,p)) (stage b (x,q)) ∧
    exposed 2 (stage a (x,p))=exposed 2 (stage b (x,q)) := by
  refine ⟨physical (u:=(x,p)) (v:=(x,q)) rfl a b,?_⟩
  exact visible (u:=flags a (limit x) p) (v:=flags b (limit x) q) (alignment e) (by rw [count,count])

theorem six (blank : ThreeSAT.Witness x []) (i j : Bool) (a b : Role) :
    let f := stage a (parent x i)
    let g := stage b (parent x j)
    Physical f g ∧ exposed 2 f=exposed 2 g := by
  obtain ⟨_,original⟩ := empty_src blank
  exact same_input (builds original.code) (parent x i).2 (parent x j).2 a b

theorem initial (blank : ThreeSAT.Witness x []) (i j : Bool) :
    Physical (parent x i) (parent x j) ∧
    exposed 2 (parent x i)=exposed 2 (parent x j) := by
  obtain ⟨_,h⟩ := empty_src blank
  exact same_input h.code [] [] (some i) (some j)

theorem read_bit (x : Bits) (b : Bool) :
    Assignment.get (parent x b).2 12=b := by
  have h := (roles (show head (some b) (limit x) [] <+: (parent x b).2 from List.prefix_rfl)).2
  cases b <;> exact h

def publicBit (z : Bits) := Assignment.get (pairSnd z) 12=true
theorem bit_fast : FPPred publicBit := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 12)

theorem known (blank : ThreeSAT.Witness x []) (q : Query) (m : q∈family x)
    (b : Bool) (h : Forced q b) : publicBit (packed q) ↔ b=true := by
  obtain ⟨i,rfl⟩ := m
  rw [publicBit,packed,pairSnd_pair,read_bit,((forced blank i b).mp h).1]

theorem hard (z : Bits) (n : ℕ) {r : ℕ} (pos : 0<r) :
    splitAt (Guard.word z) n r ↔ z∈SAT.language :=
  (simultaneous (Guard.empty z) n pos).2.2.trans (Guard.depends z)

theorem lift_fp (b : Bool) : (fun z => packed (parent (Guard.word z) b))∈FP := by
  obtain ⟨f,m,e⟩ := uniform (some b)
  exact mem_FP_of_eq (mem_FP_comp (mem_FP_pair Guard.word_fp (constFn_mem_FP [])) m)
    (fun z => (e (Guard.word z,[])).symm)

end
end KnotRoundTrip.Next.Ports
