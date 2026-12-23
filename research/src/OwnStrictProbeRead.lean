import OwnNeedleProbe

/-! Now the baseline is itself a legal input, with its own eventual
answer. It may finish arbitrarily later than the variants. Prior to
the first separating read the two actual transcripts coincide. -/
namespace CoastlineQ.Own.Needle
open Finset
open scoped Classical
noncomputable section
variable {σ Y : Type} {P : Probe σ Y} {x : Bits} {k s t : ℕ} {a b : Y}

theorem Probe.consistent (p : P.answer x s=some a) (q : P.answer x t=some b) : a=b :=
  Option.some.inj ((P.frozen p (le_max_left s t)).symm.trans (P.frozen q (le_max_right s t)))

theorem Probe.queried (m : k∈P.used x t) :
    ∃ u<t, P.answer x u=none ∧ P.ask (P.state x u)=k := by
  induction t with
  | zero => simp [Probe.used] at m
  | succ i ih =>
    rw [Probe.used] at m
    cases e : P.answer x i with
    | some y =>
      rw [e] at m
      obtain ⟨u,l,h⟩ := ih m
      exact ⟨u,l.trans (Nat.lt_succ_self _),h⟩
    | none =>
      rw [e] at m
      rcases mem_insert.mp m with eq|old
      · exact ⟨i,Nat.lt_succ_self _,e,eq.symm⟩
      obtain ⟨u,l,h⟩ := ih old
      exact ⟨u,l.trans (Nat.lt_succ_self _),h⟩

theorem Probe.pending (p : P.answer x t=none) (l : s≤t) : P.answer x s=none := by
  cases e : P.answer x s with
  | none => rfl
  | some y =>
    have z := P.frozen e l
    rw [p] at z
    contradiction

/-- At index b both computations make their first actual read at
address k. All earlier answers, not only the sets of queried
addresses, agree in order. Nothing requires the step following the
read to notice the difference immediately. -/
structure FirstRead (P : Probe σ Y) (x z : Bits) (k b : ℕ) : Prop where
  before : b<P.depth x ∧ b<P.depth z
  states : ∀ u≤b, P.state z u=P.state x u
  active : ∀ u≤b, P.answer x u=none ∧ P.answer z u=none
  history : ∀ u<b,
    P.ask (P.state z u)=P.ask (P.state x u) ∧ P.ask (P.state x u)≠k ∧
    z[P.ask (P.state z u)]?=x[P.ask (P.state x u)]?
  address : P.ask (P.state x b)=k ∧ P.ask (P.state z b)=k
  touched : k∈P.used x (b+1) ∧ k∈P.used z (b+1)
  different : z[k]?≠x[k]?

variable {D : Finset ℕ} {code : ℕ → Bits} {baseline : Bits} {loc : ℕ → ℕ}
  {i : ℕ} {target : ℕ → Y} {y : Y}

theorem mandatory (data : Family D code baseline loc) (m : i∈D)
    (center : ∃ u, P.answer baseline u=some y)
    (ans : P.answer (code i) t=some a) (diff : a≠y) :
    loc i∈P.used baseline t := by
  by_contra miss
  obtain ⟨_,late⟩ := center
  exact diff (Probe.consistent ((data.equal m miss).symm.trans ans) late)

theorem strict_reads (data : Family D code baseline loc)
    (hit : ∀ j∈D, ∃ t, P.answer (code j) t=some (target j))
    (center : ∃ t, P.answer baseline t=some y)
    (different : ∀ j∈D, target j≠y) (m : i∈D) :
    ∃ b, FirstRead P baseline (code i) (loc i) b := by
  obtain ⟨t,ans⟩ := hit i m
  have diff := different i m
  obtain ⟨u,_,e,addr⟩ := Probe.queried (mandatory data m center ans diff)
  have found : ∃ b, P.answer baseline b=none ∧ P.ask (P.state baseline b)=loc i :=
    ⟨u,e,addr⟩
  let b := Nat.find found
  have atB : P.answer baseline b=none ∧ P.ask (P.state baseline b)=loc i :=
    Nat.find_spec found
  have before (u : ℕ) (l : u≤b) : loc i∉P.used baseline u := by
    intro visit
    obtain ⟨r,s,h⟩ := Probe.queried visit
    exact Nat.find_min found (s.trans_le l) h
  have states (u : ℕ) (l : u≤b) : P.state (code i) u=P.state baseline u :=
    P.agree (fun j queried => data.off i m j (fun eq => before u l (eq ▸ queried)))
  have silent (u : ℕ) (l : u≤b) : P.answer baseline u=none ∧ P.answer (code i) u=none :=
    ⟨Probe.pending atB.1 l,(data.equal m (before u l)).trans (Probe.pending atB.1 l)⟩
  have ask : P.ask (P.state (code i) b)=loc i :=
    (congrArg P.ask (states _ le_rfl)).trans atB.2
  obtain ⟨s,base⟩ := center
  refine ⟨b,⟨⟨?_,?_⟩,states,silent,?_,⟨atB.2,ask⟩,⟨?_,?_⟩,?_⟩⟩
  · by_contra! early
    have late := P.frozen (P.exact base).2.1 early
    rw [atB.1] at late
    contradiction
  · by_contra! early
    have late := P.frozen (P.exact ans).2.1 early
    rw [(silent b le_rfl).2] at late
    contradiction
  · intro j l
    have ne : P.ask (P.state baseline j)≠loc i :=
      fun bad => Nat.find_min found l ⟨(silent j l.le).1,bad⟩
    rw [states j l.le]
    exact ⟨rfl,ne,data.off i m _ ne⟩
  · simp only [Probe.used,atB.1,atB.2,mem_insert_self]
  · simp only [Probe.used,(silent b le_rfl).2,ask,mem_insert_self]
  intro equal
  have same : P.state (code i) t=P.state baseline t := by
    apply P.agree
    intro j _
    by_cases eq : j=loc i
    · rw [eq,equal]
    exact data.off i m j eq
  exact diff (Probe.consistent ((congrArg P.out same).symm.trans ans) base)

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.mandatory
#print axioms CoastlineQ.Own.Needle.strict_reads
