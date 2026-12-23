import FourthPeak

/-! The fixed original Lap price probe remains easy on the entire new hard family. A single globally sound polynomial program uses only the public threshold and a candidate computed directly from the typed middle board. It is not a full threshold solver. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Shores (side payload)
open Thread (candidate)
open BarrierRoundTrip.Positive (validPacket exhaustive pack_fp)
open BarrierRoundTrip.Positive.Lap
  (probe probe_yes missed solved ledger precision fullPrice strict_on_first)
open PNP.Replay
variable {h r : W}
def pad (n : ℕ) := true :: pair [] (List.replicate (n-3) false)
def estimate (x : W) := if ThreeSAT.Witness x [] then pad (Shores.span x) else Shores.repeated x false
def predict (z : W) :=
  if Scope.Arity.permits z [] then pad (Scope.Arity.frame z) else List.replicate (Scope.Arity.frame z) false
def send (a b : W) := if Thread.leading a b then BarrierRoundTrip.Positive.pack a b else []
def simple (r : W) := send (pairSnd r) (estimate (pairFst r))
theorem access (x : W) : predict (Scope.Arity.word x)=estimate x := by
  simp only [predict,estimate,Scope.Arity.tests,Scope.Arity.frame_size,Shores.repeated]
theorem true_word (x : W) : candidate x (estimate x) := by
  unfold estimate
  split
  next h =>
    refine ⟨?_,.inr ⟨rfl,?_⟩⟩
    · rw [pad,List.length_cons,pair_length,List.length_replicate,List.length_nil,Shores.span];omega
    exact h
  exact Thread.fallback _
theorem feasible (x : W) : ThreeSAT.Witness (input x) [] := by
  rw [input,Scope.ticket,represents,actual]
  have g : Assignment.get []=fun _ => false := by funext i;simp [Assignment.get]
  rw [g]
  exact ⟨Nat.zero_le _,⟨fun e => (Bool.false_ne_true e).elim,fun e => (Bool.false_ne_true e).elim⟩,
    fun _ _ => by simp [valid]⟩

theorem pad_fp {n : W → ℕ} (p : UnaryFn n) : (fun x => pad (n x))∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (mem_FP_pair (constFn_mem_FP []) ((p.sub (UnaryFn.const 3)).replicate_mem_FP false))
theorem estimate_fp : estimate∈FP :=
  (Scope.verify id_mem_FP (constFn_mem_FP [])).ite_mem_FP (pad_fp Shores.span_fp) (Shores.repeated_fp false)
theorem predict_fp : predict∈FP :=
  (Scope.Arity.permit_fp id_mem_FP (constFn_mem_FP [])).ite_mem_FP
    (pad_fp Scope.Arity.frame_fp) (Scope.Arity.frame_fp.replicate_mem_FP false)
theorem simple_fp : simple∈FP := by
  have g := mem_FP_comp pairFst_mem_FP estimate_fp
  have h := Thread.leading_fp pairSnd_mem_FP g
  exact h.ite_mem_FP (pack_fp pairSnd_mem_FP g) (constFn_mem_FP [])
theorem only_board (x a : W) :
    simple (pair x a)=send a (predict (Scope.Arity.word x)) := by
  rw [simple,pairFst_pair,pairSnd_pair,access]

theorem honest (x a : W) (n : simple (pair x a)≠[]) :
    exhaustive x a (simple (pair x a)) := by
  rw [only_board,access,send] at n ⊢
  split_ifs with g
  · have k := true_word x
    have t := (Thread.leading_iff _ _ g.1).mp g
    have v := (BarrierRoundTrip.Positive.packed x a (estimate x)).mpr
      ⟨g.1.trans k.1,k,t.le⟩
    exact (BarrierRoundTrip.Positive.characterized v).mpr
      (.inl (by rw [(BarrierRoundTrip.Positive.code _ _).1];exact t.ne'))
  exact (n (ite_eq_right g)).elim
theorem solves (x : W) : input x∈solved simple := by
  have u : probe (input x)<estimate (input x) := by
    apply Thread.preferred
    · rfl
    · rw [estimate,ite_eq_left (feasible x)];rfl
    rw [BarrierRoundTrip.Positive.Lap.width,Shores.span];omega
  have q := (Thread.leading_iff _ _ ((BarrierRoundTrip.Positive.Lap.width _).trans
    (true_word _).1.symm)).mpr u
  change validPacket (input x) (probe (input x)) (simple (pair (input x) (probe (input x))))
  rw [only_board,access,send,ite_eq_left q]
  exact (BarrierRoundTrip.Positive.packed _ _ _).mpr
    ⟨BarrierRoundTrip.Positive.Lap.width _,true_word _,u.le⟩
theorem settled (x : W) :
    let u := ledger simple (input x)
    let q := precision (input x)
    Accurate u q ∧ u.first.price q=fullPrice (input x) ∧ u.second.price q=0 ∧
    u.total q=fullPrice (input x) := by
  have no : input x∉missed simple :=
    fun h => ((BarrierRoundTrip.Positive.Lap.missed_iff _ _).mp h).2 (solves x)
  obtain ⟨a,_,_,_,_,e,_⟩ := BarrierRoundTrip.Positive.Lap.settle simple (input x)
  have ge := not_lt.mp (mt (strict_on_first _ _).mp no)
  refine ⟨a,?_,?_,e⟩ <;> rw [Book.total] at e <;> omega

end
end KnotRoundTrip.Next.Fourth
