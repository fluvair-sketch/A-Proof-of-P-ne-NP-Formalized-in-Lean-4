import KnotFiber
import LapClosure

/-! A true unbounded P control with NO advice. The upper envelope is
not the all-one address: that address decodes a payload one bit too
long. The word chosen below is the largest permitted by the genuine
bound, using the actual pairFst decoder on noncanonical inputs. -/
namespace KnotRoundTrip.Control
open Complexity Complexity.SAT BarrierRoundTrip
open Positive Positive.Lap
open Stars (W)
open Shores (payload span)
open scoped Classical
noncomputable section

def tail (k : ℕ) : W := List.replicate (2*k) true ++ [true,false,true]
def cap (x : W) : W := true :: tail (x.length+1)

theorem successor (k : ℕ) : tail (k+1) = true::true::tail k := by
  unfold tail
  rw [show 2*(k+1)=2*k+1+1 by omega,List.replicate_succ,List.replicate_succ]
  rfl

theorem decode (k : ℕ) : pairFst (tail k) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [successor,pairFst,ih,List.replicate_succ]

theorem greatest (k : ℕ) (z : W) (len : z.length=2*k+3)
    (fits : (pairFst z).length≤k) : z≤tail k := by
  induction k generalizing z with
  | zero =>
    rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,u⟩⟩⟩⟩ <;> simp at len
    exact (by decide : ∀ a b c : Bool, (pairFst [a,b,c]).length≤0 → [a,b,c]≤tail 0) a b c fits
  | succ k ih =>
    rw [successor]
    rcases z with _|⟨a,_|⟨b,u⟩⟩
    · simp at len
    · simp at len
    cases a
    · exact le_of_lt (List.Lex.rel (by decide : false<true))
    cases b
    · exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))
    rw [pairFst,List.length_cons] at fits
    simp only [List.length_cons] at len
    have v := ih u (by omega) (by omega)
    rcases v.eq_or_lt with e|lt
    · rw [e]
    exact le_of_lt (List.Lex.cons (List.Lex.cons lt))

theorem properties (x : W) :
    (cap x).length=span x ∧ Shores.side (cap x)=true ∧
      payload (cap x)=List.replicate (x.length+1) true := by
  refine ⟨?_,rfl,decode _⟩
  simp [cap,tail,span];omega

theorem limit {x a : W} (h : Thread.candidate x a) : a≤cap x := by
  rcases h with ⟨len,rfl|⟨one,ok⟩⟩
  · exact (Thread.preferred (Shores.repeated_side _ _) (properties x).2.1
      (by rw [len,span];omega)).le
  have bound := ThreeSAT.witness_length_le _ _ ok
  cases a with
  | nil => simp [span] at len
  | cons a z =>
    change a=true at one
    subst a
    change (pairFst z).length ≤ _ at bound
    rw [List.length_cons,span] at len
    have t := greatest (x.length+1) z (by omega) bound
    rcases t.eq_or_lt with e|lt
    · rw [e];exact le_rfl
    exact (show true::z < cap x from List.Lex.cons lt).le

def bright : Language := {x | Thread.candidate x (cap x)}
theorem bright_iff (x : W) :
    x∈bright ↔ ThreeSAT.Witness x (List.replicate (x.length+1) true) := by
  have ne : cap x ≠ Shores.repeated x false := by
    intro h
    have c := (properties x).2.1
    rw [h,Shores.repeated_side] at c;contradiction
  simp [bright,Thread.candidate,Thread.verifies,(properties x).1,(properties x).2.1,
    (properties x).2.2,ne]

theorem cap_fp : cap ∈ FP := by
  have t := ((UnaryFn.const 2).mul
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))).replicate_mem_FP true
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (Cobham.appendFn_mem_FP t (constFn_mem_FP [true,false,true]))

theorem bright_P : bright∈P := FPPred.mem_P (Thread.candidate_fp id_mem_FP cap_fp)
theorem win {x : W} (h : x∈bright) : Thread.best x (cap x) := ⟨h,fun _ u => limit u⟩

def clause : Clause := [⟨true,0⟩,⟨true,0⟩,⟨true,0⟩]
def exampleCNF (n : ℕ) : CNF := List.replicate n clause

theorem examples (n : ℕ) :
    (exampleCNF n).encode ∈ bright ∧ (exampleCNF n).encode.length=14*n := by
  have aux (k : ℕ) : (exampleCNF k).Is3CNF ∧
      (∀ z, CNF.eval (true::z) (exampleCNF k)=true) ∧
      (exampleCNF k).encode.length=14*k := by
    induction k with
    | zero => exact ⟨by simp [exampleCNF,CNF.Is3CNF],fun _ => rfl,rfl⟩
    | succ k ih =>
      rw [show exampleCNF (k+1)=clause::exampleCNF k from List.replicate_succ]
      refine ⟨CNF.is3CNF_cons.mpr ⟨rfl,ih.1⟩,fun z => ?_,?_⟩
      · rw [CNF.eval_cons,ih.2.1 z];rfl
      · rw [CNF.encode_cons,List.length_append,List.length_append,ih.2.2]
        change 12+2+14*k=14*(k+1)
        omega
  refine ⟨(bright_iff _).mpr ⟨⟨exampleCNF n,rfl,by simp,?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (aux n).1⟩,(aux n).2.2⟩
  rw [List.replicate_succ]
  exact (aux n).2.1 _

def restriction : Language := {z | pairFst z ∈ bright ∧ yes (pairFst z) (pairSnd z)}

theorem restriction_P : restriction ∈ P := by
  have c := (Thread.candidate_fp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP cap_fp))
  have v := valid_fp pairFst_mem_FP pairSnd_mem_FP
    (pack_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP cap_fp))
  apply FPPred.mem_P
  apply (c.and v).of_iff
  intro z
  refine and_congr_right (fun h => ?_)
  rw [packed]
  exact ⟨fun b => ⟨_,b⟩,fun hit => (packed _ _ _).mp (all_by_max (win h) hit).1⟩

theorem program :
    restriction∈P ∧ restriction∈NP ∧ RunsOn (fun x => x∈bright) (answerWith cap) ∧
    ∃ u∈FP, (∀ x, compiled x (u x)) ∧ ∀ x∈bright,
      let h := cap x
      let w := answerWith cap (pair x h)
      let book := ledger (answerWith cap) x
      Thread.best x h ∧ exhaustive x h w ∧
      parity (u x) h true=true ∧ parity (u x) h false=false ∧
      (∀ I : Together.Interval,
        I.alarm=I.stopwatch ∧
        Fiber.withErrors (sent h w) 1 I (FiberBalance.slot (-1) (FiberBalance.lane true)) ∧
        ¬markedLaw (sent h w) 1 I.alarm I.stopwatch) ∧
      book.first.price (precision x)=fullPrice x ∧ book.second.price (precision x)=0 ∧
      book.total (precision x)=fullPrice x := by
  have ok : Correct (fun x => x∈bright) (answerWith cap) := on_set fun _ h => win h
  obtain ⟨u,fp,b⟩ := Positive.build
  refine ⟨restriction_P,P_subset_NP restriction_P,timed (answer_fp cap_fp) ok,
    u,fp,b,fun x hx => ?_⟩
  have t := win hx
  have v := ok.2 x hx _ (Positive.terminal t).1
  have k := unpaired (b x) t
  have no : x ∉ missed (answerWith cap) := by
    rintro m
    obtain ⟨sat,fail⟩ := (missed_iff _ _).mp m
    exact fail (ok.2 x hx _ ((probe_yes _).mpr sat)).1
  have ge := not_lt.mp (mt (strict_on_first _ _).mp no)
  have price := (settle (answerWith cap) x).2.2.2.2.2.1
  refine ⟨t,v,k.2.1,k.2.2.1,fun I => ?_,?_,?_,price⟩
  · exact ⟨I.totals,(Fiber.clean_return t v.1 I).1,sent_law t v.1 _ I⟩
  · rw [PNP.Replay.Book.total] at price;omega
  · rw [PNP.Replay.Book.total] at price;omega

end
end KnotRoundTrip.Control
