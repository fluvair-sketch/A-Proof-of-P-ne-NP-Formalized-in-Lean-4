import SlotProgram

/-!
An equal-length family of actual Complexitylib exact 3-CNFs.
Its positive witness sets are pairwise disjoint, and one fixed FP
program (the identity on the published word) hits them all.
-/
namespace VerifierLift.Public
noncomputable section
open Complexity Complexity.SAT
open Source (Word)
open DefectTensor (Axis)
variable {n : ℕ}

def tag (b : Bool) : Clause := [⟨b,0⟩,⟨true,0⟩,⟨false,0⟩]
def force (i : ℕ) (b : Bool) : Clause := [⟨b,i⟩,⟨b,i⟩,⟨b,i⟩]
def headers (s : Axis n) : CNF := (false :: List.ofFn s).map tag
def body (s : Axis n) : CNF := List.ofFn fun i => force (14*(i.val+1)) (s i)
def formula (p : Bool) (s : Axis n) : CNF :=
  headers s ++ (body s ++ [force 0 false,force 0 (!p)])
def source (p : Bool) (s : Axis n) := (formula p s).encode

theorem legal (p : Bool) (s : Axis n) : (formula p s).Is3CNF := by
  intro c hc
  simp only [formula,headers,body,List.mem_append,List.mem_map,List.mem_ofFn,
    List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ⟨b,_,rfl⟩|⟨i,rfl⟩|rfl|rfl <;> rfl

theorem len_tags (bs : List Bool) : (CNF.encode (bs.map tag)).length = 14*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,CNF.encode_cons,List.length_append,ih,List.length_cons,
      show ((tag b).encode ++ [true,false]).length = 14 from rfl]
    omega

theorem len_body (s : Axis n) : (body s).encode.length = 42*n*n + 56*n := by
  induction n with
  | zero => simp [body]
  | succ n ih =>
    let t : Axis n := fun i => s i.castSucc
    have e : body s = body t ++ [force (14*(n+1)) (s (Fin.last n))] := by
      rw [body,List.ofFn_succ_last]
      rfl
    have last : (CNF.encode [force (14*(n+1)) (s (Fin.last n))]).length =
        14+84*(n+1) := by
      simp only [force,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
        Lit.encodeRaw_length]
      omega
    rw [e,CNF.encode_append,List.length_append,ih,last]
    ring

def size (n : ℕ) := 42*n*n + 70*n + 42

theorem length (p : Bool) (s : Axis n) : (source p s).length = size n := by
  rw [source,formula,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append,
    len_body,headers,len_tags,List.length_cons,List.length_ofFn,
    show (CNF.encode [force 0 false,force 0 (!p)]).length = 28 from rfl]
  unfold size
  omega

theorem read_tag (bs : List Bool) (tail : CNF) (i : ℕ) (h : i < bs.length) :
    Assignment.get (CNF.encode (bs.map tag ++ tail)) (14*i) = bs[i] := by
  induction bs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.map_cons,List.cons_append,CNF.encode_cons,Assignment.get,
        List.getElem?_append_right (by change 14 ≤ 14*(i+1);omega),
        show 14*(i+1) - ((tag b).encode ++ [true,false]).length = 14*i from
          (by change 14*(i+1)-14=14*i;omega),List.getElem_cons_succ]
      exact ih i (Nat.succ_lt_succ_iff.mp h)

def decode (n : ℕ) (w : Word) : Axis n :=
  fun i => Assignment.get w (14*(i.val+1))

theorem first (p : Bool) (s : Axis n) : Assignment.get (source p s) 0 = false := rfl

theorem recover (p : Bool) (s : Axis n) : decode n (source p s) = s := by
  funext i
  have h := read_tag (false :: List.ofFn s) (body s ++ [force 0 false,force 0 (!p)])
    (i.val+1) (by simp)
  change Assignment.get (CNF.encode ((false :: List.ofFn s).map tag ++ _)) _ = _
  exact h.trans (by simp)

theorem tag_ok (w : Word) (b : Bool) : Clause.eval w (tag b) = true := by
  simp only [tag,Clause.eval,List.any_cons,Lit.eval]
  cases Assignment.get w 0 <;> simp

theorem force_iff (w : Word) (i : ℕ) (b : Bool) :
    Clause.eval w (force i b) = true ↔ Assignment.get w i = b := by
  simp [force,Clause.eval,Lit.eval]

theorem eval_iff (p : Bool) (s : Axis n) (w : Word) :
    CNF.eval w (formula p s) = true ↔
    p = true ∧ Assignment.get w 0 = false ∧ decode n w = s := by
  have tags : CNF.eval w (headers s) = true := by
    rw [CNF.eval,List.all_eq_true]
    intro c hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    exact tag_ok w b
  have pins : CNF.eval w (body s) = true ↔ decode n w = s := by
    rw [CNF.eval,List.all_eq_true]
    constructor
    · intro h
      funext i
      apply (force_iff _ _ _).mp
      exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro h c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact (force_iff _ _ _).mpr (congrFun h i)
  have joint : CNF.eval w (formula p s) =
      (CNF.eval w (headers s) && (CNF.eval w (body s) &&
      CNF.eval w [force 0 false,force 0 (!p)])) := by
    simp only [CNF.eval,formula,List.all_append]
  rw [joint,tags]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true,pins,force_iff,true_and,and_true]
  cases p <;> cases Assignment.get w 0 <;> simp

theorem witness (p : Bool) (s : Axis n) (w : Word) :
    ThreeSAT.Witness (source p s) w ↔
      w.length ≤ size n + 1 ∧ p = true ∧ Assignment.get w 0 = false ∧ decode n w = s := by
  constructor
  · rintro ⟨⟨g,eq,limit,sat⟩,_⟩
    have e : formula p s = g := CNF.encode_injective eq
    subst g
    exact ⟨by rw [← length p s];exact limit,(eval_iff _ _ _).mp sat⟩
  · rintro ⟨lim,ok⟩
    refine ⟨⟨formula p s,rfl,?_,(eval_iff _ _ _).mpr ok⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal p s)⟩
    rw [← length p s] at lim
    exact lim

theorem sat (p : Bool) (s : Axis n) :
    source p s ∈ ThreeSAT.language ↔ p = true := by
  rw [ThreeSAT.mem_language_iff_witness]
  exact ⟨fun ⟨w,h⟩ => ((witness _ _ _).mp h).2.1,fun yes =>
    ⟨_,(witness p s (source p s)).mpr ⟨by rw [length];omega,yes,first p s,recover p s⟩⟩⟩

theorem uniform :
    ∃ f ∈ FP, ∀ n (s : Axis n) (p : Bool),
      (ThreeSAT.Witness (source p s) (f (source p s)) ↔ source p s ∈ ThreeSAT.language) ∧
      (∀ q ≥ 15, ∃ k, IsLeast {j | Pay (Source.allSlices (source p s)) q j} k ∧
        IsLeast {j | Pay (Source.selected f (source p s)) q j} k) := by
  refine ⟨id,id_mem_FP,fun n s p => ?_⟩
  have ok : ThreeSAT.Witness (source p s) (id (source p s)) ↔ source p s ∈ ThreeSAT.language := by
    simp [witness,length,first,recover,sat]
  refine ⟨ok,fun q hq => ⟨_,exact_price (Source.verify (source p s)) hq,?_⟩⟩
  have eq : optimum (Source.verify (source p s)) =
      optimum (fun _ : Unit => ThreeSAT.Witness (source p s) (id (source p s))) := by
    rw [Source.value,Source.selected_value,ok]
  rw [eq]
  exact exact_price _ hq

end
end VerifierLift.Public
