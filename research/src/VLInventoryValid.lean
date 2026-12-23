import VLInventoryRatio

/-! A dense subfamily on legal SAT formulas only. At level two the
first bit of every even prefix is invisible. All 7^m choices of the
remaining clauses are true on the same family of satisfying prefixes.
No malformed source word is counted in this bound. -/
namespace VerifierLift.Inventory.Genuine
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open LivePairs (Query yes view)
variable {m L k : ℕ}

def pos : Lit := ⟨true,0⟩
def neg : Lit := ⟨false,0⟩
def clause : Fin 7 → Clause
  | 0 => [pos,neg,neg]
  | 1 => [neg,pos,neg]
  | 2 => [neg,neg,pos]
  | 3 => [pos,pos,neg]
  | 4 => [pos,neg,pos]
  | 5 => [neg,pos,pos]
  | _ => [pos,pos,pos]

theorem distinct : Function.Injective clause := by
  exact (by decide : ∀ i j : Fin 7, clause i=clause j → i=j)

theorem width (i : Fin 7) : (clause i).length=3 ∧ (clause i).encode.length=12 := by
  fin_cases i <;> decide

theorem ok (t : Word) (i : Fin 7) : Clause.eval (true::t) (clause i)=true := by
  fin_cases i <;> rfl

abbrev Pattern (m : ℕ) := Fin m → Fin 7
abbrev Tail (m : ℕ) := Fin (14*m+13) → Bool

def formula (g : Pattern m) : CNF := [pos,pos,pos] :: List.ofFn (clause ∘ g)
def word (g : Pattern m) := (formula g).encode
def addr (b : Bool) (s : Tail m) := b::List.ofFn s
def point (b : Bool) (g : Pattern m) (s : Tail m) : Query := (word g,addr b s)

theorem size (g : Pattern m) : (word g).length=14*m+14 := by
  have aux (r : ℕ) (f : Pattern r) : (CNF.encode (List.ofFn (clause ∘ f))).length=14*r := by
    induction r with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,CNF.encode_cons,List.length_append,List.length_append]
      change (clause (f 0)).encode.length + 2 +
        (CNF.encode (List.ofFn (clause ∘ fun i : Fin n => f i.succ))).length  = 14*(n+1)
      rw [(width _).2,ih]
      omega
  rw [word,formula,CNF.encode_cons,List.length_append,List.length_append,aux]
  have p : (Clause.encode [pos,pos,pos]).length=12 := by decide
  simp only [p,List.length_cons,List.length_nil]
  omega

theorem legal_shape (g : Pattern m) : (formula g).Is3CNF := by
  intro c h
  rcases List.mem_cons.mp h with rfl|b
  · rfl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b
  exact (width _).1

theorem prefix_length (b : Bool) (s : Tail m) : (addr b s).length=14*m+14 := by
  rw [addr,List.length_cons,List.length_ofFn]

theorem accepts (g : Pattern m) (s : Tail m) :
    ThreeSAT.Witness (word g) (addr true s) := by
  refine ⟨⟨_,rfl,by rw [prefix_length,size];omega,?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal_shape g)⟩
  rw [formula,CNF.eval_cons,Bool.and_eq_true]
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact ok _ _

theorem true_answer (g : Pattern m) (s : Tail m) : yes (point true g s) :=
  ⟨_,accepts g s,List.prefix_rfl⟩

theorem false_answer (g : Pattern m) (s : Tail m) : ¬yes (point false g s) := by
  rintro ⟨w,⟨⟨φ,e,_,sat⟩,_⟩,z,rfl⟩
  have h : formula g=φ := CNF.encode_injective e
  subst φ
  rw [formula,CNF.eval_cons,Bool.and_eq_true] at sat
  exact Bool.false_ne_true sat.1

theorem same (g : Pattern m) (s : Tail m) :
    view 2 (point false g s)=view 2 (point true g s) := by
  apply PairedCone.same
  change PairedCone.Alternate (addr false s) (addr true s)
  refine ⟨by rw [prefix_length,prefix_length],by rw [prefix_length];omega,?_⟩
  intro i hi
  cases i
  · omega
  · rfl

theorem injective : Function.Injective
    (fun u : Pattern m × Tail m => point false u.1 u.2) := by
  rintro ⟨g,s⟩ ⟨h,t⟩ eq
  have e : word g=word h := congrArg Prod.fst eq
  have v : addr false s=addr false t := congrArg Prod.snd eq
  have c := (List.cons.inj (show formula g=formula h from CNF.encode_injective e)).2
  have d := List.ofFn_injective c
  exact Prod.ext (funext fun i => distinct (congrFun d i))
    (List.ofFn_injective (List.cons.inj v).2)

theorem many (le : 14*m+14≤L) (lo : k≤2) :
    7^m*2^(14*m+13) ≤ defect k L := by
  let f := fun u : Pattern m × Tail m => point false u.1 u.2
  have sub : Finset.univ.image f ⊆ missed k L := by
    rintro z hz
    obtain ⟨⟨g,s⟩,_,rfl⟩ := Finset.mem_image.mp hz
    have mem (b : Bool) : point b g s∈domain L := by
      simp only [point,member,size,prefix_length]
      exact ⟨le,le⟩
    exact wrong.mpr ⟨mem _,false_answer g s,point true g s,on.mpr ⟨mem _,true_answer _ _⟩,
      LivePairs.lower lo (same g s)⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective,Finset.card_univ] at h
  simpa [Pattern,Tail,defect] using h

end
end VerifierLift.Inventory.Genuine
