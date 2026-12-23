import UGate
import PNP.TriangleSimulation
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-! The gate list is independent of input values. A stage contains
exactly one wire for each (position, state). The controls belong to
the old row, and the targets to a fresh row. -/
namespace KnotRoundTrip.Next.Universal
open PNP.TriangleSimulation
namespace Layer
variable {n m : ℕ}

abbrev Index (m n : ℕ) := Fin n × Fin m
abbrev Tile (m n : ℕ) := Index m n → Bool
abbrev Pulse (m n : ℕ) := Fin n × Fin m × Fin m

def U (q : Pulse m n) : Index m (n+1) := (q.1.castSucc,q.2.1)
def V (q : Pulse m n) : Index m (n+1) := (q.1.succ,q.2.2)
def target (op : Fin m → Fin m → Fin m) (q : Pulse m n) : Index m n :=
  (q.1,op q.2.1 q.2.2)
def paint (w : Row (Fin m) n) : Tile m n := fun i => decide (w i.1=i.2)
def blank (m n : ℕ) : Tile m n := fun _ => false

def fire (op : Fin m → Fin m → Fin m) (s : Tile m (n+1)) (q : Pulse m n)
    (t : Tile m n) : Tile m n := fun i =>
  if i=target op q then t i ^^ (s (U q) && s (V q)) else t i

theorem crossing (op : Fin m → Fin m → Fin m) (s : Tile m (n+1)) (q : Pulse m n)
    (t : Tile m n) :
    let j := target op q
    (∀ k, linking k (toffoli (U q) (V q))=0) ∧
    conj (value (colors s) (toffoli (U q) (V q))) (bit (t j))=bit (fire op s q t j) ∧
    ∀ i, i≠j → fire op s q t i=t i := by
  refine ⟨charge _ _,?_,fun i ne => ite_eq_right ne⟩
  simp only [fire,ite_true,execute]

variable (op : Fin m → Fin m → Fin m)

def run (s : Tile m (n+1)) (L : List (Pulse m n)) (t : Tile m n) :=
  L.foldr (fire op s) t

theorem restore (s : Tile m (n+1)) (L : List (Pulse m n)) (t : Tile m n) :
    run op s L.reverse (run op s L t)=t := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have inv (v : Tile m n) : fire op s q (fire op s q v)=v := by
      funext i
      by_cases eq : i=target op q <;> simp [fire,eq]
    simp only [run,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,inv]
    exact ih

def source (w : Row (Fin m) (n+1)) (i : Fin n) : Pulse m n :=
  (i,w i.castSucc,w i.succ)

theorem active (w : Row (Fin m) (n+1)) (q : Pulse m n) (i : Index m n) :
    (i=target op q ∧ paint w (U q)=true ∧ paint w (V q)=true) ↔
    q=source w i.1 ∧ merge op w i.1=i.2 := by
  rcases i with ⟨i,v⟩
  rcases q with ⟨j,a,b⟩
  simp only [U,V,paint,target,source,merge,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,u,v⟩
    obtain rfl := of_decide_eq_true u
    obtain rfl := of_decide_eq_true v
    exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨⟨rfl,rfl⟩,decide_eq_true rfl,decide_eq_true rfl⟩

theorem output (w : Row (Fin m) (n+1)) (i : Index m n)
    (L : List (Pulse m n)) (good : L.Nodup) :
    run op (paint w) L (blank m n) i=true ↔
      source w i.1∈L ∧ merge op w i.1=i.2 := by
  induction L with
  | nil => simp [run,blank]
  | cons q L ih =>
    obtain ⟨free,nd⟩ := List.nodup_cons.mp good
    have prev := ih nd
    change fire op (paint w) q (run op (paint w) L (blank m n)) i=true ↔ _
    have rule := active op w q i
    by_cases h : i=target op q
    · simp only [fire,ite_eq_left h,List.mem_cons]
      by_cases z : (paint w (U q) && paint w (V q))=true
      · obtain ⟨e,m⟩ := rule.mp ⟨h,Bool.and_eq_true_iff.mp z⟩
        have low : run op (paint w) L (blank _ _) i=false :=
          Bool.eq_false_iff.mpr (fun x => free (e.symm ▸ (prev.mp x).1))
        rw [low,z];simp [e,m]
      · have no : ¬(q=source w i.1 ∧ merge op w i.1=i.2) :=
          fun x => z (Bool.and_eq_true_iff.mpr (rule.mpr x).2)
        rw [Bool.eq_false_iff.mpr z,Bool.xor_false,prev]
        grind
    · rw [fire,ite_eq_right h,prev,List.mem_cons]
      have no : ¬(q=source w i.1 ∧ merge op w i.1=i.2) := fun e => h (rule.mpr e).1
      grind

def program (m n : ℕ) : List (Pulse m n) :=
  List.finRange n ×ˢ (List.finRange m ×ˢ List.finRange m)
theorem nodup (m n : ℕ) : (program m n).Nodup :=
  (List.nodup_finRange n).product ((List.nodup_finRange m).product (List.nodup_finRange m))
theorem volume (m n : ℕ) : (program m n).length=n*(m*m) := by
  simp [program,List.length_product]

theorem computes (w : Row (Fin m) (n+1)) :
    run op (paint w) (program m n) (blank m n)=paint (merge op w) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [output op w _ _ (nodup m n)]
  exact (and_iff_right (by simp [source,program,List.mem_finRange])).trans decide_eq_true_iff.symm

end Layer
end KnotRoundTrip.Next.Universal
