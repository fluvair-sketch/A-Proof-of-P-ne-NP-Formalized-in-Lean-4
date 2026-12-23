import FillingLocal

/-! Four base corners and two possible fillings per corner suffice.
The two axes may agree, or one may equal the deleted coordinate.
No encoding of a real parameter or test over an infinite space
is needed. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

def patch (i k : ℕ) (a b : TotalAssignment) (u v : Bool) : TotalAssignment :=
  fun n => if (n=i ∧ u=true) ∨ (n=k ∧ v=true) then b n else a n
def tests (φ : CNF) (j i k : ℕ) (a b : TotalAssignment) :=
  let P := fun u v d => available φ j (patch i k a b u v) d
  (P false false false ∧ ¬P false false true) ∧
  (P true true true ∧ ¬P true true false) ∧
  ∀ u v, ∃ d, P u v d

theorem agree (h : ∀ n, n≠j → a n=b n) (φ : CNF) (d : Bool) :
    available φ j a d ↔ available φ j b d := by
  have e : put j d a=put j d b := by
    funext i;by_cases u : i=j
    · subst i;rw [bit,bit]
    rw [off _ _ u,off _ _ u,h i u]
  rw [available,available,e]

theorem first (i k : ℕ) (a b : TotalAssignment) : patch i k a b false false=a := by
  funext n;simp [patch]
theorem last (h : thin j i k a b) :
    ∀ n, n≠j → patch i k a b true true n=b n := by
  intro n g;rw [patch];split
  · rfl
  rename_i l
  exact h _ g (fun e => l (.inl ⟨e,rfl⟩)) (fun e => l (.inr ⟨e,rfl⟩))

theorem check (h : thin j i k a b) (t : oppositeAt φ j a b) : tests φ j i k a b := by
  dsimp only [tests]
  rw [first,agree (last h) _ true,agree (last h) _ false]
  refine ⟨t.1,t.2.1,fun _ _ => t.2.2 _ ?_⟩
  intro n _
  rw [patch]
  split
  · exact .inr rfl
  exact .inl rfl

theorem match_all (h : between j a (patch i k a b true true) c) :
    ∃ u v, ∀ n, n≠j → c n=patch i k a b u v n := by
  refine ⟨decide (c i=b i),decide (c k=b k),fun n l => ?_⟩
  have p := h n l
  rw [patch] at p
  rw [patch]
  split
  · rename_i e
    rcases e with ⟨rfl,m⟩|⟨rfl,m⟩ <;> exact of_decide_eq_true m
  rename_i m
  rcases p with q|q
  · exact q
  split at q
  · rename_i g
    rcases g with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (m (.inl ⟨rfl,decide_eq_true q⟩)).elim
    exact (m (.inr ⟨rfl,decide_eq_true q⟩)).elim
  exact q

theorem sufficient (t : tests φ j i k a b) : differs φ j := by
  dsimp only [tests] at t
  rw [first] at t
  refine ⟨_,missing (a:=a) (b:=patch i k a b true true) ⟨t.1,t.2.1,fun c h => ?_⟩⟩
  obtain ⟨u,v,r⟩ := match_all h
  obtain ⟨d,w⟩ := t.2.2 u v
  exact ⟨d,(agree r _ _).mpr w⟩

theorem faces (h : φ.Is3CNF) :
    differs φ j ↔ ∃ a b i k, i<width φ ∧ k<width φ ∧ tests φ j i k a b := by
  constructor
  · intro d
    obtain ⟨a,b,i,k,l,m,u,t⟩ := (small h).mp d
    exact ⟨_,_,_,_,l,m,check u t⟩
  rintro ⟨_,_,_,_,_,_,t⟩
  exact sufficient t

theorem subface (t : absent φ j p) (h : φ.Is3CNF) :
    ∃ q i k, absent φ j q ∧ Offset.sameFace p q ∧
       (∀ n, n≠j → n ≠ i → n≠k → q n=0 ∨ q n=1) ∧
       (∃ n, n≠j ∧ q n=1/2) := by
  obtain ⟨a,b,i,k,_,_,x,y,e,v⟩ := localize h t
  refine ⟨_,i,k,missing v,fun n => ?_,fun n l g u => ?_,?_⟩
  · by_cases l : n=j
    · subst n;rw [t.1.2.1];norm_num
    constructor
    · intro f;rw [span,ite_eq_right l,(x _).1 f,(y _).1 f,ite_eq_left rfl,draw,(x _).1 f];rfl
    intro f;rw [span,ite_eq_right l,(x _).2 f,(y _).2 f,ite_eq_left rfl,draw,(x _).2 f];rfl
  · rw [span,ite_eq_right l,ite_eq_left (e n l g u),draw];split <;> simp
  obtain ⟨n,d,r⟩ := difference v
  exact ⟨n,d,by rw [span,ite_eq_right d,ite_eq_right r]⟩
end
end KnotRoundTrip.Next.Filling
