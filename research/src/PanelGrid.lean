import PanelPlace

/-! An exact 3-CNF. Changing a bit changes the last family of clauses but never changes the number of symbols in the original unary encoding. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

abbrev Lamp (n m : ℕ) := Port n m
def arm (j : Lane) : Lamp n m := bit (if j=0 then 1 else if j=1 then 2 else 5)
def feed (j : Lane) : Lamp n m := bit (if j=0 then 1 else if j=1 then 2 else 7)
def flag (j : Lane) : Lamp n m := bit ⟨8+j.val,by omega⟩
def pos (w : Port n m) := Lit.pos (coord w)
def neg (w : Port n m) := Lit.negVar (coord w)
def imply (p q r : Port n m) : Clause := [neg p, neg q, pos r]
def core (n m : ℕ) : CNF :=
  [[neg (n:=n) (m:=m) (bit 2),neg (n:=n) (m:=m) (bit 3),neg (n:=n) (m:=m) (bit 3)],
   [neg (n:=n) (m:=m) (bit 2),neg (n:=n) (m:=m) (bit 4),neg (n:=n) (m:=m) (bit 4)],
   imply (n:=n) (m:=m) (bit 0) (bit 5) (bit 7),
   [pos (n:=n) (m:=m) (flag 0),pos (n:=n) (m:=m) (flag 1),pos (n:=n) (m:=m) (flag 2)]]

def lockClause (H : Sheet n) (e : Test n) : Clause :=
  let i := (atLane e 0).val
  let j := (atLane e 1).val
  let k := (atLane e 2).val
  if H e then [.negVar i,.negVar j,.negVar k] else [.negVar j,.pos j,.negVar (i+k-j)]

def each {α : Type} [Fintype α] (f : α → Clause) : CNF := Finset.univ.toList.map f
def fixed (L : Layout n m) : CNF := core n m ++
  each (fun j : Lane => imply (n:=n) (m:=m) (bit 6) (flag j) (arm j)) ++
  each (fun p : Lane × Fin m => imply (n:=n) (row p.1 p.2) (feed p.1) (via p.1 p.2)) ++
  each (fun p : Lane × Fin n =>
    imply (n:=n) (via p.1 (L p.2).1) (col p.1 (L p.2).2) (data p.2))
def formula (L : Layout n m) (H : Sheet n) : CNF := fixed L ++ each (lockClause H)

theorem typed (L : Layout n m) (H : Sheet n) : (formula L H).Is3CNF := by
  intro c h
  simp only [formula,fixed,each,core,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,or_false] at h
  rcases h with (((((rfl|rfl|rfl|rfl)|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨i,rfl⟩)
  all_goals first | rfl | simp only [lockClause]; split <;> rfl

theorem same_size (H G : Sheet n) (e : Test n) :
    (lockClause H e).encode.length=(lockClause G e).encode.length := by
  have lt : (atLane e 1).val<(atLane e 2).val :=
    (atLane e).strictMono (show (1:Lane)<2 by decide)
  simp only [lockClause]
  split_ifs <;> simp only [Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar] <;> omega
theorem length_eq (L : Layout n m) (H G : Sheet n) :
    (formula L H).encode.length=(formula L G).encode.length := by
  have e (l : List (Test n)) :
      (CNF.encode (l.map (lockClause H))).length=(CNF.encode (l.map (lockClause G))).length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,CNF.encode_cons,List.length_append,ih,same_size H G i]
  simp only [formula,each,CNF.encode_append,List.length_append,e]

theorem price (L : Layout n m) (H : Sheet n) :
    (formula L H).length=7+3*m+3*n+n.choose 3 := by
  simp only [formula,fixed,core,each,List.length_append,List.length_cons,List.length_nil,
    List.length_map,Finset.length_toList,Finset.card_univ,tests,Fintype.card_prod]
  simp only [Lane,Fintype.card_fin]

end
end KnotRoundTrip.Next.Shore.Panel
