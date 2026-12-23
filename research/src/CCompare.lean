import CNeedle
import CRack
import Mathlib.Data.Fintype.Pigeonhole

/-! A family of probes of unbounded cardinality is permitted: given
any fixed finite menu, one formula and two one-hot prefixes suffice.
No quantified statement here selects a single instance for all menus. -/
namespace KnotRoundTrip.Next.Compare
open Complexity BarrierRoundTrip
open PNP.TriangleSimulation
open Needle (tape query pref source)
open scoped Classical
noncomputable section

def Eligible (c : Probe) :=
  0<c.degree ∧ (c.size≤2 ∨ VerifierLift.Cross.weak c ∨
    VerifierLift.Cross.absorbing c ∨ Rack c.table.op)

theorem right_blank {w : Word} {r : ℕ} (h : w.length+2≤r) : symbolAt w (↑r)=4 := by
  obtain ⟨s,rfl⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
  change symbolAt w (Int.ofNat (s+1))=4
  rw [symbolAt,List.getElem?_eq_none (by omega)]

theorem stripes (x y u v : Word) (h : x.length=y.length) (i : ℤ) :
    let at' := fun a b => symbolAt (pair a b) i
    (at' x u=at' x v ∧ at' y u=at' y v) ∨ (at' x u=at' y u ∧ at' x v=at' y v) := by
  cases i with
  | negSucc n => exact Or.inl ⟨rfl,rfl⟩
  | ofNat i =>
    cases i with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ j =>
      have equal : (delimit x).length=(delimit y).length := by rw [delimit_length,delimit_length,h]
      by_cases l : j<(delimit x).length
      · have r : j<(delimit y).length := by omega
        left
        simp only [pair,symbolAt,List.getElem?_append_left l,List.getElem?_append_left r,and_self]
      · have a : (delimit x).length≤j := le_of_not_gt l
        have b : (delimit y).length≤j := by omega
        right
        simp only [pair,symbolAt,List.getElem?_append_right a,List.getElem?_append_right b,equal,and_self]

/-- A rectangle argument on arbitrary equal-sized formula rows.
For racks only the right blank is needed to make the comparison valid. -/
theorem across (c : Probe) (pos : 0<c.degree)
    (h : VerifierLift.Cross.weak c ∨ Rack c.table.op)
    {x y u v : Word} (rows : x.length=y.length) (cols : u.length=v.length)
    (e : c.answer (pair x u)=c.answer (pair x v)) :
    c.answer (pair y u)=c.answer (pair y v) := by
  let r := radius c.degree (pair x u)
  have rv : radius c.degree (pair x v)=r := by simp [r,radius,cols]
  have ru : radius c.degree (pair y u)=r := by simp [r,radius,rows]
  have rw' : radius c.degree (pair y v)=r := by simp [r,radius,rows,cols]
  let line := fun a b => initial c.table.seed (pair a b)
  have rect (i : ℤ) :
      (line x u i=line x v i ∧ line y u i=line y v i) ∨
      (line x u i=line y u i ∧ line x v i=line y v i) := by
    rcases stripes x y u v rows i with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨congrArg c.table.seed a,congrArg c.table.seed b⟩
    · exact .inr ⟨congrArg c.table.seed a,congrArg c.table.seed b⟩
  rw [Probe.answer,Probe.answer,rv] at e
  have same : apex c.table.op r (line x u)=apex c.table.op r (line x v) := Fin.ext e
  rw [Probe.answer,Probe.answer,ru,rw']
  apply congrArg Fin.val
  rcases h with ⟨R,rule⟩ | rack
  · apply rule.transfer _ _ _ _ _ same
    apply VerifierLift.Cross.rectangle rule r (line x u) (line x v) (line y u) (line y v)
    intro i
    rcases rect i with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b];exact rule.horizontal _ _
    · rw [a,b];exact rule.vertical _ _
  · have m : (pair x u).length+2 ≤ r := VerifierLift.Binary.extent (x,u) pos
    have last (a b : Word) (l : (pair a b).length=(pair x u).length) :
        line a b r=c.table.seed 4 :=
      congrArg c.table.seed (right_blank (l ▸ m : (pair a b).length+2 ≤ r))
    apply rack.transfer r (line x u) (line x v) (line y u) (line y v) rect _ same
    rw [last x u rfl,last x v (by simp [cols]),last y u (by simp [rows]),
      last y v (by simp [rows,cols])]
    exact ⟨rfl,rfl⟩

theorem absorbed (c : Probe) (pos : 0<c.degree)
    (h : VerifierLift.Cross.absorbing c) (x y u v : Word) :
    c.answer (pair x u)=c.answer (pair y v) := by
  obtain ⟨z,⟨b,e⟩,law⟩ := h
  have value (s t : Word) : c.answer (pair s t)=z.val := by
    let r := radius c.degree (pair s t)
    have bound : (pair s t).length+2≤r := VerifierLift.Binary.extent (s,t) pos
    obtain ⟨a,l,u',hit⟩ := VerifierLift.Binary.occurs (s,t) bound b
    apply congrArg Fin.val
    apply VerifierLift.Cross.hit _ z law
    let idx : Fin (1+2*r) := ⟨(a+(r:ℤ)).toNat,by omega⟩
    have loc : -(r:ℤ)+(idx.val:ℤ)=a := by unfold idx;dsimp;omega
    refine ⟨idx,?_⟩
    change c.table.seed (symbolAt (pair s t) (-(r:ℤ)+(idx.val:ℤ)))=z
    change symbolAt (pair s t) a=b at hit
    rw [loc,hit,e]
  rw [value,value]

variable {n : ℕ}

theorem moved {c : Probe} (h : Eligible c) (o i j l : Fin n)
    (e : c.answer (tape o j)=c.answer (tape o l)) :
    c.answer (tape i j)=c.answer (tape i l) := by
  obtain ⟨d,small|w|a|r⟩ := h
  · rcases c with ⟨d',m,t⟩
    change m≤2 at small
    have nz := (t.seed 0).isLt
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
    · exact congrArg Fin.val (Subsingleton.elim (_:Fin 1) (_:Fin 1))
    · exact PairedCone.any_degree _ _ _ (Needle.binary j l) t d' d
  · exact across c d (.inl w) (x:=source o) (y:=source i) (u:=pref j) (v:=pref l)
      (by rw [Needle.length,Needle.length]) (by rw [Needle.width,Needle.width]) e
  · exact absorbed c d a _ _ _ _
  · exact across c d (.inr r) (x:=source o) (y:=source i) (u:=pref j) (v:=pref l)
      (by rw [Needle.length,Needle.length]) (by rw [Needle.width,Needle.width]) e

theorem many {J : Type} [Fintype J] (p : J → Probe) (h : ∀ a, Eligible (p a))
    (room : (∏ a, (p a).size)<n) :
    ∃ i j : Fin n, i≠j ∧ LivePairs.yes (query i i) ∧ ¬LivePairs.yes (query i j) ∧
      (∀ a, (p a).answer (tape i i)=(p a).answer (tape i j)) ∧
      (∀ b, (tape i i).count b=(tape i j).count b) ∧
      source i ∈ Control.bright := by
  let o : Fin n := ⟨0,by omega⟩
  let code := fun j : Fin n => fun a : J =>
    (⟨(p a).answer (tape o j),(apex (p a).table.op (radius (p a).degree (tape o j)) (initial (p a).table.seed (tape o j))).isLt⟩ : Fin (p a).size)
  have sz : Fintype.card (∀ a, Fin (p a).size)<Fintype.card (Fin n) := by
    simpa [Fintype.card_pi] using room
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code sz
  have t := Needle.twins i j ne
  refine ⟨i,j,ne,t.1,t.2.1,fun a => moved (h a) o i i j ?_,t.2.2.2.1,Needle.bright _⟩
  exact congrArg Fin.val (congrFun eq a)

end
end KnotRoundTrip.Next.Compare
