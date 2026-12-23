import VLKnownSearch

/-!
Demanding one witness accepted by both P relations is an additional
restriction, distinct from sharing a replacement in the original book.
It produces an unconditional gap even for functions of unlimited cost.
Use distinct public tags, not duplicates of the same witness payload.
-/
namespace VerifierLift.Known
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)
open Loop (name live H Prow indicator)
open Anchor (board anchor)
variable {m : ℕ} {x y s t a w : Word}

def Shared (f : Word → Word) :=
  ∀ y a, eligible y a → A y a (f (pair y a)) ∧ B y a (f (pair y a))

theorem shared : Shared reply := answer

def border (t : Word) := true :: doubleBits (true::t)
def probe (y t : Word) (b : Bool) := anchor y (true::(t++[b]))

theorem shape (y t : Word) (b : Bool) : ∃ u, probe y t b=border t++b::b::u := by
  have tag : true::(t++[b])=(true::t)++[b] := rfl
  rw [probe,anchor,Anchor.send,Anchor.fill,tag]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [pair_cons_eq,Anchor.pack,pair_cons_eq]
  exact ⟨_,rfl⟩

theorem first_lower (y s t : Word) (b : Bool) : earlier (probe y s true)<probe y t b := by
  obtain ⟨u,h⟩ := shape y t b
  rw [h]
  unfold border earlier
  rw [doubleBits_cons,List.cons_append,List.cons_append,List.cons_append]
  exact List.cons_lt_cons_self.mpr (List.cons_lt_cons_iff.mpr (Or.inl (by decide)))

theorem before (y t : Word) : probe y t false<probe y t true := by
  obtain ⟨u,e⟩ := shape y t false
  obtain ⟨v,h⟩ := shape y t true
  rw [e,h]
  exact List.append_left_lt (List.cons_lt_cons_iff.mpr (Or.inl (by decide)))

theorem crossing (len : s.length=t.length)
    (lo : probe y t false ≤ probe y s true)
    (hi : probe y s true < probe y t true) : False := by
  obtain ⟨u,hu⟩ := shape y t false
  obtain ⟨v,hv⟩ := shape y t true
  obtain ⟨w,hw⟩ := shape y s true
  rw [hu] at lo
  rw [hv] at hi
  obtain ⟨z,eq,_⟩ := Anchor.common lo hi
  have same := List.append_inj_left (hw.symm.trans eq)
    (by simp [border,len])
  have bits : doubleBits (true::s)=doubleBits (true::t) := (List.cons.inj same).2
  have e : true::s++pairFst [] = true::t++pairFst [] :=
    (Anchor.strip (true::s) []).symm.trans
      ((congrArg pairFst (congrArg (fun u => u++([] : Word)) bits)).trans
        (Anchor.strip (true::t) []))
  have st : s=t := by simpa [pairFst] using e
  rw [← hv,st] at hi
  exact lt_irrefl _ hi

theorem allowed (x : Word) (e : t.length=m) (b : Bool) :
    eligible (board (m+2) x) (probe (board (m+2) x) t b) :=
  good (m:=m+1) (t:=t++[b]) x (by simp [e])

theorem strict (a : Word) (ha : live y a) (w : Word) (hw : live y w) :
    H y a w ↔ w<a :=
  ⟨fun h => (h.2.resolve_left ha.2).2,fun t => ⟨hw,Or.inr ⟨ha.1,t⟩⟩⟩

theorem signal (y : Word) (len : s.length=t.length) (a : live y (probe y s true))
    (good' : ∀ b, live y (probe y t b)) :
    indicator (H y (probe y s true) (probe y t false)) -
      indicator (H y (probe y s true) (probe y t true)) = if s=t then 1 else 0 := by
  simp only [indicator,strict _ a _ (good' false),strict _ a _ (good' true)]
  by_cases eq : s=t
  · subst s
    simp [before]
  have ne : probe y s true≠probe y t true := by
    intro same
    have e := Anchor.injective y (t:=true::(s++[true])) (s:=true::(t++[true]))
      (by simp [len]) same
    simp at e
    exact eq e
  have iff' : probe y t false<probe y s true ↔ probe y t true<probe y s true := by
    refine ⟨fun l => ?_,fun h => (before _ _).trans h⟩
    exact lt_of_le_of_ne (le_of_not_gt (fun h => crossing len l.le h)) (Ne.symm ne)
  simp [iff',eq]

theorem independent_common {K : Type} [Fintype K] (f : Word → Word) (common : Shared f)
    (x : Word) (t : K → Word) (size : ∀ i, (t i).length=m) (inj : Function.Injective t) :
    Fintype.card K ≤ debt f (board (m+2) x) := by
  let y := board (m+2) x
  let r := fun i => probe y (t i) true
  let w := fun i => probe y (t i) false
  have ok (i) (b) : eligible y (probe y (t i) b) := allowed _ (size i) b
  have no (i j : K) (b : Bool) :
      ¬Prow y (f (pair y (r i))) (probe y (t j) b) := by
    have le : f (pair y (r i)) ≤ earlier (r i) := (common _ _ (ok i true)).2.2.2.2
    exact fun h => not_lt_of_ge (h.2.2.trans le) (first_lower y (t i) (t j) b)
  apply Anchor.minor (restricted f y) (name y ∘ r) (name y ∘ r) (name y ∘ w)
  intro i j
  simp only [Function.comp_apply,r,w]
  rw [selected _ (ok i true) _ (ok j true).1.1.1,selected _ (ok i true) _ (ok j false).1.1.1]
  have c := signal y ((size i).trans (size j).symm) (ok i true).1 (fun b => (ok j b).1)
  simp only [inj.eq_iff] at c
  have eq (b) : indicator (Prow y (f (pair y (probe y (t i) true))) (probe y (t j) b))=0 :=
    ite_eq_right (no i j b)
  rw [eq,eq,← c]
  ring

theorem all_shared {f : Word → Word} (h : Shared f) (x : Word) (m : ℕ) :
    2^m ≤ debt f (board (m+2) x) := by
  rw [← Fintype.card_fin (2^m)]
  exact independent_common f h x (tags m) (fun _ => Nat.length_toBitsLE _ _) (distinct le_rfl)

end
end VerifierLift.Known
