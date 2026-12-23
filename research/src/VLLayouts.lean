import VLPolyTable

/-! A numerical membership test for the possible faces. Count slots
and the sum of variable indices, taking special care when every slot
has already been used by a different prescribed variable. -/
namespace VerifierLift.Zeta
noncomputable section
open Complexity Complexity.SAT Finset
open Area (used)
open scoped Classical
variable {L : ℕ}

def slots (φ : CNF) := φ.flatten.map Lit.var

theorem accounting {φ : CNF} (h : φ.Is3CNF) :
    (slots φ).length = 3*φ.length ∧
    φ.encode.length = 14*φ.length + 2*(slots φ).sum := by
  induction φ with
  | nil => simp [slots]
  | cons c φ ih =>
    obtain ⟨hc,hφ⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨sz,eq⟩ := ih hφ
    rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨e,t⟩⟩⟩⟩ <;> simp at hc
    have cost := Count.cost_eq a b d
    unfold Count.cost at cost
    have c : slots ([a,b,d]::φ) = a.var :: b.var :: d.var :: slots φ := rfl
    rw [c,CNF.encode_cons,List.length_append,List.length_append,eq]
    simp only [List.length_cons,List.length_nil,List.sum_cons,sz]
    constructor <;> omega

theorem take_prescribed (s : SetN) (l : List ℕ) (h : ∀ i ∈ s, i ∈ l) :
    ∃ t : List ℕ, l.length = s.card + t.length ∧ l.sum = (∑ i ∈ s, i) + t.sum := by
  induction s using Finset.induction_on generalizing l with
  | empty => exact ⟨l,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (h i (mem_insert_self _ _))
    have smaller (j) (hj : j ∈ s) : j ∈ a++b := by
      have m := h j (mem_insert_of_mem hj)
      rw [List.mem_append,List.mem_cons] at m
      exact List.mem_append.mpr (m.elim Or.inl fun p => Or.inr
        (p.resolve_left (fun e => hi (e ▸ hj))))
    obtain ⟨t,le,sm⟩ := ih _ smaller
    rw [List.length_append] at le
    rw [List.sum_append] at sm
    refine ⟨t,?_⟩
    rw [List.length_append,List.length_cons,card_insert_of_notMem hi,
      List.sum_append,List.sum_cons,Finset.sum_insert hi]
    constructor <;> omega

theorem from_slots (c : ℕ) (l : List ℕ) (h : l.length=3*c) :
    ∃ φ : CNF, φ.Is3CNF ∧ φ.length = c ∧ slots φ = l := by
  induction c generalizing l with
  | zero =>
    have z : l=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp,rfl,z.symm⟩
  | succ c ih =>
    rcases l with _|⟨a,_|⟨b,_|⟨d,l⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at h
      <;> try omega
    obtain ⟨φ,ok,len,e⟩ := ih l (by omega)
    refine ⟨[⟨true,a⟩,⟨true,b⟩,⟨true,d⟩]::φ,CNF.is3CNF_cons.mpr ⟨rfl,ok⟩,
      by simp [len],?_⟩
    change a :: b :: d :: slots φ = _
    rw [e]

def fitsLength (L : ℕ) (s : SetN) : Prop :=
  ∃ c t : ℕ, L = 14*c + 2*t ∧ s.card ≤ 3*c ∧ (∑ i ∈ s, i) ≤ t ∧
    (s.card = 3*c → (∑ i ∈ s, i) = t)

theorem criterion (s : SetN) : s ∈ faces L ↔ fitsLength L s := by
  rw [mem_faces]
  constructor
  · rintro ⟨φ,h,rfl,sub⟩
    have includeAll (i) (hi : i ∈ s) : i ∈ slots φ :=
      List.mem_toFinset.mp (sub hi)
    obtain ⟨t,le,sm⟩ := take_prescribed s _ includeAll
    obtain ⟨len,cost⟩ := accounting h
    refine ⟨φ.length,(slots φ).sum,cost,by omega,by omega,fun eq => ?_⟩
    have z : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [z,List.sum_nil,Nat.add_zero] at sm
    exact sm.symm
  · rintro ⟨c,t,eq,room,le,no⟩
    have ssum : s.toList.sum = ∑ i ∈ s, i := by
      obtain ⟨u,a,b⟩ := take_prescribed s s.toList (fun i h => by simp [h])
      rw [length_toList] at a
      have z : u = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [z] using b
    have fill : ∃ u : List ℕ, s.card + u.length = 3*c ∧ (∑ i ∈ s, i) + u.sum = t := by
      by_cases same : s.card = 3*c
      · exact ⟨[],by simp [same,no same]⟩
      · refine ⟨(t - ∑ i ∈ s, i) :: List.replicate (3*c-s.card-1) 0,?_⟩
        simp only [List.length_cons,List.length_replicate,List.sum_cons,List.sum_replicate,
          smul_zero,add_zero]
        constructor <;> omega
    obtain ⟨u,lu,su⟩ := fill
    obtain ⟨φ,leg,n,data⟩ := from_slots c (s.toList++u) (by simp [lu])
    refine ⟨φ,leg,?_,?_⟩
    · rw [(accounting leg).2,n,data,List.sum_append,ssum,su,eq]
    · intro i hi
      apply List.mem_toFinset.mpr
      change i ∈ slots φ
      rw [data]
      simp [hi]

theorem root_card_bound {φ : CNF} (legal : φ.Is3CNF)
    (len : φ.encode.length=L) : φ.length ≤ L/14 := by
  have h := (accounting legal).2
  omega

end
end VerifierLift.Zeta
