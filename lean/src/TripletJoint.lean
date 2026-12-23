import TripletShare

/-! Every non-input coordinate at a live occurrence is forced.
One original assignment has exactly one extension on the relevant
coordinates. There is no residual independent mask or second copy
of the solution. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

def source (s : Data) (i : ℕ) := s (.inl i)
def expected (u : Bool) (k : Fin 5) := if k=0 ∨ k=2 then u else false
def agrees (f : ℕ → Block) (n : ℕ) (s : Data) :=
  ∀ b j, j<n → ∀ (i : Fin 3) (k : Fin 5),
    s (.inr (b,(j,i),k))=expected (source s (code f (j,i)).var) k
def joined (f : ℕ → Block) (n : ℕ) (s : Data) := branch true f n s ∧ branch false f n s
variable {s : Data}

theorem side (h : joined f n s) (b : Bool) :
    installed true f n (s ∘ attach b) ∧ installed false f n (s ∘ attach b) := by
  cases b
  · exact ⟨h.2 false,h.1 false⟩
  exact ⟨h.1 true,h.2 true⟩

theorem resolved (h : joined f n s) : agrees f n s := by
  intro b j g i k
  obtain ⟨p,q⟩ := side h b
  obtain ⟨r,u,v⟩ := close.mp ⟨p.2 j g i,q.2 j g i⟩
  have x := p.1.2 j g i
  have y := q.1.2 j g i
  change s (.inr (b,(j,i),1))=false at r
  change (s (.inr (b,(j,i),1)) ^^ s (.inr (b,(j,i),2)))=
    source s (code f (j,i)).var at x
  change (s (.inr (b,(j,i),1)) ^^ s (.inr (b,(j,i),2)))=
    s (.inr (b,(j,i),0)) at y
  rw [r,Bool.false_xor] at x y
  fin_cases k
  · exact y.symm.trans x
  · exact r
  · exact x
  · exact u
  exact v
theorem satisfies (h : joined f n s) : Tandem.common f n (source s) := by
  obtain ⟨p,_⟩ := side h false
  intro j g
  obtain ⟨i,k⟩ := p.1.1 j g rfl
  have l : s (.inr (false,(j,i),0))=source s (code f (j,i)).var := resolved h false j g i 0
  exact ⟨i,l.symm.trans k⟩

theorem build (p : Tandem.common f n (source s)) (q : agrees f n s) (d : Bool) :
    branch d f n s := by
  intro b
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j g _
    obtain ⟨i,k⟩ := p j g
    exact ⟨i,(show s (.inr (b,(j,i),0))=source s (code f (j,i)).var from
      q b j g i 0).trans k⟩
  · intro j g i
    have one : s (.inr (b,(j,i),1))=false := q b j g i 1
    have two : s (.inr (b,(j,i),2))=source s (code f (j,i)).var := q b j g i 2
    change (s (.inr (b,(j,i),1)) ^^ s (.inr (b,(j,i),2)))=_
    rw [one,two,Bool.false_xor]
    cases e : Tandem.mode d b
    · exact (show s (.inr (b,(j,i),0))=source s (code f (j,i)).var from q b j g i 0).symm
    rfl
  intro j g i
  have x : couple true (s (.inr (b,(j,i),1))) (s (.inr (b,(j,i),3)))
      (s (.inr (b,(j,i),4))) ∧
      couple false (s (.inr (b,(j,i),1))) (s (.inr (b,(j,i),3))) (s (.inr (b,(j,i),4))) :=
    close.mpr ⟨q b j g i 1,q b j g i 3,q b j g i 4⟩
  cases Tandem.mode d b
  · exact x.2
  exact x.1

theorem exact (f : ℕ → Block) (n : ℕ) (s : Data) :
    joined f n s ↔ Tandem.common f n (source s) ∧ agrees f n s :=
  ⟨fun g => ⟨satisfies g,resolved g⟩,fun ⟨p,q⟩ => ⟨build p q _,build p q _⟩⟩

def expand (f : ℕ → Block) (u : ℕ → Bool) : Data
  | .inl i => u i
  | .inr (_,i,k) => expected (u (code f i).var) k
theorem lift {u : ℕ → Bool} (h : Tandem.common f n u) : joined f n (expand f u) :=
  (exact _ _ _).mpr ⟨h,fun _ _ _ _ _ => rfl⟩

end
end KnotRoundTrip.Next.Shore.Triplet
