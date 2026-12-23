import FlagSimplex
import MeshBase

/-! A horizontal test compiled into the exceptional fiber.
Each directed exclusion inspects at most one data bit, never a
pair or a comparison. A mismatch opens a cone at its own group.
Equality leaves the distinguished vertex isolated. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section

abbrev Data := ℕ → Bool
def group (i : ℕ) := (i-1)/4
def slot (i : ℕ) := (i-1)%4
def tip (i : ℕ) := i≠0 ∧ slot i<2
def colour (i : ℕ) := decide (slot i=1)
def remote (i j : ℕ) := i≠0 ∧ j≠0 ∧ group i≠group j
def bar (u v : Data) (i j : ℕ) : Bool :=
  if i=j ∨ remote i j ∨ (tip i ∧ tip j) then false
  else if tip i then decide (u (group i)≠colour i)
  else if tip j then decide (v (group j)=colour j)
  else true
def graph (m : ℕ) (u v : Data) : Graph :=
  ⟨4*m+1,by omega,bar u v,fun i => by simp [bar]⟩
def same (m : ℕ) (u v : Data) := ∀ k < m, u k=v k
def cone (G : Graph) (i : ℕ) :=
  i<G.size ∧ ∀ j, G.exclude i j=false ∧ G.exclude j i=false
def isolated (G : Graph) :=
  ∀ j, j<G.size → j≠0 → G.exclude 0 j=true ∨ G.exclude j 0=true
def pos (i : ℕ) (b : Bool) := 4*i+1+if b then 1 else 0
variable {m i j k : ℕ} {u v : Data} {G : Graph}

theorem separate (i j : ℕ) :
    (∀ u v a b : Data, u (group i)=a (group i) → bar u v i j=bar a b i j) ∨
    (∀ u v a b : Data, v (group j)=b (group j) → bar u v i j=bar a b i j) := by
  by_cases e : tip i
  · exact .inl fun u v a b t => by simp [bar,e,t]
  exact .inr fun u v a b t => by simp [bar,e,t]

theorem position (h : k < m) (b : Bool) : pos k b<(graph m u v).size ∧
    tip (pos k b) ∧ colour (pos k b)=b ∧ group (pos k b)=k := by
  change pos k b<4*m+1 ∧ _
  cases b <;> simp [tip,slot,colour,pos,group] <;> omega

theorem apex (h : tip i) (a : u (group i)=colour i) (b : v (group i)≠colour i) (j : ℕ) :
    bar u v i j=false ∧ bar u v j i=false := by
  by_cases e : tip j
  · simp [bar,e,h]
  simp [bar,e,h,a,b]

theorem opened (p : ¬same m u v) : ∃ i, cone (graph m u v) i := by
  unfold same at p
  push Not at p
  obtain ⟨i,t,n⟩ := p
  obtain ⟨k,f,a,b⟩ := position (u:=u) (v:=v) t (u i)
  exact ⟨_,k,apex f (by rw [a,b]) (by rw [a,b];exact Ne.symm n)⟩

theorem blocked (p : same m u v) : isolated (graph m u v) := by
  intro j h t
  change j<4*m+1 at h
  have a := p (group j) (by unfold group;omega)
  change bar u v 0 j=true ∨ bar u v j 0=true
  have k : ¬tip 0 := fun q => q.1 rfl
  by_cases q : tip j
  · simp [bar,remote,k,t,t.symm,q,a]
    exact Classical.em _
  simp [bar,remote,k,t,t.symm,q]

end
end KnotRoundTrip.Next.Fence
