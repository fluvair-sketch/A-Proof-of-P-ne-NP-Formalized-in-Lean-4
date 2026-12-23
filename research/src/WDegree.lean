import WMixed
import VOrder

/-! The top rational cube difference of the uniformly filtered gate.
Losing even the highest single degree on an always-satisfiable input
family will be the condition in GEndpoint. -/
namespace KnotRoundTrip.Next.Sign
open Complexity BarrierRoundTrip
open Stars (W)
open Shores (span)
open Thread (marks ports)
open scoped Classical
noncomputable section

def words (n : ℕ) := keySet n (fun w => w.length=n)

theorem member {u : W} {n : ℕ} : u∈words n ↔ u.length=n :=
  mem_keySet.trans ⟨And.right,fun h => ⟨h.le,h⟩⟩

def alt (n : ℕ) (f : Cube.Reading ℚ) : ℚ :=
  ∑ w∈words n, (phase w:ℚ)*f w

theorem left (w : W) : phase (false::w)= -phase w := by simp [phase,List.count_cons,pow_succ]
theorem right (w : W) : phase (true::w)=phase w := by simp [phase,List.count_cons]

theorem reduce (n : ℕ) (f : Cube.Reading ℚ) :
    alt (n+1) f=alt n (Cube.delta f) := by
  let T := fun b => (words n).image (List.cons b)
  have eq : words (n+1)=T false∪T true := by
    ext w
    rcases w with _|⟨(_|_),v⟩ <;> simp [T,member,Finset.mem_image]
  have dis : Disjoint (T false) (T true) := by
    rw [Finset.disjoint_left]
    intro u h g
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨r,_,e⟩ := Finset.mem_image.mp g
    cases e
  have inj (b : Bool) : Set.InjOn (List.cons b) (words n) := fun _ _ _ _ e => (List.cons.inj e).2
  rw [alt,eq,Finset.sum_union dis,alt]
  unfold T
  rw [Finset.sum_image (inj false),Finset.sum_image (inj true),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [left,right,Cube.delta,Int.cast_neg]
  ring

theorem top (n : ℕ) (f : Cube.Reading ℚ) :
    Cube.Low n ((n:ℤ)-1) f ↔ alt n f=0 := by
  induction n generalizing f with
  | zero =>
    have e : words 0={[]} := by ext u;simp [member]
    rw [Cube.Low,alt,e,Finset.sum_singleton]
    simp [phase]
  | succ n ih =>
    rw [Cube.Low,reduce,show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,ih]
    exact and_iff_right (fun _ => Cube.all _ _)

theorem score (x : W) (d : W → Bool) :
    alt (span x) (Cube.indicator ℚ (cut x d))=total x d := by
  have e : words (span x)=ports x := rfl
  rw [alt,e,total,marks,Finset.sum_filter,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  cases h : cut x d w <;> simp [Cube.indicator,h]

def Drops (x : W) (d : W → Bool) :=
  Cube.Low (span x) ((span x:ℤ)-1) (Cube.indicator ℚ (cut x d))
theorem drop (x : W) (d : W → Bool) : Drops x d ↔ total x d=0 := by
  rw [Drops,top,score,Int.cast_eq_zero]

theorem highest (x : W) (d : W → Bool) (ne : total x d≠0) (k : ℕ) :
    Cube.Low (span x) k (Cube.indicator ℚ (cut x d)) ↔ span x≤k := by
  constructor
  · intro small
    by_contra! bad
    exact ne ((drop x d).mp (Cube.increase small (by omega)))
  exact fun h => Cube.increase (Cube.all _ _) (by omega)
end
end KnotRoundTrip.Next.Sign
