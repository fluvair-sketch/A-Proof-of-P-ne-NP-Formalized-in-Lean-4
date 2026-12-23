import TicketVolume

/-! A source of bit length n depends only on the first floor(n/2)
assignment bits. This estimate uses the actual doubled unary format.
It includes the empty formula and syntactically invalid words. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

def core (x : W) := x.length/2
def extra (x : W) := x.length+1-core x

theorem bounds (x : W) :
    core x+extra x=x.length+1 ∧ core x<extra x := by unfold extra core;omega

theorem clause (c : Clause) : 2*c.maxVar≤c.encode.length := by
  induction c with
  | nil => simp
  | cons l c ih =>
    simp only [Clause.maxVar_cons,Clause.encode_cons,List.length_append,List.length_cons,
      List.length_nil,doubleBits_length,Lit.encodeRaw_length]
    omega

theorem enough (φ : CNF) : φ=[] ∨ φ.maxVar<core φ.encode := by
  unfold core
  induction φ with
  | nil => exact Or.inl rfl
  | cons c t ih =>
    have l := clause c
    have e : 2*CNF.maxVar t≤(CNF.encode t).length := by
      rcases ih with rfl|m
      · simp
      omega
    right
    simp only [CNF.maxVar_cons,CNF.encode_cons,List.length_append,List.length_cons,List.length_nil]
    omega

theorem truncate (v : W) (φ : CNF) :
    CNF.eval (v.take (core φ.encode)) φ=CNF.eval v φ := by
  rcases enough φ with rfl|p
  · rfl
  exact CNF.eval_take _ _ _ p

theorem extension (x v : W) (p : v.length≤x.length+1) :
    ThreeSAT.Witness x v ↔ ThreeSAT.Witness x (v.take (core x)) := by
  constructor
  · rintro ⟨⟨φ,rfl,_,e⟩,s⟩
    exact ⟨⟨φ,rfl,by rw [List.length_take];omega,(truncate v φ).trans e⟩,s⟩
  rintro ⟨⟨φ,rfl,_,e⟩,s⟩
  exact ⟨⟨φ,rfl,p,(truncate v φ).symm.trans e⟩,s⟩

theorem split_width (x : W) (j : ℕ) (p : j≤extra x) :
    count x (core x+j) = count x (core x)*2^j := by
  rw [count,count,← Expo.size,← card_product]
  apply card_bij (fun w _ => (w.take (core x),w.drop (core x)))
  · intro w m
    obtain ⟨l,v⟩ := at_width.mp m
    have := (bounds x).1
    exact mem_product.mpr ⟨at_width.mpr ⟨by rw [List.length_take];omega,
      (extension x w (by omega)).mp v⟩,Expo.mem.mpr (by rw [List.length_drop];omega)⟩
  · intro w _ t _ eq
    have h := congrArg (fun z : W×W => z.1++z.2) eq
    simpa only [List.take_append_drop] using h
  · rintro ⟨w,u⟩ h
    obtain ⟨f,m⟩ := mem_product.mp h
    obtain ⟨l,v⟩ := at_width.mp f
    have n := Expo.mem.mp m
    have t : (w++u).length=core x+j := by rw [List.length_append,l,n]
    have a : (w++u).take (core x)=w := by rw [←l,List.take_left]
    have b : (w++u).drop (core x)=u := by rw [←l,List.drop_left]
    have := (bounds x).1
    exact ⟨w++u,at_width.mpr ⟨t,(extension _ _ (by omega)).mpr (a.symm ▸ v)⟩,
      Prod.ext a b⟩

def assignments (x : W) := count x (core x)
theorem cap (x : W) : assignments x≤2^(core x) := by
  rw [assignments,count,← Expo.size]
  exact card_le_card (filter_subset _ _)

end
end KnotRoundTrip.Next.Tickets
