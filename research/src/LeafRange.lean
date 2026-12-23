import LeafResolve

/-! A polynomial recognizer for real positive whole-compression
inputs of nontrivial width. The last row must exclude at least
one truth value. This condition prevents a stripped free suffix
from being reintroduced as a hidden input channel. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def rowEnd (z : W) := ∃ b, ¬observed z (N z-1) b
def canonical (z : W) :=
  z=print (col false z) (col true z) ∧ (col true z).length=N z ∧
  clean z ∧ 6≤N z ∧ rowEnd z
theorem origin (h : clean z) (i : ℕ) (b : Bool) :
    supported (hull z) i b ↔ (i<N z → observed z i b) := by
  rw [hull,semantic (Overall.typed _)]
  constructor
  · rintro ⟨a,t,rfl⟩
    exact (rows _ _).mp t i
  intro e
  let a := Function.update (Overall.best z) i b
  refine ⟨a,(rows _ _).mpr ?_,Function.update_self _ _ _⟩
  intro j k
  by_cases l : j=i
  · subst j;rw [show a i=b from Function.update_self _ _ _];exact e k
  rw [show a j = Overall.best z j from Function.update_of_ne l _ _]
  exact highest h j k

theorem freeze (h : clean z) (r : rowEnd z) : count (hull z)=N z := by
  have p := (hull_truth _).mpr h
  apply le_antisymm (least p (fun _ q b => (origin h _ _).mpr fun l => (not_lt_of_ge q l).elim))
  obtain ⟨b,t⟩ := r
  by_contra! v
  exact t ((origin h _ b).mp (invisible p (N z-1) (by omega) _) (by omega))

theorem one_column (h : clean z) (r : rowEnd z) (e : (col d z).length=N z) :
    column d (hull z)=col d z := by
  have v := freeze h r
  refine List.ext_getElem ((shape _ _).trans (v.trans e.symm)) ?_
  intro j a b
  have k : j<N z := b.trans_eq e
  have f := read (hull z) d (k.trans_eq v.symm)
  have p : supported (hull z) j d ↔ Assignment.get (col d z) j=false :=
    (origin h _ d).trans (imp_iff_right k)
  rw [p] at f
  have r0 : (column d (hull z))[j]=decide ((col d z)[j]≠false) := by
    simpa only [Assignment.get,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
      Option.getD_some,Ne] using f
  exact r0.trans (by cases (col d z)[j] <;> rfl)

theorem restored (h : canonical z) : compress (hull z)=z := by
  obtain ⟨p,q,e,_,r⟩ := h
  rw [compress,one_column (d:=false) e r rfl,one_column (d:=true) e r q,p.symm]

theorem canonical_iff (z : W) : canonical z ↔ z∈Row.legal ∧ 6≤N z := by
  refine ⟨fun h => ⟨⟨_,restored h⟩,h.2.2.2.1⟩,?_⟩
  rintro ⟨⟨x,rfl⟩,l⟩
  have n : 6≤count x := by rwa [scale] at l
  have p : x∈ThreeSAT.language := by
    by_contra t
    rw [count,dite_eq_right t] at n;omega
  refine ⟨by rw [parsed,parsed];rfl,by rw [parsed,shape,scale],(viable _).mpr p,l,?_⟩
  rw [rowEnd,scale]
  by_contra! h
  have q := least (j:=count x-1) p (by
    intro j t b
    by_cases u : count x≤j
    · exact invisible p j u b
    have a : j=count x-1 := by omega
    subst j
    exact (entry _ _ b (by omega)).mp (h b))
  omega
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
