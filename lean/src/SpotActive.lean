import SpotSegment

/-! There is a high solution precisely if both the named data are
satisfiable and the base accepts zero. Then every high solution lies
over zero, and the low lift of the same point is a genuine solution. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex trim zero)
open NameSwap (pivot pivot_spec)
open TapeCuts (skip)
open scoped Classical
noncomputable section

variable {s : Bool} {z : W} {a b : TotalAssignment}

def on (z : W) := data z∈SAT.language ∧ vertex (expand z) zero

theorem large (s : Bool) (z : W) : 2<width (form s z) :=
  (spacer z).trans ((Nat.le_add_right _ _).trans (room s z))

theorem clean (z : W) (b : TotalAssignment) : write z b 2=false := ite_eq_left (spacer z)

theorem lit (p : vertex (form s z) a) (h : a 2=true) :
    project z a=zero ∧ on z := by
  have v := (semantics s z a).mp p.2
  have t := v.2 h
  have y := ((NameSwap.evaluated _ _ _ _).mp v.1).2.1
  exact ⟨t,(NameSwap.wired _).mp ⟨skip 2 a,y,h⟩,t ▸ shown p⟩

theorem entire (s : Bool) (z : W) :
    (∃ a, vertex (form s z) a ∧ a 2=true) ↔ on z := by
  refine ⟨fun ⟨_,p,q⟩ => (lit p q).2,?_⟩
  rintro ⟨e,h⟩
  obtain ⟨β,b,c⟩ := (NameSwap.wired _).mpr e
  let u := NameSwap.glue s (data z) β zero
  have val : CNF.evalTotal u (main s z)=true := (NameSwap.join _ _ _ _ _).mpr ⟨b,h.2⟩
  have w : project z u=zero := by
    rw [project,cut,show skip (NameSwap.off (data z)) u=zero from NameSwap.rest _ _ _ _]
    funext i;simp [trim,zero]
  have v : CNF.evalTotal u (form s z)=true := (semantics _ _ _).mpr ⟨val,fun _ => w⟩
  have high : u 2=true := by
    have q : 2<NameSwap.off (data z) := spacer z
    simp [u,NameSwap.glue,q,c]
  exact ⟨_,Chambers.full v,(ite_eq_left (large s z)).trans high⟩

theorem constant (p : vertex (form s z) a) (q : vertex (form s z) b)
    (e : Chambers.near a b) : a 2=b 2 := by
  obtain ⟨j,m⟩ := e
  by_cases l : 2=j
  · subst j
    have f := ((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp p.2).1).1.2
    have g := ((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp q.2).1).1.2
    rw [←f,←g]
    cases s
    · exact m 1 (by decide)
    exact m 0 (by decide)
  exact m 2 l

theorem panel_on (x : W) : on (NameSwap.panel x) ↔ x∈SAT.language := by
  rw [on,data,NameSwap.entire,and_iff_left
    (show vertex (expand (NameSwap.panel x)) zero from ⟨fun _ _ => rfl,NameSwap.blank x⟩)]

theorem positive (s : Bool) (x : W) :
    ThreeSAT.Witness (rightBoard (NameSwap.panel x)) [] ∧
    ThreeSAT.Witness (emit s (NameSwap.panel x)) [] := by
  let z := NameSwap.panel x
  have b : CNF.evalTotal zero (expand z)=true := NameSwap.blank x
  have h := (crossed s z zero).mpr b
  have t : write z zero=zero := by funext i;simp [write,zero]
  rw [t] at h
  exact ⟨⟨⟨_,rfl,Nat.zero_le _,b⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (valid _)⟩,
    ⟨⟨_,rfl,Nat.zero_le _,h⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (shape _ _)⟩⟩

end
end KnotRoundTrip.Next.Spot
