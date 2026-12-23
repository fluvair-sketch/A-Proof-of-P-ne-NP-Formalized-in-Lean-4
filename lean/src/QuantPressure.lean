import QuantCost
import QuantScale

/-! A single terminal lookup survives the second quantifier
exchange. Only the underlying description is fixed. All local raw
circuits can depend on the packet and the chosen lookup. The lower
bound is conditional on unbounded NO packets having actual negative
runs, and uses the original unary bit length. -/
namespace CoastlineQ.Quant.Pressure
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Raw Scale
open scoped Classical
noncomputable section

def multiplier (D : TMDesc) := 2*factor (Stop.exits D.toTM).card
def threshold (D : TMDesc) := max 27 (450*factor (Stop.exits D.toTM).card)
theorem pos (D : TMDesc) : 0<multiplier D := by
  unfold multiplier factor;positivity

variable {P : Packet} {n : ℕ} {D : TMDesc}

theorem square (clock : P.w=2*n+3) (large : threshold P.D≤n) :
    multiplier P.D*(Native.width P.w)^2≤n^3 := by
  obtain ⟨a,b⟩ := max_le_iff.mp large
  have l : Native.width P.w≤15*n := by rw [clock];unfold Native.width;omega
  calc
    _ ≤ multiplier P.D*(15*n)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = 450*factor (Stop.exits P.D.toTM).card*(n*n) := by unfold multiplier;ring
    _ ≤ n*(n*n) := Nat.mul_le_mul_right _ b
    _ = n^3 := by ring

theorem enough (codec : Stop.Codec P) (start : Stop.safeStart P)
    (clock : P.w=2*n+3) (large : threshold P.D≤n)
    (each : ∀ i∈Stop.exits P.D.toTM, ∃ C, solves P i C ∧
      multiplier P.D*C.encode.length≤n^3) : Binary.works P n := by
  let b := n^3 / multiplier P.D
  have localAll : parts P b := by
    intro i u
    obtain ⟨C,q,c⟩ := each _ u
    exact ⟨C,q,(Nat.le_div_iff_mul_le (pos _)).mpr (by rw [Nat.mul_comm];exact c)⟩
  obtain ⟨C,v,price,accept⟩ := backward codec start localAll
  have avail : multiplier P.D*b≤n^3 := Nat.mul_div_le _ _
  have cost := square clock large
  unfold multiplier at avail cost
  rw [Nat.mul_assoc] at avail cost
  rw [Nat.mul_add] at price
  exact ⟨C,⟨v,by omega⟩,accept⟩

theorem refute (codec : Stop.Codec P) (start : Stop.safeStart P)
    (clock : P.w=2*n+3) (large : threshold P.D≤n)
    (no : ¬Binary.works P n) :
    ∃ i∈Stop.exits P.D.toTM, ∀ C, solves P i C →
      n^3<multiplier P.D*C.encode.length := by
  have t := mt (enough codec start clock large) no
  push Not at t
  exact t

variable {X : Type} {F : Family D X}
def legal (F : Family D X) :=
  ∀ x, Stop.Codec (atPacket F x) ∧ Native.Negative D (atPacket F x).w
    (F.deadline x) (F.start x)

def expensive (F : Family D X) (i : QuantOrigin.Key D.toTM) (x : X) :=
  ¬Binary.works (atPacket F x) (Scale.n F x) ∧
  (∃ C, solves (atPacket F x) i C) ∧
  ∀ C, solves (atPacket F x) i C →
    (Scale.n F x)^3<multiplier D*C.encode.length

/-- The order of the quantifiers is intentional. The chosen key is
independent of size. The lower bound covers all shared-gate circuits;
local feasibility at some price is part of the conclusion. -/
theorem fixed (ok : legal F)
    (arbitrary : frequent (Scale.n F) (fun x => ¬Binary.works (atPacket F x) (Scale.n F x))) :
    ∃ i∈Stop.exits D.toTM, frequent (Scale.n F) (expensive F i) := by
  apply pin
  intro m
  obtain ⟨x,l,no⟩ := arbitrary (max m (threshold D))
  obtain ⟨c,t⟩ := ok x
  obtain ⟨i,v,fee⟩ := refute c (start_safe t) rfl (max_le_iff.mp l).2 no
  obtain ⟨C,feasible⟩ := Raw.finite c t
  exact ⟨x,(max_le_iff.mp l).1,i,v,no,⟨C,feasible i⟩,fee⟩

def little (F : Family D X) (i : QuantOrigin.Key D.toTM) :=
  ∀ a : ℕ, ∃ m, ∀ x, m≤Scale.n F x →
    ∃ C, solves (atPacket F x) i C ∧ a*C.encode.length≤(Scale.n F x)^3

/-- No common threshold or common local cost coefficient is needed. -/
theorem collect (ok : legal F) (h : ∀ i∈Stop.exits D.toTM, little F i) :
    ∃ m, ∀ x, m≤Scale.n F x → Binary.works (atPacket F x) (Scale.n F x) := by
  by_contra! many
  obtain ⟨i,k,large⟩ := fixed ok many
  obtain ⟨m,t⟩ := h i k (multiplier D)
  obtain ⟨x,u,_,_,cost⟩ := large m
  obtain ⟨C,c,e⟩ := t x u
  exact (not_lt.mpr e) (cost C c)

theorem quadratic {i : QuantOrigin.Key D.toTM}
    (small : ∃ a m : ℕ, ∀ x, m≤Scale.n F x →
      fits (atPacket F x) i (a*(Scale.n F x)^2)) : little F i := by
  obtain ⟨a,m,t⟩ := small
  intro c
  refine ⟨max m (c*a),fun x l => ?_⟩
  obtain ⟨u,v⟩ := max_le_iff.mp l
  obtain ⟨C,h,k⟩ := t x u
  refine ⟨C,h,(Nat.mul_le_mul_left c k).trans ?_⟩
  rw [←Nat.mul_assoc,show (Scale.n F x)^3=Scale.n F x*(Scale.n F x)^2 by ring]
  exact Nat.mul_le_mul_right _ v

variable {dom body : Language} {field : List Bool → ℕ}

theorem packet (link : links F dom body field) {x : X}
    (yes : Binary.works (atPacket F x) (Scale.n F x)) :
    Original dom field body (F.packet x) := by
  obtain ⟨C,l,h⟩ := yes
  exact ⟨(link x).legal,C.encode,l.2,fun r len =>
    ((link x).row _ l.2 r len).mpr (h _ (len.trans (link x).size))⟩

theorem paid (ok : legal F) (link : links F dom body field)
    (h : ∀ i∈Stop.exits D.toTM, little F i) :
    ∃ m, ∀ x, m≤Scale.n F x → Original dom field body (F.packet x) := by
  obtain ⟨m,w⟩ := collect ok h
  exact ⟨m,fun _ l => packet link (w _ l)⟩

theorem from_crossings {q : Polynomial ℕ} {f : List Bool → List Bool}
    (rules : Cross.Rows dom body field q) (red : CorrectReduction bodyᶜ q f)
    (ok : legal F) (link : links F dom body field)
    (many : frequent (Scale.n F) (fun x => ∃ (k : ℕ) (M : TM k), Cross.allCleared M f (F.packet x))) :
    ∃ i∈Stop.exits D.toTM, frequent (Scale.n F) (expensive F i) := by
  apply fixed ok
  intro m
  obtain ⟨x,l,k,M,breaks⟩ := many m
  have arrival : Cross.arrives M f (F.packet x) := by
    intro c len
    obtain ⟨j,e,_⟩ := breaks c len
    exact ⟨j,e.1⟩
  have no := (Cross.both red arrival).2.mpr breaks
  exact ⟨x,l,fun yes => no ((Cross.original rules _).mp (packet link yes))⟩

end
end CoastlineQ.Quant.Pressure
#print axioms CoastlineQ.Quant.Pressure.fixed
#print axioms CoastlineQ.Quant.Pressure.collect
#print axioms CoastlineQ.Quant.Pressure.paid
#print axioms CoastlineQ.Quant.Pressure.from_crossings
