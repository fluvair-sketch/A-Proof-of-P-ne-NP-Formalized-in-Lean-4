import CubeWireMatch

/-! Read one actual negation flag from the serialized word.
Everything preceding and following it has a length determined without
knowing the address. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k n s i : ℕ} {x y : W} {a : Bool}

def bytes (C : RawCircuit) := C.flatMap RawGate.encode

theorem byte (g : RawGate) : g.encode.length=g.input₀+g.input₁+5 := by
  simp only [RawGate.encode,NatCode.encode,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

theorem count (s i : ℕ) (y : W) :
    (bytes (chain s i y)).length = y.length*(s+i+y.length+4) := by
  induction y generalizing s i with
  | nil => simp [bytes,chain]
  | cons a y ih =>
    rw [chain,List.length_cons]
    change ((gate s i a).encode++bytes (chain (s+1) (i+1) y)).length=_
    rw [List.length_append,ih,byte]
    unfold gate
    dsimp only
    ring

def tail (s i l k : ℕ) := (l-k)*(s+i+l+k+4)

theorem pick (u v : W) (s i : ℕ) (h : y[k]?=some a) :
    let z := u++bytes (chain s i y)++v
    z[z.length-(v.length+tail s i y.length k)+2]?=some (!a) := by
  induction k generalizing u s i y with
  | zero =>
    cases y with
    | nil => contradiction
    | cons b y =>
      have e : b=a := Option.some.inj h
      subst b
      dsimp only
      have size : (u++bytes (chain s i (a::y))++v).length -
          (v.length+tail s i (a::y).length 0) = u.length := by
        rw [List.length_append,List.length_append,count,tail,Nat.sub_zero,Nat.add_zero]
        omega
      rw [size,chain]
      change (u++((gate s i a).encode++bytes (chain (s+1) (i+1) y))++v)[u.length+2]?=_
      rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      rfl
  | succ k ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      rw [List.getElem?_cons_succ] at h
      have p := ih (u++(gate s i b).encode) (s+1) (i+1) h
      have eq : tail s i (b::y).length (k+1)=tail (s+1) (i+1) y.length k := by
        simp only [tail,List.length_cons,Nat.succ_sub_succ_eq_sub]
        congr 1
        omega
      dsimp only
      rw [eq,chain]
      simpa only [bytes,List.flatMap_cons,List.append_assoc] using p

def digits (c : W) := ((Finset.range c.length).filter fun i =>
  c.take (i+1) = List.replicate (i+1) true).card

theorem from_header (n : ℕ) (v : W) :
    digits (NatCode.encode n ++ v)=n := by
  let x := NatCode.encode n++v
  have total : n<x.length := by simp [x,NatCode.encode]
  have delim : x[n]?=some false := by
    simp only [x,NatCode.encode,List.append_assoc,List.getElem?_append_right
      (show (List.replicate n true).length≤n by simp),List.length_replicate,Nat.sub_self]
    rfl
  have preEqual (k : ℕ) : x.take (k+1)=List.replicate (k+1) true ↔ k<n := by
    constructor
    · intro h
      by_contra! g
      have a := congrArg (fun u : W => u[n]?) h
      simp [List.getElem?_take,show n<k+1 by omega,delim] at a
    intro k'
    rw [show x=List.replicate n true ++ ([false]++v) by simp [x,NatCode.encode],
      List.take_append_of_le_length (by simpa using k'),List.take_replicate,Nat.min_eq_left k']
  change ((Finset.range x.length).filter fun i =>
    x.take (i+1)=List.replicate (i+1) true).card=_
  have eq : ((Finset.range x.length).filter fun i =>
      x.take (i+1)=List.replicate (i+1) true)=Finset.range n := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,preEqual]
    omega
  rw [eq,Finset.card_range]

theorem header (C : RawCircuit) : digits C.encode=C.length := from_header .. 

end
end KnotRoundTrip.Next.Saturation.Wire

