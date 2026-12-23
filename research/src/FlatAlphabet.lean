import QuartetTrade

/-! Four balanced binary observables (the three controls and one shared data value) and eight rare events. A rare label records only a two-bit prefix and the first literal's sign. The two opposite terminal branches share its first gate. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Family Four Obs four marks hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Kind := Fin 4 ⊕ Key
abbrev main (i : Fin 4) : Kind := .inl i
abbrev mark (p : Key) : Kind := .inr p
abbrev Sample := Key × Bool × Option Key
abbrev Tray := Four → Sample
def light (s : Sample) (p : Key) := decide (s.2.2=some p)
def bit (s : Sample) : Kind → Bool
 | .inl i => if i=3 then s.2.1 else head s.1 i.val
 | .inr p => light s p
def inner (p : Key) := p.1 ^^ p.2.1
def safe (s : Sample) : Kind → Prop
  | .inl _ => True
  | .inr p => (same2 s.1 p → light s p=true) ∧
    (light s p=true → s.1.2.2=inner p ∧ s.2.1=p.2.2)

def peak (p : Key) : Fin 4 → Bool := fun i =>
  if i=3 then p.2.2 else if i=2 then inner p else head p i.val
def answer : Kind → Kind → ℕ
 | .inl i,.inl j => if i=j then 2 else 1
 | .inr p,.inr q => if p=q then 1 else 0
 | .inl i,.inr p | .inr p,.inl i => (peak p i).toNat
def score (D : Tray) (p q : Kind) :=
  Quartet.ticks (fun i => bit (D i) p && bit (D i) q)
def tally (D : Tray) (p q : Kind) := score D p q=answer p q
def legal (D : Tray) (p : Kind) := (∀ i, safe (D i) p) ∧ tally D p p
def covers (D : Tray) (p q r : Kind) :=
  legal D p ∧ legal D q ∧ legal D r ∧ tally D p q ∧ tally D p r ∧ tally D q r
def uv (x y : Bool) : Key := (x,y,x ^^ y)
def base (p : Key) (i : Fin 4) : Bool := if i=0 then p.1 else if i=1 then p.2.1 else p.2.2
def ordinary (i j k : Fin 4) : Tray :=
  let unseen := fun v => i≠v ∧ j≠v ∧ k≠v
  let u : Fin 4 := if unseen 0 then 0 else if unseen 1 then 1 else 2
  let r := fun a b => (uv a b, base (uv a b) u,none)
  four (r false false) (r false true) (r true false) (r true true)
def solo (i j : Fin 4) (p : Key) : Tray :=
  let r := fun (a b : Bool) =>
    let d := if i=0 ∨ j=0 then b ^^ p.2.1 ^^ p.2.2 else a ^^ p.1 ^^ p.2.2
    (uv a b,d,if a=p.1 ∧ b=p.2.1 then some p else none)
  four (r false false) (r false true) (r true false) (r true true)
def distinct (p q : Key) : Tray :=
  let alt := fun a b => if p.1=q.1 then uv (!a) b else uv a (!b)
  four (uv p.1 p.2.1,p.2.2,some p) (uv q.1 q.2.1,q.2.2,some q)
    (alt p.1 p.2.1,!p.2.2,none) (alt q.1 q.2.1,!q.2.2,none)
def parallel (i : Fin 4) (p q : Key) : Tray :=
  let u := if i=1 then (!p.1,p.2.1,inner p) else (p.1,!p.2.1,inner p)
  let v := if i=1 then (p.1,!p.2.1,!(inner p)) else (!p.1,p.2.1,!(inner p))
  four (u,p.2.2,some p) (u,q.2.2,some q) (v,false,none) (v,true,none)
def duo (i : Fin 4) (p q : Key) : Tray :=
  if p=q then solo i i p else if same2 p q then parallel i p q else distinct p q
def trio (p q r : Key) : Tray :=
  let l := Quartet.unused p q r
  let pulse := fun b : Key => ((l.1,l.2,inner b),b.2.2,some b)
  let dark := ((l.1,l.2,false),false,none)
  four (pulse p) (if q=p then dark else pulse q) (if r=p ∨ r=q then dark else pulse r) dark

instance safe_dec (s : Sample) (p : Kind) : Decidable (safe s p) := by
  cases p <;> unfold safe <;> infer_instance
instance decision (D : Tray) (p q r : Kind) : Decidable (covers D p q r) := by
  unfold covers legal tally;infer_instance
set_option maxHeartbeats 18000000 in
theorem abc : ∀ i j k : Fin 4, covers (ordinary i j k) (main i) (main j) (main k) := by
  decide +kernel
set_option maxHeartbeats 18000000 in
theorem abg : ∀ (i j : Fin 4) (p : Key), covers (solo i j p) (main i) (main j) (mark p) := by
  decide +kernel
set_option maxHeartbeats 35000000 in
theorem agg : ∀ (i : Fin 4) (p q : Key), covers (duo i p q) (main i) (mark p) (mark q) := by
  decide +kernel
set_option maxHeartbeats 38000000 in
theorem ggg : ∀ (p q r : Key), covers (trio p q r) (mark p) (mark q) (mark r) := by
  decide +kernel

end
end KnotRoundTrip.Next.AnyTicket.Flat
