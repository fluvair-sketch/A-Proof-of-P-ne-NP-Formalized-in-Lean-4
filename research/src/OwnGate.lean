import OwnMeet
import OwnPrice

/-! A fixed state and one fixed ordered verdict pair, at every
sufficiently large qualified packet. The bound is constant even
when the machine has very many terminal keys. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {P : Packet} {Z : Zones P.D.toTM} {C R : RawCircuit} {k n M : ℕ}

theorem assemble (codec : Stop.Codec P) (law : Law P.D.toTM Z)
    (mark : startOK P) (e : Entry Z P.cfg.state)
    (clock : P.w=2*n+3) (large : ample 1 k≤n)
    (wf : C.WellFormed (width P.w)) (base : closed P (inv P C))
    (cost : 16*C.encode.length≤n^3)
    (ok : R.WellFormed (width P.w)) (small : R.length≤k*(P.w+1))
    (read : measured P Z true (inv P R)) (cut : denies P Z (inv P C)) :
    Binary.works P n := by
  obtain ⟨D,w,q,same⟩ := reduce wf
  obtain ⟨G,u,l,inside,cover⟩ := protect codec law mark e w
    (by rw [same];exact base) ok read (fun _ => by rw [same];exact cut)
  obtain ⟨B,g,h,done⟩ := finish codec e u inside (fun i s => cover i s (by simp))
  have bill := raw_charge (m:=D.length) clock large (by omega) g (by omega)
  exact ⟨B,⟨g,by simpa using bill⟩,done⟩

theorem weak (codec : Stop.Codec P) (law : Law P.D.toTM Z)
    (mark : startOK P) (e : Entry Z P.cfg.state)
    (clock : P.w=2*n+3) (large : ample M k≤n) (room : 112*M≤n)
    (ok : R.WellFormed (width P.w)) (small : R.length≤k*(P.w+1))
    (read : measured P Z false (inv P R)) :
    ∃ G : RawCircuit, M*G.encode.length≤n^3 ∧
     ∀ (i : QuantOrigin.Key P.D.toTM) (s : Bool),
       ¬(s=true ∧ i.1=Z.yes) → Side.localOK P i s G := by
  obtain ⟨C,w,v,h⟩ := Side.one P
  obtain ⟨D,wf,q,same⟩ := reduce (P:=P) w
  obtain ⟨G,u,l,_,cover⟩ := protect codec law mark e wf
    (by rw [same];exact (inner P _).mp h) ok read (by simp)
  have p : 0<n := Nat.lt_of_lt_of_le (by unfold ample;omega) large
  have cube : n≤n^3 := by simpa using Nat.pow_le_pow_right p (by decide : 1≤3)
  have fee : 8*M*(D.length*D.length)≤n^3 := by
    apply (Nat.mul_le_mul_left _ q).trans
    rw [v,show 8*M*(2*7)=112*M by ring]
    exact room.trans cube
  exact ⟨G,raw_charge clock large fee u (by omega),
    fun i s no => cover i s (fun hs hi _ => no ⟨hs,hi⟩)⟩

def cheap (P : Packet) (n : ℕ) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ closed P (inv P C) ∧ 16*C.encode.length≤n^3

def leak (P : Packet) (Z : Zones P.D.toTM) (C : RawCircuit) (t : ℕ) (m : Meta P.D.toTM.Q) :=
  t<P.d ∧ m.state=Z.readHi ∧ NativeFits P.w t m (high m.workHead) ∧
    inv P C t m (high m.workHead) ink=true

theorem leaks_iff : (∃ t m, leak P Z C t m) ↔ ¬denies P Z (inv P C) := by
  unfold denies leak
  push Not
  rfl

variable {j : ℕ} (A : TM j)

theorem last_key {i : QuantOrigin.Key (machine A).toTM} {s : Bool}
    (often : General.recurring (family A) i s) : s=true ∧ i.1=(zones A).yes := by
  obtain ⟨k,filters⟩ := cheap_filter A false
  let mult := Side.multiplier (machine A)
  obtain ⟨x,l,_,_,exp,_⟩ := often 0 (max (ample mult k) (112*mult))
  obtain ⟨big,room⟩ := max_le_iff.mp l
  obtain ⟨R,w,q,read⟩ := filters x
  obtain ⟨G,bill,pass⟩ := weak (legal A x).1 (laws A) (start A x)
    (entry A x.val) rfl big room w q read
  exact Classical.byContradiction fun h => Nat.not_lt_of_ge bill (exp.2 G (pass i s h))

theorem forced :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      (∃ C, cheap (packet A x) (length A x) C) ∧
      ∀ C, cheap (packet A x) (length A x) C →
        ∃ t m, leak (packet A x) (zones A) C t m := by
  obtain ⟨k,filters⟩ := cheap_filter A true
  refine ⟨max 112 (ample 1 k),fun x l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨R,w,q,read⟩ := filters x
  constructor
  · obtain ⟨C,v,y,h⟩ := Side.one (packet A x)
    have pos : 0<length A x := by omega
    have cube : length A x≤(length A x)^3 := by
      simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
    exact ⟨C,v,(inner _ _).mp h,by rw [y];omega⟩
  · rintro C ⟨c,h,g⟩
    exact leaks_iff.mpr fun no => no_guard A x (assemble (legal A x).1
      (laws A) (start A x) (entry A x.val) rfl b c h g w q read no)

theorem collapse (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j), fast A ∧
    (∃ i∈Stop.exits (machine A).toTM, i.1=(zones A).yes ∧ General.recurring (family A) i true) ∧
    ∀ L, ∃ x : Qualified A, L≤length A x ∧
      (∃ C, cheap (packet A x) (length A x) C) ∧
      ∀ C, cheap (packet A x) (length A x) C →
        ∃ t m, leak (packet A x) (zones A) C t m := by
  obtain ⟨u,B,h,k,mem,s,rep⟩ := at_collapse eq
  obtain ⟨rfl,val⟩ := last_key B rep
  obtain ⟨N,p⟩ := forced B
  refine ⟨u,B,h,⟨k,mem,val,rep⟩,fun L => ?_⟩
  obtain ⟨x,l⟩ := grows B h (max L N)
  obtain ⟨a,b⟩ := max_le_iff.mp l
  exact ⟨x,a,p x b⟩
end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.assemble
#print axioms CoastlineQ.Own.weak
#print axioms CoastlineQ.Own.last_key
#print axioms CoastlineQ.Own.forced
#print axioms CoastlineQ.Own.collapse
