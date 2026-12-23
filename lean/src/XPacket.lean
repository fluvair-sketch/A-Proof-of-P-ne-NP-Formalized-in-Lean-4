import XCrown

/-! For any polynomially bounded verifier, a fresh address carries
the pair (input,certificate). The gate recomputes the whole source
from this proposed address. The carrier need not be decoded by it. -/
namespace KnotRoundTrip.Next.Carrier
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Public Built allowed marks)
open Register (Gate origin)
open Shores (span payload)
open Plain (price sound)
open Ambiguity (Counter)
open scoped Classical
noncomputable section

variable {S : W → Finset W} {p : Polynomial ℕ} {x y z w : W}

def info (p : Polynomial ℕ) (z : W) := pair z (List.replicate (p.eval z.length) false)
def rawSource (p : Polynomial ℕ) (z : W) := source (info p z)
def instanceOf (p : Polynomial ℕ) (z : W) := board (info p z)
def packet (z w : W) := true::true::false::pair z w
def addr (x z w : W) := Shape.encode (span x) (packet z w)
def back (a : W) := (payload a).drop 3
def head (a : W) := pairFst (back a)
def tailOf (a : W) := pairSnd (back a)

theorem info_fp (p : Polynomial ℕ) : info p∈FP := by
  have n : UnaryFn (fun z : W => p.eval z.length) :=
    (UnaryFn.length (polyRulerFn_mem_FP p id_mem_FP)).of_eq (fun _ => polyRuler_length _ _)
  exact mem_FP_pair id_mem_FP (n.replicate_mem_FP false)
theorem source_public (p : Polynomial ℕ) : rawSource p∈FP :=
  mem_FP_comp (info_fp p) source_fp
theorem instance_fp (p : Polynomial ℕ) : instanceOf p∈FP :=
  mem_FP_comp (info_fp p) board_fp
theorem same (p : Polynomial ℕ) : Function.Injective (instanceOf p) :=
  fun _ _ e => (pair_inj (inject e)).1

theorem packet_fp {Z U : W → W} (f : Z∈FP) (k : U∈FP) :
    (fun z => packet (Z z) (U z))∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true,true,false]) (mem_FP_pair f k)
theorem head_fp : head∈FP :=
  mem_FP_comp (drop_mem_FP Shape.payload_fp (UnaryFn.const 3)) pairFst_mem_FP
theorem tail_fp : tailOf∈FP :=
  mem_FP_comp (drop_mem_FP Shape.payload_fp (UnaryFn.const 3)) pairSnd_mem_FP

theorem restore (x z w : W) : head (addr x z w)=z ∧ tailOf (addr x z w)=w := by
  rw [head,tailOf,back,addr,Shape.decoded]
  exact ⟨pairFst_pair _ _,pairSnd_pair _ _⟩

theorem separate (x z : W) : Function.Injective (addr x z) := by
  intro a b e
  exact (restore x z a).2.symm.trans ((congrArg tailOf e).trans (restore x z b).2)

theorem fits (h : w.length≤p.eval z.length) :
    ThreeSAT.Witness (instanceOf p z) (packet z w) := by
  apply witness
  have n := enough (info p z)
  rw [info,pair_length,List.length_replicate] at n
  rw [List.length_cons,pair_length,info];omega

theorem above (h : w.length≤p.eval z.length) :
    Guard.start (instanceOf p z) < addr (instanceOf p z) z w :=
  Guard.higher (fits h) rfl

theorem different (x z w : W) : addr x z w≠crown x := by
  intro e
  have eq := congrArg payload e
  rw [addr,crown,Shape.decoded,Shape.decoded] at eq
  have a : false ∈ full x := eq ▸ (show false ∈ packet z w from by simp [packet])
  simp [full] at a

theorem point (h : w.length≤p.eval z.length) :
    let a := addr (instanceOf p z) z w
    candidate (instanceOf p z) a ∧ Sign.normal (instanceOf p z) a ∧ a≠origin (instanceOf p z) := by
  let x := instanceOf p z
  have c : candidate x (addr x z w) := Shape.accepted (fits h)
  refine ⟨c,⟨c,.inr ?_⟩,?_⟩
  · rw [c.1,addr,Shape.decoded]
  intro e
  have t : Shores.side (addr x z w)=true := rfl
  rw [e,origin,Shores.repeated_side] at t
  contradiction

def check (S : W → Finset W) (p : Polynomial ℕ) (x a : W) :=
  instanceOf p (head a)=x ∧ addr x (head a) (tailOf a)=a ∧ tailOf a∈S (head a)

def machine (S : W → Finset W) (p : Polynomial ℕ) : Gate :=
  fun x a => base x a || decide (check S p x a)

theorem public_machine (f : Counter S) (p : Polynomial ℕ) : Public (machine S p) := by
  have u := mem_FP_comp pairSnd_mem_FP head_fp
  have v := mem_FP_comp pairSnd_mem_FP tail_fp
  have i := Board.eq_fp (mem_FP_comp u (instance_fp p)) pairFst_mem_FP
  have j := Board.eq_fp (address_fp pairFst_mem_FP (packet_fp u v)) pairSnd_mem_FP
  have l := f.test.comp (mem_FP_pair u v)
  exact (public_base.or (i.and (j.and l))).of_iff (fun z => by
    rw [machine,Bool.or_eq_true_iff,decide_eq_true_iff]
    simp only [check,addr,pairFst_pair,pairSnd_pair,Function.comp_apply])

theorem safe_machine (S : W → Finset W) (p : Polynomial ℕ)
    (b : Built x y) : sound x y (machine S p x) :=
  fun a m h => safe_base b a m (Bool.or_eq_false_iff.mp h).1

theorem exactly (S : W → Finset W) (p : Polynomial ℕ) (z a : W) :
    let x := instanceOf p z
    machine S p x a=true ↔ a=crown x ∨ a∈(S z).image (addr x z) := by
  let x := instanceOf p z
  have t : base x a=true ↔ a=crown x := actual _ _
  dsimp only
  rw [machine,Bool.or_eq_true_iff,t,decide_eq_true_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨c,r,w⟩
    have e := same p c
    rw [e] at r w
    exact Finset.mem_image.mpr ⟨_,w,r⟩
  intro m
  obtain ⟨w,v,rfl⟩ := Finset.mem_image.mp m
  rw [check,(restore _ _ _).1,(restore _ _ _).2]
  exact ⟨rfl,rfl,v⟩

end
end KnotRoundTrip.Next.Carrier
