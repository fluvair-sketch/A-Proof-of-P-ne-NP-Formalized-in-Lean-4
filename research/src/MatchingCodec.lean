import MatchingExtension

/-! All evaluation points of the matching extension, with one binary
question per answer bit, using a length-bounded format fixed independently
of the oracle. The finite enumerations are not claimed to be uniform FP. -/
namespace BarrierRoundTrip.Matching
open Complexity Joint
open Guarded (width binary Bits)
open MvPolynomial
open scoped Classical
noncomputable section
variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)]

theorem size (n : ℕ) : Fintype.card (Axis n) = 3*n := by
  simp only [Axis,LeftAxis,Fintype.card_sum,Fintype.card_fin];omega

def vector (F : Type) [Fintype F] (n : ℕ) :
    (Axis n → F) ↪ Bits ((3*n)*width F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,size]
    rw [Nat.mul_comm (3*n),Nat.pow_mul 2 (width F) (3*n)]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _))

structure Packet {ι : Type} (K : ι → Type) [∀ i, Fintype (K i)] where
  i : ι
  n : ℕ
  j : Fin (width (K i))
  x : Axis n → K i

def Packet.word (id : ι ↪ W) (p : Packet K) : W :=
  pair (id p.i) (pair (List.replicate p.n true)
    (pair (List.replicate p.j.val true) (List.ofFn (vector (K p.i) p.n p.x))))

theorem Packet.length (id : ι ↪ W) (p : Packet K) :
    (p.word id).length ≤ 2*(id p.i).length+2*p.n+6+(3*p.n+2)*width (K p.i) := by
  simp only [Packet.word,pair_length,List.length_replicate,List.length_ofFn]
  have lt := p.j.isLt
  rw [Nat.add_mul (3*p.n)]
  omega

theorem Packet.inj (id : ι ↪ W) : Function.Injective (Packet.word (K:=K) id) := by
  rintro ⟨i,n,j,x⟩ ⟨a,b,c,y⟩ e
  obtain ⟨f,e⟩ := pair_inj e
  have same : i=a := id.injective f
  subst a
  obtain ⟨h,e⟩ := pair_inj e
  have len : n=b := by simpa using congrArg List.length h
  subst b
  obtain ⟨k,e⟩ := pair_inj e
  have index : j=c := Fin.ext (by simpa using congrArg List.length k)
  have coord : x=y := (vector (K i) n).injective (List.ofFn_injective e)
  subst c
  subst y
  rfl

variable [∀ i, Field (K i)]

def parse (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, Field (K i)] (id : ι ↪ W) : Port K :=
  fun w => if h : ∃ p : Packet K, p.word id = w then
    let p := h.choose
    query p.n p.i p.x (fun v => binary (K p.i) v p.j) else .constant false

theorem decode (id : ι ↪ W) (A : Data K) (p : Packet K) :
    read (parse K id) A (p.word id) =
      binary (K p.i) (eval p.x (ext A p.n p.i)) p.j := by
  have eq : ∃ q : Packet K, q.word id = p.word id := ⟨p,rfl⟩
  rw [Joint.read,parse,dite_eq_left eq,Packet.inj id eq.choose_spec]
  exact one_query _ _ _ _ _

end
end BarrierRoundTrip.Matching
#print axioms BarrierRoundTrip.Matching.Packet.inj
#print axioms BarrierRoundTrip.Matching.decode
