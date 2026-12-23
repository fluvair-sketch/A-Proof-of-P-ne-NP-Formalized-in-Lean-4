import Coexist

/-! A nonempty, bounded-length interface to the extension. Every point
in every field has a request for each answer bit. The finite codings
may be prescribed independently of the oracle. The theorem is about
query access, not an FP construction of the oracle or its polynomials. -/
namespace BarrierRoundTrip.Guarded
open Complexity OracleDiagonal
open MvPolynomial
open scoped Classical
noncomputable section

variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)]

def width (F : Type) [Fintype F] := Nat.size (Fintype.card F)
abbrev Bits (n : ℕ) := Fin n → Bool

def binary (F : Type) [Fintype F] : F ↪ Bits (width F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [show Fintype.card (Bits (width F)) = 2^width F from by
      simp [Bits,Fintype.card_fun]]
    exact (Nat.lt_size_self _).le))

theorem count (n : ℕ) : Fintype.card (Vars n) = n+7 := by
  simp only [Vars,HiddenPanel.Coords,HiddenPanel.Header,Fintype.card_option,
    Fintype.card_sum,Fintype.card_fin]
  omega

def vector (F : Type) [Fintype F] (n : ℕ) :
    (Vars n → F) ↪ Bits ((n+7)*width F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,count]
    rw [Nat.mul_comm (n+7),pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _))

structure Packet {ι : Type} (K : ι → Type) [∀ i, Fintype (K i)] where
  i : ι
  n : ℕ
  j : Fin (width (K i))
  x : Vars n → K i

def Packet.asRequest (p : Packet K) : Request K :=
  ⟨p.n,p.i,p.x,fun y => binary (K p.i) y p.j⟩

def Packet.word (tag : ι ↪ W) (p : Packet K) : W :=
  pair (tag p.i) (pair (List.replicate p.n true)
    (pair (List.replicate p.j.val true) (List.ofFn (vector (K p.i) p.n p.x))))

theorem Packet.length (tag : ι ↪ W) (p : Packet K) :
    (p.word tag).length ≤ 2*(tag p.i).length+2*p.n+6+(p.n+9)*width (K p.i) := by
  simp only [Packet.word,pair_length,List.length_replicate,List.length_ofFn]
  have lt := p.j.isLt
  rw [show p.n+9=p.n+7+2 by omega,Nat.add_mul (p.n+7)]
  omega

theorem Packet.inj (tag : ι ↪ W) : Function.Injective (Packet.word (K:=K) tag) := by
  rintro ⟨i,n,j,x⟩ ⟨a,b,c,y⟩ e
  obtain ⟨f,e⟩ := pair_inj e
  have same : i=a := tag.injective f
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

def codec (K : ι → Type) [∀ i, Fintype (K i)] (tag : ι ↪ W) : Format K :=
  fun w => if h : ∃ p : Packet K, p.word tag = w then some h.choose.asRequest else none

theorem encode_packet (tag : ι ↪ W) (p : Packet K) :
    codec K tag (p.word tag) = some p.asRequest := by
  have e : ∃ q : Packet K, q.word tag = p.word tag := ⟨p,rfl⟩
  rw [codec,dite_eq_left e,Packet.inj tag e.choose_spec]

variable [∀ i, Field (K i)]

theorem read_bit (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Oracle K)
    (p : Packet K) :
    rich i U (codec K tag) A (false::true::p.word tag) =
      binary (K p.i) (eval p.x (ext A p.n p.i)) p.j := by
  exact (ports i U _ A).2.2 _ p.asRequest (encode_packet tag p)

theorem all_values (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Oracle K)
    (j : ι) (n : ℕ) (x : Vars n → K j) :
    ∃ words : Fin (width (K j)) → W,
      (∀ b, (words b).length ≤ 2*(tag j).length+2*n+8+(n+9)*width (K j)) ∧
      (∀ y : K j, (∀ b, rich i U (codec K tag) A (words b) = binary (K j) y b) ↔
        y = eval x (ext A n j)) := by
  let p : Fin (width (K j)) → Packet K := fun b => ⟨j,n,b,x⟩
  refine ⟨fun b => false::true::(p b).word tag,?_,fun y => ?_⟩
  · intro b
    have bound := Packet.length tag (p b)
    simp only [p,List.length_cons] at *
    omega
  · constructor
    · intro h
      apply (binary (K j)).injective
      funext b
      exact (h b).symm.trans (read_bit i U tag A (p b))
    · rintro rfl b
      exact read_bit i U tag A (p b)

end
end BarrierRoundTrip.Guarded

#print axioms BarrierRoundTrip.Guarded.Packet.inj
#print axioms BarrierRoundTrip.Guarded.read_bit
#print axioms BarrierRoundTrip.Guarded.all_values
