import CExact

/-! One column key per elementary or medial-rack observation. The row
may be preprocessed arbitrarily. The only cost of variable row lengths
is a partition by the length of the row's actual code. -/
namespace KnotRoundTrip.Next.Grid
open PNP.TriangleSimulation (Probe BinaryTable initial symbolAt radius apex Word)
open Complexity
open VerifierLift
open Compare (Eligible)
open scoped Classical
noncomputable section
variable {I : Type} {J : Type} [Fintype J]
variable {d : ℕ}

def color (p : Probe) (w : Word) : Fin p.size :=
  apex p.table.op (radius p.degree w) (initial p.table.seed w)

theorem head (x a b : Word) :
    Binary.first (x,a)=Binary.first (x,b) := by
  have e : 0<(delimit x).length := by rw [delimit_length];omega
  change symbolAt (pair x a) (Int.ofNat (0+1))=symbolAt (pair x b) (Int.ofNat (0+1))
  rw [pair,pair,symbolAt,symbolAt,List.getElem?_append_left e,List.getElem?_append_left e]

/-- The column value is taken at a fixed reference word. A two-state
nonaffine operation uses its additive companion instead. -/
theorem encode (p : Probe) (h : Eligible p) (u : Word) :
    ∃ K : Word → Fin p.size,
      ∀ (x a b : Word), u.length=x.length → a.length=b.length → K a=K b →
      p.answer (pair x a)=p.answer (pair x b) := by
  obtain ⟨d0,small|w|dead|rack⟩ := h
  · rcases p with ⟨d,m,t⟩
    change m≤2 at small
    change 0<d at d0
    have nz := (t.seed 0).isLt
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
    · exact ⟨fun _ => 0,fun _ _ _ _ _ _ => congrArg Fin.val (Subsingleton.elim (_:Fin 1) (_:Fin 1))⟩
    let q : Probe := ⟨d,2,⟨fun a b => a+b,t.seed⟩⟩
    have weak : Cross.weak q :=
      Cross.affine q (fun i : Fin 2 => i) Function.injective_id
        (AddMonoidHom.id _) (AddMonoidHom.id _) 0 (by intro i j;exact (add_zero _).symm)
    have parity : Binary.Split q.table.op 0 := by
      exact (by decide : ∀ a b c : Fin 2, a+b+(b+c)=a+c+0)
    refine ⟨fun a => color q (pair u a),fun x a b rows cols eq => ?_⟩
    have rx := Compare.across q d0 (Or.inl weak) (x:=u) (y:=x) (u:=a) (v:=b)
      rows cols (congrArg Fin.val eq)
    have le (s : Word) : (pair x s).length+2 ≤ radius d (pair x s) :=
      Binary.extent (x,s) d0
    have pos (s : Word) : 0<radius d (pair x s) := by have := le s;omega
    have e : apex q.table.op (radius d (pair x a)) (initial t.seed (pair x a)) =
        apex q.table.op (radius d (pair x b)) (initial t.seed (pair x b)) := Fin.ext rx
    rw [Binary.split_apex parity _ (pos a),Binary.split_apex parity _ (pos b),
      add_zero,add_zero] at e
    exact congrArg Fin.val (Binary.common (u:=(x,a)) (v:=(x,b))
      (le a) (le b) (head _ _ _) t e)
  · exact ⟨fun a => color p (pair u a),fun _ _ _ len same eq =>
      Compare.across p d0 (.inl w) len same (congrArg Fin.val eq)⟩
  · exact ⟨fun _ => p.table.seed 0,fun _ _ _ _ _ _ => Compare.absorbed p d0 dead _ _ _ _⟩
  · exact ⟨fun a => color p (pair u a),fun _ _ _ len same eq =>
      Compare.across p d0 (.inr rack) len same (congrArg Fin.val eq)⟩

abbrev Code (p : J → Probe) := ∀ j, Fin (p j).size
def volume (p : J → Probe) := ∏ j, (p j).size

theorem count (p : J → Probe) : Fintype.card (Code p)=volume p := by
  simp [Code,volume,Fintype.card_pi]

theorem large [Fintype I] {B : Type} [Fintype B] [DecidableEq B] (k : I → B) (b : ℕ)
    (size : Fintype.card B*b < Fintype.card I) :
    ∃ i, b < (Finset.univ.filter fun j => k j=k i).card := by
  let T := fun s => Finset.univ.filter fun j => k j=s
  have sum : ∑ s, (T s).card = Fintype.card I := by
    simp only [T,Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! none
  have bound (s : B) : (T s).card≤b := by
    by_cases e : ∃ i, k i=s
    · obtain ⟨i,rfl⟩ := e
      exact none i
    · have off (i) : k i≠s := fun h => e ⟨i,h⟩
      simp [T,off]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => bound s)
  rw [sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  exact not_lt_of_ge h size

/-- Even the first input to the pairing may be compiled first.
Length variation cannot silently transmit an unlimited label. -/
theorem classes [Fintype I] (p : J → Probe) (h : ∀ j, Eligible (p j)) (X Y : I → Word)
    (same : ∀ i j, (Y i).length=(Y j).length)
    (B b : ℕ) (bound : ∀ i, (X i).length≤B)
    (room : (B+1)*volume p*b<Fintype.card I) :
    ∃ i, b < (Finset.univ.filter fun j => ∀ a,
      (p a).answer (pair (X i) (Y j))=(p a).answer (pair (X i) (Y i))).card := by
  let ref := fun n => List.replicate n false
  choose key hit using fun n j => encode (p j) (h j) (ref n)
  let k := fun i : I => ((⟨(X i).length,Nat.lt_succ_of_le (bound i)⟩ : Fin (B+1)),
    (fun j => key (X i).length j (Y i) : Code p))
  obtain ⟨i,m⟩ := large k b (by rwa [Fintype.card_prod,Fintype.card_fin,count])
  refine ⟨i,m.trans_le (Finset.card_le_card ?_)⟩
  intro j hj
  have e := (Finset.mem_filter.mp hj).2
  have len : (X j).length=(X i).length := congrArg (fun t => t.1.val) e
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => ?_⟩
  have v : key (X j).length a (Y j)=key (X i).length a (Y i) := congrFun (congrArg Prod.snd e) a
  rw [len] at v
  exact hit _ a _ _ _ List.length_replicate (same _ _) v

theorem uniform [Fintype I] (p : J → Probe) (h : ∀ j, Eligible (p j)) (X Y : I → Word)
    (rows : ∀ i j, (X i).length=(X j).length) (cols : ∀ i j, (Y i).length=(Y j).length)
    (b : ℕ) (room : volume p*b<Fintype.card I) :
    ∃ i, b < (Finset.univ.filter fun j => ∀ a,
      (p a).answer (pair (X i) (Y j))=(p a).answer (pair (X i) (Y i))).card := by
  have pos : 0<Fintype.card I := lt_of_le_of_lt (Nat.zero_le _) room
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp pos
  choose key hit using fun j => encode (p j) (h j) (X o)
  let k := fun i => (fun j => key j (Y i) : Code p)
  obtain ⟨i,m⟩ := large k b (by rwa [count])
  refine ⟨i,m.trans_le (Finset.card_le_card ?_)⟩
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a =>
    hit a _ _ _ (rows o i) (cols j i) (congrFun (Finset.mem_filter.mp hj).2 a)⟩

end
end KnotRoundTrip.Next.Grid
