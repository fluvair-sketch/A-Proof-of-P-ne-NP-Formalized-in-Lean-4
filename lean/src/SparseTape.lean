import Hybrid
import PublicFamily

/-!
Use any fixed set of candidate addresses, and give all their answers
and all the source bits to the circuit, with free affine combinations.
A header can force n bits at length n²+15n+14. Every fixed list of
fewer than 2^n candidates misses one such header completely.
-/
namespace VerifierLift.Sparse
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables VerifierLift.Hybrid
open DefectTensor (Axis)
open Parity (F Aff Computes Wire)
open VerifierLift.Public (force force_iff)
variable {n r L q k : ℕ}

abbrev Controls (r : ℕ) := Fin r → F
def headerLit (i : ℕ) (b : Bool) : Clause := [⟨b,i+1⟩,⟨true,0⟩,⟨true,0⟩]
def header (s : Axis n) : CNF := List.ofFn fun i => headerLit i.val (s i)
def toggle (a : F) := force 0 (decide (a ≠ 0))
def bumps (v : Controls r) : CNF := List.ofFn fun i => toggle (v i)
def instanceC (s : Axis n) (v : Controls r) : CNF :=
  [force 0 false] ++ (header s ++ bumps v)
def rawWord (s : Axis n) (v : Controls r) := (instanceC s v).encode
def lengthAt (n r : ℕ) := n*n + 15*n + 14 + 14*r
def project (n : ℕ) (w : Word) : Axis n := fun i => Assignment.get w (i.val+1)

theorem header_length (s : Axis n) : (header s).encode.length = n*n+15*n := by
  induction n with
  | zero => simp [header]
  | succ n ih =>
    let t : Axis n := fun i => s i.castSucc
    have eq : header s = header t ++ [headerLit n (s (Fin.last n))] := by
      rw [header,List.ofFn_succ_last]
      rfl
    have size : (CNF.encode [headerLit n (s (Fin.last n))]).length = 16 + 2*n := by
      simp only [headerLit,CNF.length_encode,Clause.length_encode,List.foldr_cons,
        List.foldr_nil,Lit.encodeRaw_length]
      omega
    rw [eq,CNF.encode_append,List.length_append,ih,size]
    ring

theorem bump_length (v : Controls r) : (bumps v).encode.length = 14*r := by
  induction r with
  | zero => simp [bumps]
  | succ r ih =>
    let t : Controls r := fun i => v i.castSucc
    have eq : bumps v = bumps t ++ [toggle (v (Fin.last r))] := by
      rw [bumps,List.ofFn_succ_last]
      rfl
    rw [eq,CNF.encode_append,List.length_append,ih]
    change 14*r+14 = _
    omega

theorem raw_length (s : Axis n) (v : Controls r) :
    (rawWord s v).length = lengthAt n r := by
  rw [rawWord,instanceC,CNF.encode_append,CNF.encode_append,List.length_append,
    List.length_append,header_length,bump_length]
  change 14 + _ = _
  unfold lengthAt
  omega

theorem exact_syntax (s : Axis n) (v : Controls r) : (instanceC s v).Is3CNF := by
  intro c hc
  simp only [instanceC,header,bumps,List.mem_append,List.mem_singleton,List.mem_ofFn] at hc
  rcases hc with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> rfl

theorem accepted (s : Axis n) (v : Controls r) (w : Word) :
    CNF.eval w (instanceC s v) = true ↔
      Assignment.get w 0 = false ∧ project n w = s ∧ v = 0 := by
  have splitC : CNF.eval w (instanceC s v) = (Clause.eval w (force 0 false) &&
      (CNF.eval w (header s) && CNF.eval w (bumps v))) := by
    simp [instanceC,CNF.eval]
  rw [splitC,Bool.and_eq_true,Bool.and_eq_true,force_iff]
  by_cases z : Assignment.get w 0 = false
  · have heads : CNF.eval w (header s) = true ↔ project n w = s := by
      simp [CNF.eval,List.all_eq_true,header,headerLit,Clause.eval,Lit.eval,z,project,funext_iff]
    have data : CNF.eval w (bumps v) = true ↔ v = 0 := by
      simp [CNF.eval,List.all_eq_true,bumps,toggle,force_iff,z,funext_iff]
    rw [heads,data]
  · simp [z]

theorem lock {s : Axis n} {v : Controls r} {w : Word}
    (ok : ThreeSAT.Witness (rawWord s v) w) : project n w = s ∧ v = 0 := by
  obtain ⟨⟨φ,e,_,yes⟩,_⟩ := ok
  have eq : instanceC s v = φ := CNF.encode_injective e
  subst φ
  exact ((accepted _ _ _).mp yes).2

theorem verdict (s : Axis n) (v : Controls r) :
    rawWord s v ∈ ThreeSAT.language ↔ v = 0 := by
  rw [ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨w,h⟩
    exact (lock h).2
  · intro z
    let w := false :: List.ofFn s
    have val : project n w = s := by
      funext i
      simp [project,w,Assignment.get,List.getElem?_eq_getElem]
    have len : w.length ≤ (rawWord s v).length+1 := by
      rw [raw_length]
      simp only [w,List.length_cons,List.length_ofFn,lengthAt]
      omega
    exact ⟨w,⟨instanceC s v,rfl,len,(accepted s v w).mpr ⟨rfl,val,z⟩⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (exact_syntax s v)⟩

theorem vary (r : ℕ) : Packed (fun v : Controls r => (bumps v).encode) := by
  have aux (l : List (Fin r)) :
      Packed (fun v : Controls r => CNF.encode (l.map (fun i => toggle (v i)))) := by
    induction l with
    | nil => exact fixed _
    | cons i l ih =>
      simp only [List.map_cons,CNF.encode_cons]
      refine join ?_ ih ?_
      · exact fun j => one_bit i (fun a => bit ((toggle a).encode ++ [true,false]) j)
      · exact fun _ => rfl
  simpa [bumps,List.map_ofFn,Function.comp_def] using aux (List.ofFn (fun i : Fin r => i))

theorem tape_affine (s : Axis n) (r L : ℕ) :
    Aff (fun v : Controls r => tape L (rawWord s v)) := by
  refine to_tape (f:=fun v : Controls r => rawWord s v) ?_
    (fun v => (raw_length s v).trans (raw_length s _).symm) L
  have eq : (fun v : Controls r => rawWord s v) =
      (fun v => CNF.encode [force 0 false] ++ ((header s).encode ++ (bumps v).encode)) := by
    funext v
    rw [rawWord,instanceC,CNF.encode_append,CNF.encode_append]
  rw [eq]
  exact join (fixed _) (join (fixed _) (vary _) (fun _ => rfl)) (fun _ => rfl)

end
end VerifierLift.Sparse
