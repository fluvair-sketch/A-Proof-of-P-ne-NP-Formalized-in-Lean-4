import VLBinaryKey

/-!
Changing the common left word of two pairings to an arbitrary word of
the same length preserves equality of their level-two reports. Individual
reports may change. No parity or power-of-two promise on lengths is used.
-/
namespace Elevator.PrefixView
open Complexity PNP.TriangleSimulation VerifierLift.Binary
open scoped Classical
noncomputable section

variable {x y p q : Word}

theorem first_eq (a b c : Word) : first (a,b) = first (a,c) := by
  have h := delimit_length a
  change symbolAt (pair a b) (Int.ofNat (0+1)) =
    symbolAt (pair a c) (Int.ofNat (0+1))
  rw [symbolAt,symbolAt,pair,pair,List.getElem?_append_left (by omega),
    List.getElem?_append_left (by omega)]

theorem sum_eq (h : x.length=y.length) (p q : Word) (s : Fin 5 → Bit) :
    initial s (pair x p)+initial s (pair x q) =
    initial s (pair y p)+initial s (pair y q) := by
  have len : (delimit x).length=(delimit y).length := by
    rw [delimit_length,delimit_length,h]
  funext i
  simp only [Pi.add_apply,initial]
  cases i with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [symbolAt,pair]
      by_cases l : j<(delimit x).length
      · simp only [List.getElem?_append_left l,
          List.getElem?_append_left (show j<(delimit y).length by omega), double]
      · simp only [List.getElem?_append_right (show (delimit x).length≤j by omega),
          List.getElem?_append_right (show (delimit y).length≤j by omega),len]

theorem parity {d : ℕ} (lo : 0<d) (hi : d≤2)
    (e : signature 2 (pair x p)=signature 2 (pair x q)) (s : Fin 5 → Bit) :
    val (radius d (pair x p)) (initial s (pair x p)) =
    val (radius d (pair x q)) (initial s (pair x q)) := by
  let t : BinaryTable 2 := ⟨(·+·),s⟩
  have law : Split t.op 0 := by
    exact (by decide : ∀ a b c : Fin 2, a+b+(b+c)=a+c+0)
  obtain ⟨f,hf⟩ := signature_component (c:=⟨d,2,t⟩)
    (mem_inventory.mpr ⟨⟨lo,hi⟩,show 0<2 ∧ 2≤2 by decide⟩)
  have z := (hf _).symm.trans ((congrArg f e).trans (hf _))
  have eq : apex t.op (radius d (pair x p)) (initial s (pair x p)) =
      apex t.op (radius d (pair x q)) (initial s (pair x q)) := Fin.ext z
  have pos (w : Word) : 0<radius d w := Nat.pow_pos (by omega)
  rw [split_apex law _ (pos _),split_apex law _ (pos _),
    add_zero,add_zero] at eq
  exact eq

theorem move (h : x.length=y.length) (l : p.length=q.length)
    (e : signature 2 (pair x p)=signature 2 (pair x q)) :
    signature 2 (pair y p)=signature 2 (pair y q) := by
  change (inventory 2).map (fun c => c.answer (pair y p)) =
    (inventory 2).map (fun c => c.answer (pair y q))
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ mem
  obtain ⟨⟨lo,hi⟩,a,b⟩ := mem_inventory.mp mem
  change 0<d at lo
  change d≤2 at hi
  change 0<m at a
  change m≤2 at b
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  · have span (u : LivePairs.Query) : (raw u).length+2 ≤ radius d (raw u) := by
      simpa only [radius,pow_one] using Nat.pow_le_pow_right (show 0<(raw u).length+2 by omega) lo
    apply congrArg Fin.val
    apply common (span (y,p)) (span (y,q)) (first_eq _ _ _)
    have src := parity lo hi e t.seed
    have eq := congrArg (fun z => flow z (radius d (pair x p)) 0) (sum_eq h p q t.seed)
    simp only [affine] at eq
    simp only [raw,val,radius,pair_length,h,l] at eq src ⊢
    rw [src,double] at eq
    exact (add_right_cancel (eq.symm.trans (double _).symm))

theorem same (h : x.length=y.length) (l : p.length=q.length) :
    signature 2 (pair x p)=signature 2 (pair x q) ↔
    signature 2 (pair y p)=signature 2 (pair y q) :=
  ⟨move h l,move h.symm l⟩

end
end Elevator.PrefixView
#print axioms Elevator.PrefixView.same
