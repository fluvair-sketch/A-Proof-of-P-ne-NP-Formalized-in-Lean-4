import CubeNeedleTable

/-! The INIT failure region is a literal face of the raw query cube.
A simultaneous comparison of two rows only needs the tag and the
address fields. The five header fields and eight letter bits are free. -/
namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Coast.Native
open scoped Classical
noncomputable section
variable {w n i : ℕ} {x y : W}

def visible (w j : ℕ) :=
  j<2 ∨ (2+5*w≤j ∧ j<2+5*w+2*(w+1))

theorem field (h : x.length=y.length) :
    readNatField x i n=readNatField y i n ↔
      ∀ k, i≤k → k < i+n → x[k]?=y[k]? := by
  unfold readNatField
  have size : ((x.drop i).take n).length=((y.drop i).take n).length := by simp [h]
  constructor
  · intro e k g l
    have eq := Nat.fromBits_inj_of_length_eq size e
    have val := congrArg (fun z : W => z[k-i]?) eq
    simpa [List.getElem?_take,show k-i<n by omega,List.getElem?_drop,Nat.add_sub_of_le g] using val
  intro same
  apply congrArg Nat.fromBits
  apply List.ext_getElem?
  intro k
  by_cases a : k<n
  · simp [List.getElem?_take,a,List.getElem?_drop,same (i+k) (by omega) (by omega)]
  simp [List.getElem?_take,a]

theorem address (h : x.length=y.length) (m : i<x.length) :
    (if x[i]?.getD false then Writable.out (readNatField x (i+1) w)
       else Writable.work (readNatField x (i+1) w)) =
    (if y[i]?.getD false then Writable.out (readNatField y (i+1) w)
       else Writable.work (readNatField y (i+1) w)) ↔
      ∀ k, i≤k → k < i+1+w → x[k]?=y[k]? := by
  have s : i<y.length := m.trans_eq h
  constructor
  · intro e
    have tag : x[i]?.getD false=y[i]?.getD false ∧
        readNatField x (i+1) w=readNatField y (i+1) w := by
      split at e <;> split at e
      all_goals first | contradiction | skip
      · rename_i p q
        exact ⟨p.trans q.symm,Writable.out.inj e⟩
      · rename_i p q
        exact ⟨(Bool.eq_false_iff.mpr p).trans (Bool.eq_false_iff.mpr q).symm,Writable.work.inj e⟩
    intro k low high
    rcases eq_or_lt_of_le low with rfl|lt
    · have d := tag.1
      rw [List.getElem?_eq_getElem m,List.getElem?_eq_getElem s] at d ⊢
      exact congrArg some (show x[i]=y[i] from d)
    exact (field h).mp tag.2 k lt high
  intro f
  have d : readNatField x (i+1) w=readNatField y (i+1) w :=
    (field h).mpr fun k l r => f k (by omega) r
  rw [f i le_rfl (by omega),d]

theorem addresses_iff (size : x.length=trialBitLength 2 w) (h : x.length=y.length) :
    initialAddr (k:=2) w x=initialAddr (k:=2) w y ↔
      ∀ k, 2+5*w≤k → k<2+5*w+2*(w+1) → x[k]?=y[k]? := by
  have same (a : Fin 2) :
      let q := 2+5*w+a.val*(w+1)
      initialAddr w x a=initialAddr w y a ↔ ∀ k, q≤k → k<q+1+w → x[k]?=y[k]? := by
    apply address h
    rw [size,trialBitLength]
    fin_cases a <;> simp <;> omega
  constructor
  · intro e k lower upper
    have first := (same 0).mp (congrFun e 0)
    have last := (same 1).mp (congrFun e 1)
    simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul,Nat.add_zero] at first last
    by_cases v : k<2+5*w+1+w
    · exact first _ lower v
    exact last k (by omega) (by omega)
  intro all
  funext a
  apply (same a).mpr
  intro k l t
  apply all k
  · omega
  fin_cases a <;> simp at t <;> omega

end
end KnotRoundTrip.Next.Saturation.Wide

