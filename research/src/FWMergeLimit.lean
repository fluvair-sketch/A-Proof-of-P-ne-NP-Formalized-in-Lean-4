import FWMergeBills

/-! It already suffices to read both cut parities on even masks of
    weight at most M/2, i.e. XORs of at most M/4 pairs. -/
namespace FinalWeave.MergeLimit
open PNP.Replay (Slot Book Accurate)
open Paid (Vec signal)
open Mask (F mass label)
open StopParity (part)
open scoped Classical
noncomputable section
variable {E q : ℕ}

def supp (x : Vec E) := Finset.univ.filter (fun i => x i ≠ 0)
def half (x : Vec E) := mass x=0 ∧ (supp x).card≤2^E/2

theorem decompose (wide : 2≤E) (x : Vec E) (even : mass x=0) :
    ∃ a b, half a ∧ half b ∧ x=a-b := by
  by_cases low : (supp x).card≤2^E/2
  · exact ⟨x,0,⟨even,low⟩,by simp [half,supp,mass],(sub_zero x).symm⟩
  obtain ⟨S,sub,count⟩ := Finset.exists_subset_card_eq (lt_of_not_ge low).le
  let a : Vec E := fun i => if i∈S then 1 else 0
  have size : 2^E=4*2^(E-2) := by
    rw [show 4=(2:ℕ)^2 from rfl,←pow_add,Nat.add_sub_of_le wide]
  have first : mass a=0 := by
    have eq : mass a=(S.card:F) := by simp [mass,a]
    have num : S.card=2*2^(E-2) := by omega
    rw [eq,num,Nat.cast_mul,show ((2:ℕ):F)=0 by decide,zero_mul]
  have small : supp a ⊆ S := by intro i h; simpa [supp,a] using h
  have other : supp (a-x) ⊆ Sᶜ := by
    intro i h
    apply Finset.mem_compl.mpr
    intro m
    have value := (Finset.mem_filter.mp (sub m)).2
    have unit : x i=1 := (by decide : ∀ z:F, z≠0 → z=1) _ value
    exact (Finset.mem_filter.mp h).2 (by simp [a,m,unit])
  have zero : mass (a-x)=0 := by
    unfold mass at *
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,first,even,sub_zero]
  refine ⟨a,a-x,⟨first,(Finset.card_le_card small).trans count.le⟩,
    ⟨zero,(Finset.card_le_card other).trans ?_⟩,by abel⟩
  rw [Finset.card_compl,Fintype.card_fin];omega

def reads {D : Type} (A : Vec E → D) (S : Finset (Slot E)) :=
  ∀ x y, half x → half y → A x=A y → part S x=part S y

theorem extend {D : Type} [AddCommGroup D] (wide : 2≤E)
    (A : Vec E →+ D) (S : Finset (Slot E)) (read : reads A S) :
    Angle.Resolves label A (part S) := by
  intro x y hx hy same
  have a : mass x=0 := by simpa [label] using hx
  have b : mass y=0 := by simpa [label] using hy
  have zero : mass (x-y)=0 := by
    unfold mass at *
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,a,b,sub_zero]
  obtain ⟨v,w,vs,ws,eq⟩ := decompose wide (x-y) zero
  have matchAt : A v=A w := by
    rw [←sub_eq_zero,←map_sub,←eq,map_sub,same,sub_self]
  have get := read v w vs ws matchAt
  have sum (i j : Vec E) : part S (i-j)=part S i-part S j := by
    simp only [part,Pi.sub_apply,Finset.sum_sub_distrib]
  rw [←sub_eq_zero,←sum,eq,sum,get,sub_self]

def both (w : Book E) (S : Finset (Slot E)) :=
  reads (signal w.first) S ∧ reads (signal w.second) S

theorem excess {w : Book E} {S U : Finset (Slot E)}
    (i j k : Slot E) (si : i∈S) (sj : j∉S) (sk : k∉S)
    (ui : i∈U) (uj : j∈U) (uk : k∉U)
    (wide : 2≤E) (bits : 4*E≤q) (ok : Accurate w q)
    (one : both w S) (two : both w U) :
    q*2^E < w.total q :=
  StopCross.two_cuts i j k si sj sk ui uj uk (by omega) bits ok
    ⟨extend wide _ _ one.1,extend wide _ _ one.2⟩
    ⟨extend wide _ _ two.1,extend wide _ _ two.2⟩

end
end FinalWeave.MergeLimit
#print axioms FinalWeave.MergeLimit.decompose
#print axioms FinalWeave.MergeLimit.extend
#print axioms FinalWeave.MergeLimit.excess
