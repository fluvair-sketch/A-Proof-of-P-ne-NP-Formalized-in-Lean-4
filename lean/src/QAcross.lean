import QRate
import MSharp

/-! All cuts and actual execution times. Each pair of comparable
records requires a real collision on at least one of the two crossed
inputs. The direction can depend on the runs and on the cut. -/
namespace KnotRoundTrip.Next.Inside
open PNP.ClockBridge
open Finset
open scoped Classical
noncomputable section
namespace Comparisons
variable {k c : ℕ} {P : OneHead} {time : Data k → ℕ}

def count {A : Type} [Fintype A] (R : A → A → Prop) :=
  ∑ u, ∑ v, if R u v then (1:ℕ) else 0

theorem bound {A : Type} [Fintype A] {s : ℕ}
    (f : A → List (Fin s)) (R : A → A → Prop)
    (h : ∀ i j, Coding.comparable f i j → i=j ∨ R i j ∨ R j i) :
    Coding.entries f≤Fintype.card A+2*count R := by
  have q (i j : A) :
      (if Coding.comparable f i j then (1:ℕ) else 0) ≤
      (if j=i then 1 else 0)+(if R i j then 1 else 0)+(if R j i then 1 else 0) := by
    split
    · rename_i yes
      rcases h i j yes with a|a|a
      · rw [ite_eq_left a.symm];omega
      · rw [ite_eq_left a];omega
      rw [ite_eq_left a];omega
    exact Nat.zero_le _
  have p := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => q i j
  simp only [Coding.entries,Coding.degree,Coding.near,card_filter]
  apply p.trans_eq
  have each (i : A) : (∑ j : A, if j=i then (1:ℕ) else 0)=1 := by simp
  have flip : (∑ i,∑ j, if R j i then (1:ℕ) else 0)=count R := sum_comm
  simp only [sum_add_distrib,each,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    mul_one,flip,count,two_mul,add_assoc]

def reports (P : OneHead) (w : Data k → Data k → W) (d : Fin c → ℤ) (time : Data k → ℕ)
    (i : Fin c) (u : Data k) := Tape.trail P (d i) (time u) (P.start (w u u))

theorem lower (w : Data k → Data k → W) (d : Fin c → ℤ) (distinct : Function.Injective d)
    (mix : ∀ u v i, Tape.Mix P (d i) true (P.start (w u u))
      (P.start (w v v)) (P.start (w u v)))
    (accept : ∀ u, Tape.accepts P (P.start (w u u)) (time u))
    (R : Data k → Data k → Prop)
    (forced : ∀ u v t, Tape.accepts P (P.start (w u v)) t → u=v ∨ R u v) :
    let n := populationSize k
    (n^2)^(n*c) ≤ (n+2*count R)^(n*c)*P.states^(∑ u,time u) := by
  let f := reports P w d time
  let n := populationSize k
  have pos : 0<P.states := Fin.pos (P.start []).control
  have side (i) (u v : Data k) (a : f i u <+: f i v) : u=v ∨ R u v ∨ R v u := by
    rcases Tape.initial_splice (mix u v i) (mix v u i) (accept u) (accept v) a with
      ⟨t,l⟩|⟨t,r⟩
    · exact (forced u v _ l).imp_right Or.inl
    exact (forced v u _ r).imp Eq.symm Or.inr
  have each (i) : (n^2)^n ≤ (n+2*count R)^n*P.states^(Coding.spent (f i)) := by
    have h := Coding.comparison_rate (f i) pos (population k)
    have q := bound (f i) R fun u v e => e.elim (side i u v)
      (fun t => (side i v u t).imp Eq.symm Or.symm)
    rw [population] at h q
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q n))
  have p := Finset.prod_le_prod (s:=univ) (fun i _ => each i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,prod_pow_eq_pow_sum,←pow_mul (n^2) n,←pow_mul (n+2*count R) n] at p
  have cap : ∑ i, Coding.spent (f i)≤∑ u,time u := by
    unfold Coding.spent
    rw [sum_comm]
    exact sum_le_sum (fun u _ => Tape.pay P (P.start (w u u)) d distinct (time u))
  exact p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos cap))

end Comparisons
end
end KnotRoundTrip.Next.Inside
