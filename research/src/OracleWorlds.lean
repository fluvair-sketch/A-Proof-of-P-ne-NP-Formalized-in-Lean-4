import OracleFixed
import OracleLocked

/-! Relativized comparison with an arbitrary prescribed public part.
The two extensions even agree on identically clocked full runs
for every language in the existential class of the common base. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Complexity.SAT

theorem literal (A : BooleanOracle) : P⊆det A := by
  intro L h
  obtain ⟨d,r,M,T,v,b⟩ := Set.mem_iUnion.mp h
  exact ⟨r,d,M.toOracleTM,T,b,(TM.toOracleTM_decidesInTime_iff M A L T).mpr v⟩

theorem plain (A : BooleanOracle) : NP⊆nondet A := by
  intro L h
  obtain ⟨g,c,b⟩ := ThreeSAT.NPHard_language L h
  obtain ⟨p,m⟩ := Cobham.output_length_poly_of_mem_FP c
  let G := fun q => pair (g (pairFst q)) (pairSnd q)
  have f : G∈FP := mem_FP_pair (mem_FP_comp pairFst_mem_FP c) pairSnd_mem_FP
  refine ⟨_,literal A ThreeSAT.pairLang_witness_mem_P,G,f,0,p+1,fun x => ?_⟩
  simp only [G,b,ThreeSAT.mem_language_iff_witness,pairFst_pair,pairSnd_pair,
    mem_pairLang_pair,Polynomial.eval_zero,Polynomial.eval_add,Polynomial.eval_one]
  refine ⟨?_,fun ⟨w,_,_,t⟩ => ⟨w,t⟩⟩
  rintro ⟨w,u⟩
  exact ⟨w,Nat.zero_le _,(ThreeSAT.witness_length_le _ _ u).trans (Nat.add_le_add_right (m _) 1),u⟩

def common (A B : BooleanOracle) (L : Language) :=
  ∃ f∈FP, (∀ x : W, A (f x)=B (f x)) ∧ (∀ x : W, A (f x)=true ↔ x∈L) ∧
    sameTrace A B L f

theorem via {U A B : BooleanOracle} (a : ∀ w, A (false::w)=U w)
    (b : ∀ w, B (false::w)=U w) {L : Language} (h : L∈reducible U) :
    common A B L := by
  obtain ⟨f,p,k⟩ := h
  let g := fun x => false::f x
  have d : g∈FP := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) p
  have one (x) : A (g x)=true ↔ x∈L := by change A (false::f x)=true ↔ _;rw [a];exact k x
  have two (x) : B (g x)=true ↔ x∈L := by change B (false::f x)=true ↔ _;rw [b];exact k x
  exact ⟨g,d,fun x => (a _).trans (b _).symm,one,shared d one two⟩

structure Worlds (U C A B : BooleanOracle) : Prop where
  root : ∀ w, C (false::w)=U w
  first : ∀ w, A (false::w)=C w
  second : ∀ w, B (false::w)=C w
  base : det C=nondet C
  plus : det A=nondet A
  minus : det B≠nondet B
  strict : ∃ L, L∈nondet B ∧ Lᶜ∈nondet B ∧ L∉det B
  replay : ∀ L∈nondet C, common A B L

theorem worlds (U : BooleanOracle) :
    ∃ C A B, Worlds U C A B := by
  let C := build U
  obtain ⟨B,L,h,p,q,v,t⟩ := minus C
  have r : ∀ L∈nondet C, common (build C) B L :=
    fun L z => via (public_read C) h (show L∈reducible C by rw [←(positive U).2];exact z)
  exact ⟨C,build C,B,public_read _,public_read _,h,(positive _).1,(positive _).1,
    t,⟨L,p,q,v⟩,r⟩

theorem ordinary {U C A B : BooleanOracle} (p : Worlds U C A B) :
    ∀ L∈NP, common A B L := fun L v => p.replay L (plain C v)

theorem same_public {U C A B : BooleanOracle} (p : Worlds U C A B) :
    ∀ z, A (false::false::z)=U z ∧ B (false::false::z)=U z :=
  fun z => ⟨(p.first (false::z)).trans (p.root z),(p.second (false::z)).trans (p.root z)⟩

end
end KnotRoundTrip.Next.OracleControl
