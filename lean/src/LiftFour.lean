import LiftOne

/-!
A native obligation with no choice of selector or machine in its
statement. Only four prefixes of one exact 3-CNF occur. The fixed
answer words are 010, 101, 011, 110 around the path A+,B-,C+,A-.
-/
namespace Elevator.Ticket
open Complexity LivePairs LiveFork FixedTests SecondExchange CheckedMenu ForkCover
open PNP.PrefixLanguage (Live)
open BarrierRoundTrip
open scoped Classical
noncomputable section

def base : World := (0,false)
def group : Set World := ↑(arc base)
def entry (φ : SAT.CNF) (p : World → W) (w : World) : Query := (φ.encode,p w)

theorem four_codes :
    bits (stamp base)=[false,true,false] ∧
    bits (stamp (turn base))=[true,false,true] ∧
    bits (stamp (turn (turn base)))=[false,true,true] ∧
    bits (stamp (flip base))=[true,true,false] := by decide

structure Four (k h N : ℕ) (φ : SAT.CNF) (p : World → W) : Prop where
  three : φ.Is3CNF
  long : N≤(p base).length
  names : ∀ w∈group, Names (entry φ p w) w
  shape : ∀ u∈group, ∀ v∈group, EqualReturn.Physical (entry φ p u) (entry φ p v)
  past : ∀ u∈group, ∀ v∈group, Elevator.Context.past k h (entry φ p u) (entry φ p v)

def FourAt (k h N : ℕ) := ∃ φ p, Four k h N φ p

def cluster (φ : SAT.CNF) (p : World → W) (d : Door) (v : Venue) :=
  {q | ∃ w∈after group d v, entry φ p w=q}

def Carries (φ : SAT.CNF) (p : World → W) :=
  Set.InjOn p group ∧
  (∀ w∈group, survives (entry φ p w) w.2 ∧
    ∃ r : W, SAT.ThreeSAT.Witness φ.encode r ∧ p w ++ bits (stamp w) <+: r) ∧
  (∀ d : Door, ∃ v : Venue, v≠0 ∧
    (∀ i, HiddenPhase.dynamic (cluster φ p d v) i) ∧
    ∀ n, 0<n → ¬RingBridge.commonRing (cluster φ p d v) n)

variable {k h N : ℕ} {φ : SAT.CNF} {p : World → W}

theorem carry (a : Four k h N φ p) : Carries φ p := by
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv eq
    have same : entry φ p u=entry φ p v := Prod.ext rfl eq
    exact unique (a.names u hu) (same.symm ▸ a.names v hv)
  · intro w hw
    exact ⟨survivor (phase (a.names w hw)),((a.names w hw).2 (stamp w)).mpr rfl⟩
  · intro d
    obtain ⟨s,l,r⟩ := every_start base d
    obtain ⟨ne,wrong,_⟩ := pair_at d s
    let u : World := (d+1,s)
    let v : World := (d+2,!s)
    let S := cluster φ p d (room u d)
    have lu : entry φ p u∈S := ⟨u,⟨l,rfl⟩,rfl⟩
    have rv : entry φ p v∈S := ⟨v,⟨r,wrong.symm⟩,rfl⟩
    have mix : mixed S := by
      intro b
      rcases (by decide : ∀ x y : Bool, x=y ∨ (!x)=y) s b with a0|a1
      · exact ⟨_,lu,a0 ▸ phase (a.names u l)⟩
      · exact ⟨_,rv,a1 ▸ phase (a.names v r)⟩
    refine ⟨room u d,ne,fun i => (HiddenPhase.mixed_iff S i).mpr mix,fun n hn => ?_⟩
    rw [RingBridge.common_iff _ hn,no_common_iff]
    exact mix

theorem necessary (all : ∀ k, FourAt k 0 0) : P≠NP := by
  intro eq
  obtain ⟨c,q,ok⟩ := colour_of_eq eq
  obtain ⟨k,test⟩ := absorb q
  obtain ⟨φ,p,a⟩ := all k
  have here : base∈group := Finset.mem_insert_self _ _
  have next : turn base∈group := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have seen := congrArg Prod.fst (a.past _ here _ next [] (by decide))
  simp only [Elevator.Context.plus,List.append_nil] at seen
  have e := test (packed (entry φ p base)) (packed (entry φ p (turn base))) seen
  exact Bool.false_ne_true ((ok _ _ (phase (a.names _ here))).symm.trans
    (e.trans (ok _ _ (phase (a.names _ next)))))

theorem construct (ne : P≠NP) (k h N : ℕ) : FourAt k h N := by
  obtain ⟨F,f⟩ := Ticket.build
  obtain ⟨R,r⟩ := Elevator.build
  obtain ⟨A,t⟩ := uniform (m:=5) (by decide)
  obtain ⟨l,pass⟩ := Elevator.Context.past_level k h
  obtain ⟨j,cap⟩ := FixedTests.modulus f.fast l
  have simple : quick (fun _ : W => false) := fun i => FPPred.const (false=i)
  obtain ⟨g,trap⟩ := tension r t simple j N ∅
  obtain ⟨x,y,no⟩ := failure ne g
  obtain ⟨le,s,_⟩ := trap x y no
  let z := boardWord A x
  let p := fun w => Stars.stem (frame zero (z w))
  let φ := F (packed (root x)).length
  have src (w : World) : pairFst (z w)=packed (root x) := by
    simp only [z,boardWord,publicWord,wire,pairFst_pair]
  have e (w : World) : entry φ p w=ticket F (z w) := by
    rw [ticket,query,src]
    rfl
  have fitsAt (w : World) : promise (z w) w := promised s.real w
  refine ⟨φ,p,f.three _,?_,fun w _ => ?_,fun u _ v _ => ?_,fun u _ v _ => ?_⟩
  · change N≤(Stars.stem (frame zero (z base))).length
    rw [Stars.stem,List.length_append,BarrierRoundTrip.PanelFormula.length_candidate]
    have h := Elevator.size (fitsAt base).1 zero
    simp only [src,Elevator.width,packed,root,pair_length,List.length_nil] at h
    omega
  · rw [e];exact f.gives (fitsAt w)
  · rw [e,e]
    exact Elevator.physical F (fitsAt u).1 (fitsAt v).1 (by rw [src,src]) _ _
  · rw [e,e]
    exact pass _ _ (cap (z u) (z v) (s.raw u v))

theorem native : (∀ k, FourAt k 0 0) ↔ P≠NP :=
  ⟨necessary,fun ne k => construct ne k 0 0⟩

theorem joint :
    (∀ k h N, ∃ φ p, Four k h N φ p ∧ Carries φ p) ↔ P≠NP := by
  constructor
  · intro a
    apply necessary
    intro k
    obtain ⟨φ,p,b,_⟩ := a k 0 0
    exact ⟨_,_,b⟩
  · intro ne k h N
    obtain ⟨φ,p,b⟩ := construct ne k h N
    exact ⟨_,_,b,carry b⟩

end
end Elevator.Ticket
#print axioms Elevator.Ticket.four_codes
#print axioms Elevator.Ticket.carry
#print axioms Elevator.Ticket.native
#print axioms Elevator.Ticket.joint
