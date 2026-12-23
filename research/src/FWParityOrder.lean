import FWParityTime

/-! A returned candidate has one exact last admissible prefix.
    A simulated round trip and the actual list update behave differently. -/
namespace FinalWeave.Parity
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees widthOK pack)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R g : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

variable {i k : ℕ} {gate : Three.Gate} {m : ℕ} {M : TM m} {U : ℕ → ℕ}

theorem expires (a : Trail.Final F H p n T) (early : i<n)
    (one : Alone p T c (failure F H p i)) (cap : k≤n) :
    agrees p c (log F H p k).tests ↔ k ≤ i := by
  have older : failure F H p i∈(log F H p k).tests ↔ i<k := by
    rw [a.mem cap]
    refine ⟨?_,fun lt => ⟨i,lt,rfl⟩⟩
    rintro ⟨t,lt,eq⟩
    have same : (⟨t,lt.trans_le cap⟩ : Fin n) = ⟨i,early⟩ := a.different eq
    have eqIdx : t=i := congrArg Fin.val same
    exact eqIdx.symm.trans_lt lt
  constructor
  · exact fun h => le_of_not_gt (fun less =>
      (one.2.2 _ one.1).mpr rfl (h.2 _ (older.mpr less)))
  intro live
  refine ⟨one.2.1,fun r hr => ?_⟩
  have inside := (a.prefixAt _ cap).2.2.sub (List.mem_toFinset.mpr hr)
  exact Classical.byContradiction fun bad =>
    live.not_gt (older.mp (((one.2.2 _ inside).mp bad) ▸ hr))

theorem index (a : Trail.Final F H p n T) (early : i<n)
    (one : Alone p T c (failure F H p i)) (hk : k<n)
    (returned : Trail.answer F H p k=c) : k=i := by
  have miss := (one.2.2 _ one.1).mpr rfl
  rw [←returned] at miss
  exact ((a.diagonal hk early).mp miss).symm

def growth (p : Bits) (F H : Bits → Bits) (n : ℕ) :=
  (∀ k<n, let a := log F H p k
    let b := log F H p (k+1)
    Trail.tick F H (a.word p)=b.word p ∧
    (b.word p).length=(a.word p).length+(2*(Shore.width p+2)+(2*p.length^3+2))) ∧
  (∀ k, log F H p (n+k)=log F H p n) ∧
  Trail.tick F H ((log F H p n).word p)=(log F H p n).word p ∧
  ¬feasible p (log F H p n).tests

theorem endpoint (a : Trail.Final F H p n T) : growth p F H n := by
  obtain ⟨_,dead,bad⟩ := Borrow.stops a
  have constant (k) : log F H p (n+k)=log F H p n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ,Trail.log,ih]
      exact dead
  refine ⟨?_,constant,?_,?_⟩
  · intro k l x y
    refine ⟨(a.rows k l).2.2.2.2,?_⟩
    obtain ⟨left,sx,_⟩ := a.prefixAt k l.le
    obtain ⟨right,sy,_⟩ := a.prefixAt (k+1) l
    unfold x y
    rw [Trail.price right,Trail.price left,sx,sy,Nat.mul_succ]
    omega
  · rw [Trail.execution (a.prefixAt n le_rfl).1]
    exact congrArg (fun L : Trail => L.word p) dead
  rintro ⟨u,size,works⟩
  obtain ⟨r,member,miss⟩ := bad u size
  exact miss (works _ member)

def middle (T : Finset Bits) (r j : Bits) := ((T.erase r).erase j).toList

theorem faces (core : FinalWeave.Cube.Core p T) (large : 3≤T.card)
    (left : Alone p T c r) (right : Alone p T e j) (ne : r≠j) :
    ∃ z, Window p (middle T r j) r j z ∧ ¬joint p (middle T r j) r j ∧
      agrees p c (middle T r j) ∧ agrees p e (middle T r j) := by
  let D := (T.erase r).erase j
  have hj : j∈T.erase r := Finset.mem_erase.mpr ⟨ne.symm,right.1⟩
  have count : D.card=T.card-1-1 := by
    rw [show D=(T.erase r).erase j from rfl,Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem left.1]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<D.card)
  have mem (k) : k∈middle T r j ↔ k≠j ∧ k≠r ∧ k∈T := by
    simp only [middle,Finset.mem_toList,Finset.mem_erase]
  have ca : agrees p c (middle T r j) := by
    refine ⟨left.2.1,fun k m => ?_⟩
    have h := (mem _).mp m
    exact Classical.byContradiction fun no => h.2.1 ((left.2.2 _ h.2.2).mp no)
  have ea : agrees p e (middle T r j) := by
    refine ⟨right.2.1,fun k m => ?_⟩
    have h := (mem _).mp m
    exact Classical.byContradiction fun no => h.1 ((right.2.2 _ h.2.2).mp no)
  refine ⟨z,⟨fun k h => core.typed k ((mem _).mp h).2.2,core.typed _ left.1,
    core.typed _ right.1,Finset.mem_toList.mpr hz,
    ⟨e,ea,Classical.byContradiction fun bad => ne ((right.2.2 r left.1).mp bad)⟩,
    ⟨c,ca,Classical.byContradiction fun bad => ne.symm ((left.2.2 j right.1).mp bad)⟩⟩,
    ?_,ca,ea⟩
  rintro ⟨v,h,pr,pj⟩
  refine core.whole ⟨v,h.1,fun k m => ?_⟩
  by_cases a : k=j
  · exact a.symm ▸ pj
  by_cases b : k=r
  · exact b.symm ▸ pr
  exact h.2 _ ((mem k).mpr ⟨a,b,Finset.mem_toList.mp m⟩)

def coexist (p : Bits) (F H : Bits → Bits) (n i : ℕ) (c e : Bits) :=
  (∀ k≤n, (agrees p c (log F H p k).tests ↔ k≤n-1) ∧
    (agrees p e (log F H p k).tests ↔ k ≤ i)) ∧
  (∀ k<n, (Trail.answer F H p k=c → k=n-1) ∧ (Trail.answer F H p k=e → k=i)) ∧
  ¬∃ k, k+2<n ∧ Trail.answer F H p k=c ∧ Trail.answer F H p (k+2)=c

theorem two_codes (a : Trail.Final F H p n T) (lt : i<n-1)
    (last : Alone p T c (failure F H p (n-1))) (old : Alone p T e (failure F H p i)) :
    coexist p F H n i c e := by
  have l : n-1<n := by omega
  have b : i<n := by omega
  refine ⟨fun _ cap => ⟨expires a l last cap,expires a b old cap⟩,
    fun _ cap => ⟨index a l last cap,index a b old cap⟩,?_⟩
  rintro ⟨k,room,h,_⟩
  have e := index a l last (by omega : k<n) h
  omega

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.expires
#print axioms FinalWeave.Parity.index
#print axioms FinalWeave.Parity.endpoint
#print axioms FinalWeave.Parity.faces
#print axioms FinalWeave.Parity.two_codes
