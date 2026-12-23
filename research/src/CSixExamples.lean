import CSixBits

namespace KnotRoundTrip.Next.Six
open PNP.TriangleSimulation

set_option maxRecDepth 24576 in
set_option maxHeartbeats 20000000 in
theorem finite :
    ∀ a b c d e : Bool,
      calcBits seed (Pair.word false [a,b,c,d,e])=ink 5 ∧
      calcBits seed (Pair.word true [a,b,c,d,e])=ink 0 := by
  decide +kernel

theorem all_tails {s : Word} (size : s.length=5) :
    p.answer (Pair.word false s)=5 ∧ p.answer (Pair.word true s)=0 := by
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,t⟩⟩⟩⟩⟩⟩ <;> simp at size
  have t := finite a b c d e
  exact ⟨certify seed _ 5 t.1,certify seed _ 0 t.2⟩

theorem separates {s : Word} (size : s.length=5) (k : ℕ) (high : 6≤k) :
    LivePairs.view k (Pair.ask false s) ≠ LivePairs.view k (Pair.ask true s) := by
  intro eq
  have mem : p∈inventory k := mem_inventory.mpr (by
    change (0<1 ∧ 1≤k) ∧ 0<6 ∧ 6≤k;omega)
  obtain ⟨read,h⟩ := signature_component mem
  have hit := (h (Pair.word false s)).symm.trans ((congrArg read eq).trans (h (Pair.word true s)))
  rw [(all_tails size).1,(all_tails size).2] at hit
  contradiction


def mixed (j : Fin 5) : Q := if j=1 then 1 else if j=4 then 2 else 0

def tape3 (i j : Fin 3) : Word := Peak.tape i j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem four :
    calcBits mixed (tape3 0 0)=ink 4 ∧ calcBits mixed (tape3 0 2)=ink 4 ∧
    calcBits mixed (tape3 1 0)=ink 1 ∧ calcBits mixed (tape3 1 2)=ink 4 := by
  decide +kernel

theorem broken :
    let run := fun i j => (sensor mixed).answer (tape3 i j)
    run 0 0=run 0 2 ∧ run 1 0≠run 1 2 := by
  obtain ⟨a,b,c,d⟩ := four
  exact ⟨(certify _ _ _ a).trans (certify _ _ _ b).symm,by
    dsimp only
    rw [certify _ _ _ c,certify _ _ _ d];decide⟩

theorem outside : ¬Compare.Eligible (sensor mixed) := by
  rintro ⟨d,sm|w|sink|r⟩
  · exact (by decide : ¬6≤2) sm
  · exact broken.2 (Compare.across _ d (.inl w) (x:=Peak.source (0 : Fin 3))
      (y:=Peak.source (1 : Fin 3)) (u:=Peak.addr (0 : Fin 3)) (v:=Peak.addr (2 : Fin 3))
      (by rw [Peak.length,Peak.length]) (by rw [Peak.width,Peak.width]) broken.1)
  · exact broken.2 (Compare.absorbed _ d sink _ _ _ _)
  · change Rack op at r
    exact laws.2.2.2 (r.medial 0 1 2 1)

end KnotRoundTrip.Next.Six
