import OwnCubeShort
import OwnCubeOracle
import OwnCubeCellCode
import OwnPortMain
import OwnPortReadout

/-! Fix all machines and the scale constant before choosing a page.
The public address computation is separate from the two chooser
interfaces and the common refuter. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open Port
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section

structure Algorithm where
  fn : W → W
  k : ℕ
  M : TM k
  time : ℕ → ℕ
  power : ℕ
  run : M.ComputesInTime fn time
  poly : BigO time (·^power)

theorem install_fn {F : W → W} (h : F∈FP) : ∃ a : Algorithm, a.fn=F := by
  obtain ⟨d,k,M,t,r,p⟩ := h
  exact ⟨⟨F,k,M,t,d,r,p⟩,rfl⟩

structure Machines where
  j : ℕ
  A : TM j
  dec : fast A
  J : ℕ
  pos : 0<J
  pages : AllPages A J
  R : Algorithm
  check : Crossing.contest R.fn
  D : Algorithm
  chooses : Feedback.Native.chooses D.fn
  fav : Prefers D.fn
  F : W → W
  repr : F∈FP
  allCases : Implicit.ForEach F
  B : Algorithm
  program : Implicit.Program B.fn F
  principal : W → W
  fp : principal∈FP
  outer : Public.outerWord principal∈FP
  selects : ∀ p, (principal p).length≤p.length^3 ∧
    (p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (principal p))
  locator : Public.selected R.fn principal∈FP
  width : ∀ p, (Public.selected R.fn principal p).length≤Shore.width p
  printed : ∀ q : Polynomial ℕ, Coast.Contract Shore.dom Shore.body Shore.width q →
    Public.innerWord q (Public.selected R.fn principal)∈FP ∧
    ∀ p, Public.Located principal (Public.selected R.fn principal) q p
  reader : PNP.Transfer.Reader
  test : Fill.solvesAll reader

theorem install (s : Supply) : Nonempty Machines := by
  have collapse := Source.supply ⟨s⟩
  obtain ⟨j,A,R,_,ordinary⟩ := Port.source s
  obtain ⟨d,t,run,poly⟩ := ordinary.decides
  obtain ⟨J,pos,scaleOk⟩ := scale A run poly
  obtain ⟨D,fp,pick,fav⟩ := prefer collapse
  obtain ⟨F,h,all⟩ := Implicit.choose collapse
  obtain ⟨B,price,law⟩ := Implicit.uniform h
  obtain ⟨G,gfp,outer,selects,any⟩ := Public.locator_fp collapse
  obtain ⟨loc,width,print⟩ := any R ordinary.search ordinary.honest
  obtain ⟨r,eqr⟩ := install_fn ordinary.search
  obtain ⟨z,eqz⟩ := install_fn fp
  obtain ⟨b,eqb⟩ := install_fn price
  obtain ⟨q,truth⟩ := Fill.reader_exists
  subst R D B
  exact ⟨⟨j,A,ordinary.decides,J,pos,scaleOk,r,ordinary.honest,z,pick,fav,F,h,all,
    b,law,G,gfp,outer,selects,loc,width,print,q,truth⟩⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.install
