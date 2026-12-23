import CoastEncode
import Mathlib.Data.Finset.Card

/-! Interface for a short, finite part of the native trace. Records
are intervals of constant content at one watched writable address. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native

structure Span where
  lo : ℕ
  hi : ℕ
  cell : Writable
  letter : Γ

structure Calendar (H : ℕ) (watch : Finset Writable)
    (ink : ℕ → Writable → Γ) (E : List Span) : Prop where
  size : E.length≤watch.card+2*H
  sound : ∀ e∈E, e.lo≤e.hi ∧ e.hi≤H ∧ e.cell∈watch ∧
    ∀ j, e.lo≤j → j≤e.hi → ink j e.cell=e.letter
  cover : ∀ j≤H, ∀ a∈watch, ∃ e∈E, e.cell=a ∧ e.lo≤j ∧ j≤e.hi

def Matches {Q : Type} (H : ℕ) (watch : Finset Writable) (ctrl : ℕ → Meta Q)
    (ink : ℕ → Writable → Γ) (t : ℕ) (m : Meta Q) (a : Addr) (v : Ink) : Prop :=
  t≤H → m=ctrl t ∧ ∀ i, a i∈watch → v i=ink t (a i)

structure Small {Q : Type} (w H : ℕ) (watch : Finset Writable) (ctrl : ℕ → Meta Q) : Prop where
  fits : H<2^w
  card : watch.card≤2*H+1
  heads : ∀ t≤H, metaAtMost (2^w-1) (ctrl t)
  loc : ∀ a∈watch, addressAtMost (2^w-1) a

end CoastlineQ.Quant.Early
