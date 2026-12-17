import Mathlib.Basic.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Thomassen

/-- Canonical symmetric rigidity row of an unordered edge `e : Sym2 V` at configuration
`p : V → Fin d → ℝ`, represented as a vector in `(V × Fin d) → ℝ`.
Diagonal edges `s(u, u)` map cleanly to `0`. -/
def rigidityRow {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (e : Sym2 V) : (V × Fin d) → ℝ :=
  Sym2.lift
    ⟨fun u v xi =>
      (if xi.1 = u then p u xi.2 - p v xi.2 else 0) +
      (if xi.1 = v then p v xi.2 - p u xi.2 else 0),
     fun _ _ => by funext _; ring⟩ e

/-- A configuration `p : V → Fin d → ℝ` is in affine general position if every
injective tuple of `d + 1` vertices (in fact every subset of size `≤ d + 1`)
is affinely independent in `ℝ^d`. -/
def InGeneralPosition {V : Type*} {d : ℕ} (p : V → Fin d → ℝ) : Prop :=
  ∀ S : Finset V, S.card ≤ d + 1 → AffineIndependent ℝ (fun v : S => p v.1)

/-- The rigidity rank of a finite edge set `F` at configuration `p`. -/
noncomputable def edgeSetRigidityRank {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (fun e : F => rigidityRow p e.1)))

/-- A finite edge set `F` is infinitesimally independent at configuration `p`. -/
def IsRigidityIndepAt {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → Fin d → ℝ) (F : Finset (Sym2 V)) : Prop :=
  LinearIndependent ℝ (fun e : F => rigidityRow p e.1)

/-- A finite edge set `F` is generically `d`-independent if there exists a configuration `p`
at which its rigidity rows are linearly independent over `ℝ`. -/
def IsGenericRigidityIndep {V : Type*} [DecidableEq V] (d : ℕ)
    (F : Finset (Sym2 V)) : Prop :=
  ∃ p : V → Fin d → ℝ, IsRigidityIndepAt p F

end Thomassen
