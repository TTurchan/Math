import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Lifting/Basic.lean

Skeleton for the quantum query-to-communication lifting cluster. The goal is
the lifting theorem `Q^cc (f ∘ G) ≥ c • Q f` (rungs 1–2 of the quantum-lifting
programme): the quantum communication complexity of a composed function
`f ∘ G` is at least a constant multiple of the quantum query complexity of `f`.

Starting point / citations: the pushed quantum-lifting audit set in
`~/workspace/quantum-lifting/Research/` (commit `44c07d0`), in particular
`ABDKAdversaryAudit.lean` (adversary equivalences), `LasVegasGamma2AndHighDimQSZK.lean`
(γ₂ weak duality), and `QSZKLiftingCore.lean` (QSZK/QD margin). Those files live
in a separate lake project and are NOT imported here; this cluster rebuilds the
needed notions from scratch in elementary real terms.

Scope of this file: abstract real-valued definitions only — no quantum
formalism beyond what the audit set uses, no theorems claimed yet, no `sorry`.
The γ₂-style bound below is an elementary weight-matrix surrogate: the
factorization-norm (spectral) formulation of γ₂ is a later rung.
-/

namespace Lifting

/-- Query inputs: `n`-bit strings, as functions `Fin n → Bool`. -/
abbrev QueryInput (n : ℕ) : Type := Fin n → Bool

/-- An abstract adversary weight matrix: a real-valued function of pairs of
query inputs. -/
abbrev AdversaryWeight (n : ℕ) : Type := QueryInput n → QueryInput n → ℝ

/-- Admissibility conditions on an adversary weight matrix `Γ` for a Boolean
function `f`: weights vanish on pairs with equal output, are nonnegative, and
have row sums at most `1` (the usual normalization). -/
def AdmissibleAdversary {n : ℕ} (f : QueryInput n → Bool) (Γ : AdversaryWeight n) :
    Prop :=
  (∀ x y, f x = f y → Γ x y = 0) ∧
    (∀ x y, 0 ≤ Γ x y) ∧
    (∀ x, ∑ y, Γ x y ≤ 1)

/-- The total weight of an adversary matrix. -/
noncomputable def adversaryValue {n : ℕ} (Γ : AdversaryWeight n) : ℝ :=
  ∑ x, ∑ y, Γ x y

/-- The γ₂-style adversary bound for `f`, as a real-valued supremum of total
weights over admissible adversary matrices. This is the elementary surrogate
used at rungs 1–2; the factorization-norm form of γ₂ is deferred. -/
noncomputable def gamma2Bound {n : ℕ} (f : QueryInput n → Bool) : ℝ :=
  sSup { v : ℝ | ∃ Γ : AdversaryWeight n, AdmissibleAdversary f Γ ∧ v = adversaryValue Γ }

/-- The inner-product gadget `IPₙ`: the parity of the bitwise AND of `x` and `y`,
as a Boolean. -/
def ipGadget (n : ℕ) (x y : QueryInput n) : Bool :=
  decide ((Finset.univ.filter fun i => (x i && y i) = true).card % 2 = 1)

end Lifting
