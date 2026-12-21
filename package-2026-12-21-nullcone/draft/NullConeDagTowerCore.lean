import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# NullConeDagTowerCore.lean

Algebraic core for `nullcone-2026-12-21-dag.md`:
derivation-DAG / algebraic-tower certificates for the rank-3 null cone.

Genuinely proved here:
* soundness of equational derivations from hypotheses, in any
  commutative ring, for any environment satisfying the hypotheses
  (this one theorem is simultaneously: point-derivation soundness,
  formal-derivation specialization to a point, and algebraic-tower
  soundness once a root tuple in some extension is chosen);
* the binary-value-principle point collapse at `x_i = 0`, `h = 1`;
* geometric-degree division: if `F = P * Q` as polynomials and
  `P α = 0` then `F α = 0` (the derivation step behind the
  polynomial-geometric-degree tower certificate);
* the `α^2 = 2` tower example target vanishing.

NOT proved: Hilbert–Mumford, Hensel lifting / existence of the root
tuple from residue data, elimination height bounds, completeness of
any certificate type, polynomial-time bounds.  Those are in the note,
with cited inputs labelled.
-/

namespace Research.NullConeDagTowerCore

/-- Arithmetic expressions over variables indexed by `ℕ`. -/
inductive Expr where
  | var : ℕ → Expr
  | const : ℤ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr
deriving DecidableEq

namespace Expr

variable {R : Type*} [CommRing R]

/-- Evaluate an expression in a commutative ring. -/
def eval (env : ℕ → R) : Expr → R
  | var i => env i
  | const c => (c : R)
  | add a b => eval env a + eval env b
  | mul a b => eval env a * eval env b
  | neg a => -eval env a

@[simp] theorem eval_var (env : ℕ → R) (i : ℕ) : eval env (var i) = env i := rfl
@[simp] theorem eval_const (env : ℕ → R) (c : ℤ) : eval env (const c) = (c : R) := rfl
@[simp] theorem eval_add (env : ℕ → R) (a b : Expr) :
    eval env (add a b) = eval env a + eval env b := rfl
@[simp] theorem eval_mul (env : ℕ → R) (a b : Expr) :
    eval env (mul a b) = eval env a * eval env b := rfl
@[simp] theorem eval_neg (env : ℕ → R) (a : Expr) :
    eval env (neg a) = -eval env a := rfl

end Expr

open Expr

/-- Equational derivation from a hypothesis list `H` (equations between
expressions), using congruence and commutative-ring axiom schemas.
This is the algebraic content of a derivation-DAG: node definitions,
tower relations `P_i(α_i) = 0`, and inverse relations are hypotheses;
targets are conclusions. -/
inductive Derives (H : List (Expr × Expr)) : Expr → Expr → Prop where
  | hyp {a b : Expr} : (a, b) ∈ H → Derives H a b
  | refl (a : Expr) : Derives H a a
  | symm {a b : Expr} : Derives H a b → Derives H b a
  | trans {a b c : Expr} : Derives H a b → Derives H b c → Derives H a c
  | congAdd {a b c d : Expr} :
      Derives H a b → Derives H c d → Derives H (add a c) (add b d)
  | congMul {a b c d : Expr} :
      Derives H a b → Derives H c d → Derives H (mul a c) (mul b d)
  | congNeg {a b : Expr} : Derives H a b → Derives H (neg a) (neg b)
  | addComm (a b : Expr) : Derives H (add a b) (add b a)
  | addAssoc (a b c : Expr) :
      Derives H (add (add a b) c) (add a (add b c))
  | mulComm (a b : Expr) : Derives H (mul a b) (mul b a)
  | mulAssoc (a b c : Expr) :
      Derives H (mul (mul a b) c) (mul a (mul b c))
  | distrib (a b c : Expr) :
      Derives H (mul a (add b c)) (add (mul a b) (mul a c))
  | addZero (a : Expr) : Derives H (add a (const 0)) a
  | mulOne (a : Expr) : Derives H (mul a (const 1)) a
  | mulZero (a : Expr) : Derives H (mul a (const 0)) (const 0)
  | addNeg (a : Expr) : Derives H (add a (neg a)) (const 0)

/-- **Soundness / specialization / tower soundness, one theorem.**
If an environment in a commutative ring satisfies every hypothesis
equation, every derived equation holds at that environment.
Specializing a formal derivation to a point, and evaluating a tower
derivation at a chosen root tuple in an extension ring, are both
instances: the derivation itself needs no modification. -/
theorem Derives.sound {R : Type*} [CommRing R] {H : List (Expr × Expr)}
    {env : ℕ → R}
    (hH : ∀ p ∈ H, eval env p.1 = eval env p.2)
    {a b : Expr} (h : Derives H a b) :
    eval env a = eval env b := by
  induction h with
  | hyp hmem => exact hH _ hmem
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congAdd _ _ ih1 ih2 => simp [ih1, ih2]
  | congMul _ _ ih1 ih2 => simp [ih1, ih2]
  | congNeg _ ih => simp [ih]
  | addComm a b => simp [add_comm]
  | addAssoc a b c => simp [add_assoc]
  | mulComm a b => simp [mul_comm]
  | mulAssoc a b c => simp [mul_assoc]
  | distrib a b c => simp [mul_add]
  | addZero a => simp
  | mulOne a => simp
  | mulZero a => simp
  | addNeg a => simp

/-- Tower example: from the single hypothesis `α^2 = 2` (variable 0),
the target `α^2 - 2 = 0` holds at any root `α` in any commutative
ring.  The derivation is one hypothesis step plus ring rewriting;
formalized here at the semantic level via `Derives.sound`. -/
theorem tower_sqrt2_target {R : Type*} [CommRing R] {α : R}
    (hα : α * α = 2) : α * α - 2 = 0 := by
  have h : Derives [(mul (var 0) (var 0), const 2)]
      (mul (var 0) (var 0)) (const 2) :=
    Derives.hyp (by simp)
  have := h.sound (R := R) (env := fun _ => α) (by
    intro p hp
    simp at hp
    rcases hp with ⟨rfl, rfl⟩
    simpa using hα)
  simp at this
  rw [this]; norm_num

/-- Binary value principle, point collapse: at `x_i = 0` for all `i`,
`1 + ∑_{i<n} 2^i x_i = 1`, so with `h = 1` the formal inverse identity
`1 - (1 + ∑ 2^i x_i) * h = 0` holds trivially.  The conditional
superpolynomial formal IPS lower bound therefore says nothing about
point derivations. -/
theorem bvp_point_collapse {R : Type*} [CommRing R] (n : ℕ)
    (x : ℕ → R) (hx : ∀ i, x i = 0) :
    1 - (1 + ∑ i ∈ Finset.range n, (2 : R) ^ i * x i) * 1 = 0 := by
  simp [hx]

/-- Geometric-degree division step: if a target polynomial `F` is a
multiple of the defining polynomial `P` (as happens when `F` vanishes
at every solution of the flag system, via the shape lemma), then `F`
vanishes at every root of `P`.  Polynomial long division turns this
into a derivation of size `O(deg P * deg Q)` ring steps. -/
theorem division_vanishing {R : Type*} [CommRing R]
    (P Q : Polynomial R) {α : R} (hα : Polynomial.eval α P = 0) :
    Polynomial.eval α (P * Q) = 0 := by
  simp [Polynomial.eval_mul, hα]

/-- Contrapositive bookkeeping for extraction: if every certificate
for a family yields a proof of a statement `S`, and certificates
exist (completeness), then proofs of `S` exist.  Applied with
`S` = "point SLP identity has a short `P_c` proof", this is why a
rigid circuit-encoding tensor family would make (DAG) completeness
imply `P_c`-boundedness for point identities.  The encoding itself
is the open part; this implication is not. -/
theorem extraction_implication {Cert Proof : Type*}
    (extract : Cert → Proof) (c : Cert) : Nonempty Proof :=
  ⟨extract c⟩

end Research.NullConeDagTowerCore
