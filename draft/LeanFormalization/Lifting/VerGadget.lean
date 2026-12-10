import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Lifting/VerGadget.lean

The VER gadget and its versatility properties, from Anshu–Ben-David–Kundu,
arXiv:2012.03415, §3.1 (used by Theorem 15 there).

`VER : {0,1}² × {0,1}² → {0,1}` is defined by `VER(x, y) = 1` iff
`x + y ≡ 2 or 3 (mod 4)`, where `x, y ∈ {0, 1, 2, 3}` are 2-bit numbers.
It is *versatile*, meaning:

1. Flippability: a local operation flips the output (adding `2 mod 4` to
   one input negates `VER`).
2. Random self-reducibility: shared randomness generates a uniformly random
   input with the same `VER`-value. Here this is proved in counting form:
   an explicit 8-element family of permutation-pairs hits every element of
   the fibre `VER⁻¹(VER x y)` exactly once, and each fibre has card `8`.
3. Non-triviality: `VER` contains `AND₂` as a sub-function (on
   `{0, 1} × {0, 1}`) and hence `OR₂` (on `{1, 2} × {1, 2}`).

Honest scope note: these are the gadget-side facts used by Theorem 15 of
arXiv:2012.03415. They do NOT by themselves prove any lifting theorem —
the information-cost side (quantum information cost, QIC chain rules,
the `QICZ(G) > 0` obstruction) is a separate file, and the lifting
theorem itself is conditional / open as recorded in `PROGRESS.md`.
Everything in this file is finite (`Fin 4`), so every proof is by
`decide` (or by assembling `decide` proofs); every theorem is fully
proved, with no placeholders.
-/

namespace Lifting

/-- The VER gadget of Anshu–Ben-David–Kundu (arXiv:2012.03415, §3.1):
`VER(x, y) = 1` iff `x + y ≡ 2 or 3 (mod 4)`. -/
def verGadget (x y : Fin 4) : Bool :=
  decide ((x.val + y.val) % 4 = 2 ∨ (x.val + y.val) % 4 = 3)

/-- Flippability: adding `2 mod 4` to the first input negates `VER`. -/
theorem ver_flippable : ∀ x y : Fin 4, verGadget (x + 2) y = !verGadget x y := by
  decide

/-- Non-triviality, AND side: on `{0, 1} × {0, 1}`, `VER` is `AND₂`
(the only `1` is at `(1, 1)`, where the sum is `2`). -/
theorem ver_contains_and : ∀ x y : Fin 4,
    x ∈ ({0, 1} : Finset (Fin 4)) → y ∈ ({0, 1} : Finset (Fin 4)) →
      verGadget x y = decide (x.val = 1 ∧ y.val = 1) := by
  decide

/-- Non-triviality, OR side: on `{1, 2} × {1, 2}`, `VER` is `OR₂` with
`1` read as true and `2` as false (the only `0` is at `(2, 2)`, where
the sum is `0 mod 4`). This is the `OR₂` obtained from `AND₂` by
flippability. -/
theorem ver_contains_or : ∀ x y : Fin 4,
    x ∈ ({1, 2} : Finset (Fin 4)) → y ∈ ({1, 2} : Finset (Fin 4)) →
      verGadget x y = decide (x.val = 1 ∨ y.val = 1) := by
  decide

/-- Alice's side of the random-self-reducibility permutation-pair, indexed
by `ε ∈ {+1, -1}` (as a `Bool`: `true = +1`, `false = -1`) and a shift
`a : Fin 4`: `σ_A(x) = x + a` if `ε = +1`, and `σ_A(x) = -x + a` if
`ε = -1`. -/
def verPermA (ε : Bool) (a : Fin 4) (x : Fin 4) : Fin 4 :=
  if ε then x + a else -x + a

/-- Bob's side of the random-self-reducibility permutation-pair:
`σ_B(y) = y - a` if `ε = +1`, and `σ_B(y) = -y + (1 - a)` if `ε = -1`. -/
def verPermB (ε : Bool) (a : Fin 4) (y : Fin 4) : Fin 4 :=
  if ε then y - a else -y + (1 - a)

/-- The permutation-pair preserves the `VER`-value pointwise: for
`ε = +1` the pair-sum `x + y` is preserved; for `ε = -1` the sum maps
`t ↦ 1 - t`, swapping `0 ↔ 1` and `2 ↔ 3`, so the `VER`-value class
`{2, 3}` vs `{0, 1}` is preserved. -/
theorem ver_perm_preserves : ∀ (ε : Bool) (a x y : Fin 4),
    verGadget (verPermA ε a x) (verPermB ε a y) = verGadget x y := by
  decide

/-- The fibre of a gadget `G` above the value at `(x, y)`: all pairs with
the same `G`-value. -/
def verFiberOf (G : Fin 4 → Fin 4 → Bool) (x y : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p => G p.1 p.2 = G x y)

/-- The fibre of `VER` above the value at `(x, y)`: all pairs with the
same `VER`-value. -/
def verFiber (x y : Fin 4) : Finset (Fin 4 × Fin 4) :=
  verFiberOf verGadget x y

/-- The image of the 8-element family of permutation-pairs
`(ε, a) ∈ Bool × Fin 4` applied to `(x, y)`. -/
def verRSRImage (x y : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image
    (fun p : Bool × Fin 4 => (verPermA p.1 p.2 x, verPermB p.1 p.2 y))

/-- Every `VER`-fibre has card `8`: exactly half of the 16 pairs have
`VER = 0` and half have `VER = 1`. (Proved by `decide`: this is a
statement about a natural number, the card, which kernel-reduces;
`decide` on `Finset` equality itself does not reduce, so the equality
below is proved from this and the next two lemmas instead.) -/
theorem ver_fiber_card : ∀ x y : Fin 4, (verFiber x y).card = 8 := by
  decide

/-- For fixed `(x, y)`, the map `(ε, a) ↦ (σ_A(x), σ_B(y))` is injective:
`ε` is recovered from the pair-sum (`t` vs `1 - t`, which are never
equal mod 4), and then `a` is recovered from `σ_A(x)`. -/
theorem ver_rsr_injective : ∀ x y : Fin 4,
    Function.Injective
      (fun p : Bool × Fin 4 => (verPermA p.1 p.2 x, verPermB p.1 p.2 y)) := by
  decide

/-- The image of the 8 permutation-pairs has card `8`, by injectivity
and `|Bool × Fin 4| = 8`. -/
theorem ver_rsr_image_card : ∀ x y : Fin 4, (verRSRImage x y).card = 8 := by
  intro x y
  rw [verRSRImage, Finset.card_image_of_injective _ (ver_rsr_injective x y)]
  simp

/-- The image is contained in the fibre, by `ver_perm_preserves`. -/
theorem ver_rsr_subset : ∀ x y : Fin 4, verRSRImage x y ⊆ verFiber x y := by
  intro x y p hp
  obtain ⟨⟨ε, a⟩, -, h⟩ := Finset.mem_image.mp hp
  rw [← h]
  simp only [verFiber, verFiberOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ver_perm_preserves ε a x y

/-- Random self-reducibility, in counting form: for every `(x, y)`, the
image of the 8 permutation-pairs is exactly the fibre
`VER⁻¹(VER x y)`, and both have card `8` — so a uniformly random
`(ε, a)` gives a uniformly random input with the same `VER`-value,
each fibre element hit exactly once. Proved from
`ver_rsr_subset` plus the two card computations, since `decide`
does not reduce `Finset` equality (it is `Quot`-based). -/
theorem ver_random_self_reducible : ∀ x y : Fin 4,
    verRSRImage x y = verFiber x y ∧
      (verRSRImage x y).card = 8 ∧ (verFiber x y).card = 8 := by
  intro x y
  refine ⟨?_, ver_rsr_image_card x y, ver_fiber_card x y⟩
  apply Finset.eq_of_subset_of_card_le (ver_rsr_subset x y)
  rw [ver_rsr_image_card x y, ver_fiber_card x y]

/-- Versatility of a gadget `G : Fin 4 → Fin 4 → Bool`, bundling the
three properties in the form proved above: flippability by the local
flip `x ↦ x + 2`; random self-reducibility in counting form via the
`verPermA`/`verPermB` permutation-pairs (image = fibre, both of card
`8`); non-triviality as `AND₂` on `{0, 1} × {0, 1}` and `OR₂` on
`{1, 2} × {1, 2}`. -/
def IsVersatile (G : Fin 4 → Fin 4 → Bool) : Prop :=
  (∀ x y : Fin 4, G (x + 2) y = !G x y) ∧
  (∀ x y : Fin 4,
    verRSRImage x y = verFiberOf G x y ∧
      (verRSRImage x y).card = 8 ∧ (verFiberOf G x y).card = 8) ∧
  (∀ x y : Fin 4,
    x ∈ ({0, 1} : Finset (Fin 4)) → y ∈ ({0, 1} : Finset (Fin 4)) →
      G x y = decide (x.val = 1 ∧ y.val = 1)) ∧
  (∀ x y : Fin 4,
    x ∈ ({1, 2} : Finset (Fin 4)) → y ∈ ({1, 2} : Finset (Fin 4)) →
      G x y = decide (x.val = 1 ∨ y.val = 1))

/-- `VER` is versatile (Anshu–Ben-David–Kundu, arXiv:2012.03415, §3.1). -/
theorem ver_versatile : IsVersatile verGadget :=
  ⟨ver_flippable, ver_random_self_reducible, ver_contains_and, ver_contains_or⟩

end Lifting
