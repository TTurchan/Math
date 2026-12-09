import Mathlib.Tactic

/-!
# Lemma G ⟺ Conjecture 24 — BACKLOG rank 105

Source: `busy-beaver/analysis-busy-beaver-conjecture24.md`, §§4–5.

Lemma G (general / unrestricted): for every `M` there is *any* SC
`n`-state machine `M'` with `s(M') ≥ s(M)`, no constraint relating `M'`
to `M`. The equivalence with Conjecture 24 is proved both ways below,
with no `sorry`:

* (`⇒`) Apply Lemma G to a maximizer: the resulting SC machine satisfies
  `s(M') ≥ S(n)`, hence `s(M') = S(n)` (nothing runs longer than `S(n)`),
  so it is itself an SC maximizer.
* (`⇐`) If some maximizer is SC, it witnesses Lemma G for every `M`
  (its step count is `S(n)`, which is `≥ s(M)` for every `M`).

## Precision (read this before the theorem)

The equivalence proved here is Lemma G `⟺` "for every `n`, SOME maximizer
is SC" (`SomeMaximizerSC`). That is exactly what the two directions of
the source argument establish. The "every maximizer is SC" form of
Conjecture 24 (`Conjecture24` below) is STRONGER: it implies Lemma G
(`conjecture24_implies_lemmaG`), but it does not follow from Lemma G
alone. The source's "`Lemma G ⟺ Conjecture 24`" is therefore stated
here in the "some maximizer" form, with the stronger form kept separate
and the distinction made explicit.

## First missing lemma / framework

The Turing-machine / computability framework: Turing machines (`n` states,
2 symbols), the shift function `S(n)`, maximizers, strong connectedness
of the state graph, and the facts that `S(n)` is attained (a maximizer
exists for every `n`) and is an upper bound on halting runs. None of this
exists in Mathlib in the needed form, so it is carried as explicit
hypotheses (`Machine`, `nStates`, `Halts`, `steps`, `IsSC`, `IsMaximizer`,
`S`, `hSmax`, `hMax`, `hExistsMax`) in the section below.

## Not formalizable (comment, NOT a theorem)

The meta-claim "Lemma G cannot be proved by any local transformation
argument without essentially proving C24" is NOT formalizable as stated
(it quantifies over proof methods, not machines). What IS formal is the
equivalence above plus the fact (proved in the source's §4, via the exact
repair theorem and its counterexamples) that the local transformation
lemmas fail. Likewise "read as 'obtained by local rewiring', Lemma G is
strictly stronger than C24" is a comment about a different reading of
Lemma G (with an added locality constraint), not a theorem about the
unrestricted Lemma G stated here. Conjecture 24 itself remains OPEN.
-/

section Framework

variable (Machine : Type)
variable (nStates : Machine → ℕ)
variable (Halts : Machine → Prop)
variable (steps : Machine → ℕ)
variable (IsSC : Machine → Prop)
variable (IsMaximizer : ℕ → Machine → Prop)
variable (S : ℕ → ℕ)

/-- Conjecture 24 in the "some maximizer is SC" form: for every `n`,
there exists a maximizer that is strongly connected. This is the form
for which the equivalence with Lemma G is proved below. -/
def SomeMaximizerSC (n : ℕ) : Prop :=
  ∃ M, IsMaximizer n M ∧ IsSC M

/-- Lemma G at `n` (general / unrestricted): for every halting `n`-state
machine `M` there is *any* SC `n`-state machine `M'` with
`s(M') ≥ s(M)`, no constraint relating `M'` to `M`. -/
def LemmaGAt (n : ℕ) : Prop :=
  ∀ M, nStates M = n → Halts M →
    ∃ M', nStates M' = n ∧ Halts M' ∧ IsSC M' ∧ steps M ≤ steps M'

/-- Conjecture 24 in the "every maximizer is SC" form. This is STRONGER
than `SomeMaximizerSC`; see the header comment. -/
def Conjecture24 : Prop :=
  ∀ n M, IsMaximizer n M → IsSC M

/- `S(n)` is the maximum: no halting `n`-state machine runs longer. -/
variable (hSmax : ∀ n M, nStates M = n → Halts M → steps M ≤ S n)

/- A machine is a maximizer exactly when it is a halting `n`-state
machine running exactly `S(n)` steps. -/
variable (hMax : ∀ n M, IsMaximizer n M ↔
  nStates M = n ∧ Halts M ∧ steps M = S n)

/- A maximizer exists for every `n` (the maximum is attained: there are
only finitely many `n`-state machines). -/
variable (hExistsMax : ∀ n, ∃ M, IsMaximizer n M)

include hSmax hMax hExistsMax in
/-- Lemma G `⟺` "for every `n`, some maximizer is SC" (source §4).
* (`⇒`) Apply Lemma G to a maximizer `M⋆`: the resulting SC machine `M'`
  satisfies `s(M') ≥ s(M⋆) = S(n)`, and `s(M') ≤ S(n)` by `hSmax`, so
  `s(M') = S(n)` and `M'` is an SC maximizer.
* (`⇐`) If some maximizer `M⋆` is SC, it witnesses Lemma G for every `M`:
  `s(M) ≤ S(n) = s(M⋆)`. -/
theorem lemmaG_iff_someMaximizerSC :
    (∀ n, @LemmaGAt Machine nStates Halts steps IsSC n) ↔ (∀ n, @SomeMaximizerSC Machine IsSC IsMaximizer n) := by
  constructor
  · intro hG n
    obtain ⟨Mstar, hMstar⟩ := hExistsMax n
    obtain ⟨hMstar_n, hMstar_halt, hMstar_steps⟩ := (hMax n Mstar).mp hMstar
    obtain ⟨M', hM'_n, hM'_halt, hM'_sc, hM'_steps⟩ :=
      hG n Mstar hMstar_n hMstar_halt
    have hM'_le : steps M' ≤ S n := hSmax n M' hM'_n hM'_halt
    have hge : S n ≤ steps M' := by
      rw [← hMstar_steps]
      exact hM'_steps
    exact ⟨M', (hMax n M').mpr ⟨hM'_n, hM'_halt, le_antisymm hM'_le hge⟩,
      hM'_sc⟩
  · intro hC n M hnM hhaltM
    obtain ⟨Mstar, hMstar_max, hMstar_sc⟩ := hC n
    have hMstar_steps : steps Mstar = S n := ((hMax n Mstar).mp hMstar_max).2.2
    have hle : steps M ≤ S n := hSmax n M hnM hhaltM
    exact ⟨Mstar, ((hMax n Mstar).mp hMstar_max).1,
      ((hMax n Mstar).mp hMstar_max).2.1, hMstar_sc, by
        rw [hMstar_steps]
        exact hle⟩

include hSmax hMax hExistsMax in
/-- The stronger form of Conjecture 24 ("every maximizer is SC") implies
Lemma G: any maximizer witnesses it for every `M`. (The converse does
not hold for this stronger form; see the header comment.) -/
theorem conjecture24_implies_lemmaG
    (hC24 : ∀ n M, IsMaximizer n M → IsSC M) :
    ∀ n, @LemmaGAt Machine nStates Halts steps IsSC n := by
  intro n M hnM hhaltM
  obtain ⟨Mstar, hMstar⟩ := hExistsMax n
  have hMstar_steps : steps Mstar = S n := ((hMax n Mstar).mp hMstar).2.2
  have hle : steps M ≤ S n := hSmax n M hnM hhaltM
  exact ⟨Mstar, ((hMax n Mstar).mp hMstar).1,
    ((hMax n Mstar).mp hMstar).2.1, hC24 n Mstar hMstar, by
      rw [hMstar_steps]
      exact hle⟩

end Framework
