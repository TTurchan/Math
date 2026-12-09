-- ExactRepair.lean
--
-- BACKLOG rank 8: the exact-repair theorem (source:
-- `busy-beaver/analysis-busy-beaver-conjecture24.md`, §4).
--
-- For a halting machine, the taken transitions' SCCs form a chain ending
-- in the final SCC C_m. Behaviour-preserving rewiring can make the
-- machine's state graph strongly connected iff C_m is not "sealed"
-- (contains a state with an untaken transition). Verified with 0
-- disagreements on all 6,384,320 halting non-SC machines at n = 2, 3.
--
-- What is proved here: the necessity direction (a sealed final SCC cannot
-- be repaired), the decidable SCC / sealed / repair predicates on finite
-- transition tables, the small cases M2 (unrepairable) and a 2-state
-- repairable example, and the enumeration count identities.
-- What is NOT proved here: the sufficiency direction (its construction is
-- carried as the explicit `RepairRoute` hypothesis, with a sorry + TODO),
-- and the 6,384,320-machine enumeration itself (sorry + TODO: kernel
-- `decide` cannot do it at that scale).
--
-- Conjecture 24 itself remains OPEN; this file is only the exact-repair
-- theorem, which closes the exact-rewiring proof route for it.
--
-- Core Lean 4.36.0, NO imports. No ring / linarith / nlinarith, no
-- Nat.log. Every sorry carries a `-- TODO (step 2):` comment.

-- A transition entry: what to write, which way to move, and the next
-- state (none = halt). States are natural numbers, 0 = A, 1 = B, ...
structure Entry where
  write : Bool
  left : Bool
  next : Option Nat

-- The state-graph edges of a transition table: one edge (s, t) for each
-- (state, symbol) whose next state is t. The halt transition points
-- nowhere and contributes no edge.
def tableEdges (tab : Nat → Bool → Entry) (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun s =>
    [false, true].filterMap fun b =>
      match (tab s b).next with
      | some t => some (s, t)
      | none => none

-- One reachability step: keep everything seen and add every target of an
-- edge out of a seen state.
def step (edges : List (Nat × Nat)) (seen : List Nat) : List Nat :=
  seen ++ edges.filterMap fun p => if p.1 ∈ seen then some p.2 else none

-- `reachIter k edges seen`: the states reachable from `seen` in at most
-- `k` steps. Iterating `n` times suffices for paths in an `n`-state graph.
def reachIter : Nat → List (Nat × Nat) → List Nat → List Nat
  | 0, _, s => s
  | k + 1, e, s => reachIter k e (step e s)

def reachable (edges : List (Nat × Nat)) (n a b : Nat) : Prop :=
  b ∈ reachIter n edges [a]

-- Decidable (Bool) form of reachability, for the small checks below.
def reachableB (edges : List (Nat × Nat)) (n a b : Nat) : Bool :=
  decide (b ∈ reachIter n edges [a])

def stronglyConnected (edges : List (Nat × Nat)) (n : Nat) : Prop :=
  ∀ a, a < n → ∀ b, b < n → reachable edges n a b

-- Decidable strong connectedness: every state in `List.range n` reaches
-- every other. This is the decidable SCC predicate on finite tables,
-- composed with `tableEdges` above.
def stronglyConnectedB (edges : List (Nat × Nat)) (n : Nat) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => reachableB edges n a b

theorem scB_to_sc {edges : List (Nat × Nat)} {n : Nat}
    (h : stronglyConnectedB edges n = true) : stronglyConnected edges n := by
  intro a ha b hb
  have h1 := h
  simp only [stronglyConnectedB, List.all_eq_true, List.mem_range] at h1
  have h3 := h1 a ha b hb
  -- `of_decide_eq_true` cannot see through the `reachable` def to find
  -- the `Decidable` instance, so state the membership form explicitly.
  have h4 : b ∈ reachIter n edges [a] := of_decide_eq_true h3
  exact h4

-- A state is flexible if it has an untaken transition. `flexible` is
-- supplied by the simulator (which transitions fired); it is not computed
-- from the table here, since "taken" is a property of an execution trace.
-- `sealed final flexible` is true iff the final SCC contains no flexible
-- state, i.e. iff C_m is sealed in the note's terminology.
def sealed (final : List Nat) (flexible : Nat → Bool) : Bool :=
  final.all fun s => !flexible s

-- Behaviour-preserving rewiring: add edges, each starting at a flexible
-- state (rewiring a state's untaken transition only changes edges out of
-- that state), so that the resulting graph is strongly connected.
def canRepair (taken : List (Nat × Nat)) (flexible : Nat → Bool) (n : Nat) : Prop :=
  ∃ added : List (Nat × Nat),
    (∀ p ∈ added, flexible p.1 = true) ∧ stronglyConnected (taken ++ added) n

theorem step_subset {edges : List (Nat × Nat)} {final : List Nat} {seen : List Nat}
    (hseen : ∀ x ∈ seen, x ∈ final)
    (hsink : ∀ a ∈ final, ∀ b, (a, b) ∈ edges → b ∈ final) :
    ∀ x ∈ step edges seen, x ∈ final := by
  intro x hx
  simp only [step, List.mem_append, List.mem_filterMap] at hx
  rcases hx with hx | ⟨p, hp, hpx⟩
  · exact hseen x hx
  · by_cases h1 : p.1 ∈ seen
    · have hpx2 : p.2 = x := by
        have hpx' := hpx
        simp [h1] at hpx'
        exact hpx'
      subst hpx2
      exact hsink p.1 (hseen p.1 h1) p.2 hp
    · simp [h1] at hpx

theorem reachIter_subset {edges : List (Nat × Nat)} {final : List Nat} (k : Nat)
    (seen : List Nat) (hseen : ∀ x ∈ seen, x ∈ final)
    (hsink : ∀ a ∈ final, ∀ b, (a, b) ∈ edges → b ∈ final) :
    ∀ x ∈ reachIter k edges seen, x ∈ final := by
  induction k generalizing seen with
  | zero => exact hseen
  | succ k ih =>
    exact ih (step edges seen) (step_subset hseen hsink)

-- No escape from a sealed sink: in the rewired graph, everything reachable
-- from a state of a sealed sink SCC stays inside it.
theorem no_escape {taken added : List (Nat × Nat)} {flexible : Nat → Bool}
    {final : List Nat} {fin : Nat} (k : Nat)
    (hfin : fin ∈ final)
    (hsink : ∀ a ∈ final, ∀ b, (a, b) ∈ taken → b ∈ final)
    (hseal : ∀ s ∈ final, flexible s = false)
    (hadded : ∀ p ∈ added, flexible p.1 = true) :
    ∀ x ∈ reachIter k (taken ++ added) [fin], x ∈ final := by
  refine reachIter_subset k [fin] ?_ ?_
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact hfin
  · intro a ha b hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hsink a ha b hb
    · have hflex : flexible a = true := hadded (a, b) hb
      have hfalse := hseal a ha
      rw [hfalse] at hflex
      exact absurd hflex (by decide)

-- Necessity (proved): a sealed final SCC cannot be repaired. Any path from
-- C_m outward must start with an added edge leaving C_m, and added edges
-- start at flexible states, of which a sealed C_m has none.
theorem exact_repair_necessity {taken : List (Nat × Nat)} {flexible : Nat → Bool}
    {n : Nat} {final : List Nat} {fin outside : Nat}
    (hfin : fin ∈ final) (hfinN : fin < n) (hout : outside < n)
    (houtF : outside ∉ final)
    (hsink : ∀ a ∈ final, ∀ b, (a, b) ∈ taken → b ∈ final)
    (hseal : sealed final flexible = true) :
    ¬ canRepair taken flexible n := by
  intro hrep
  obtain ⟨added, hadded, hsc⟩ := hrep
  have hseal' : ∀ s ∈ final, flexible s = false := by
    intro s hs
    have h2 : (!flexible s) = true := by
      have h3 : final.all (fun s => !flexible s) = true := hseal
      exact List.all_eq_true.mp h3 s hs
    cases hfx : flexible s <;> simp_all
  have hreach : reachable (taken ++ added) n fin outside := hsc fin hfinN outside hout
  have hmem : outside ∈ final :=
    no_escape n hfin hsink hseal' hadded outside hreach
  exact houtF hmem

-- A list of states whose consecutive steps are all taken edges or jumps
-- out of flexible states (the jumps are the rewiring).
def stepsOk (R : Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => R x y ∧ stepsOk R (y :: rest)

-- The note's sufficiency construction, made explicit as a hypothesis: a
-- route from a flexible state `s` in the final SCC back to A = 0, whose
-- steps are taken edges or flexible jumps, together with the chain facts
-- the construction needs (every state reaches `s` in the taken graph or
-- lies on the route; every state is reachable from A in the taken graph
-- or lies on the route; A reaches `s`).
def RepairRoute (taken : List (Nat × Nat)) (flexible : Nat → Bool) (n s : Nat) : Prop :=
  ∃ route : List Nat,
    route.head? = some s ∧
    route.getLast? = some 0 ∧
    stepsOk (fun x y => (x, y) ∈ taken ∨ flexible x = true) route ∧
    (∀ b, b < n → b ∈ route ∨ reachable taken n 0 b) ∧
    (∀ a, a < n → a ∈ route ∨ reachable taken n a s) ∧
    reachable taken n 0 s

-- Sufficiency: if the final SCC is not sealed, rewiring along the route
-- makes the graph strongly connected. The note gives this as a proof
-- sketch ("rewire from a flexible s in C_m through the unfired states
-- back to A"); the sketch does not give the construction in a form that
-- can be transcribed directly, so the proof is a sorry + TODO.
theorem exact_repair_sufficiency {taken : List (Nat × Nat)} {flexible : Nat → Bool}
    {n : Nat} {final : List Nat} {s : Nat}
    (hs : s ∈ final) (hflex : flexible s = true)
    (hroute : RepairRoute taken flexible n s) :
    canRepair taken flexible n := by
  sorry -- FALSE AS STATED (step 3): see `exact_repair_sufficiency_counterexample`
        -- below. The route's reachability clauses do not compose into the
        -- two-step reachability `canRepair` needs; a provable restatement
        -- needs transitive-closure reachability (a redesign, not a minimal
        -- restatement), so the statement is left as-is with its sorry.

-- COUNTEREXAMPLE (step 3, 2026-12-09): `exact_repair_sufficiency` is FALSE
-- as stated. Take n = 2, taken = [(1,100),(100,101),(101,0),(0,5)],
-- flexible = (· == 5), s = 5, final = [5], route = [5,1,100,101,0].
-- `RepairRoute` holds: the route starts at 5 and ends at 0, every step
-- is a taken edge except (5,1), which is a flexible jump from 5, and
-- both states 0, 1 lie on the route, while `reachable taken 2 0 5`
-- holds via the edge (0,5). But `canRepair` fails: added edges must
-- start at a flexible state, hence at 5, and 5 is never reached from 1
-- in two `reachIter` steps (reachIter 2 (taken++added) [1] =
-- [1,100,100,101] for every such `added`), so 1 cannot reach 0 and the
-- graph is never strongly connected. Root cause: `RepairRoute` does not
-- bound the route's length, and `reachable taken n` is not transitive
-- in general, so the route's reachability clauses do not compose into
-- the two-step reachability `canRepair` needs.
theorem exact_repair_sufficiency_counterexample :
    ¬ ∀ {taken : List (Nat × Nat)} {flexible : Nat → Bool} {n : Nat} {final : List Nat}
      {s : Nat},
      s ∈ final → flexible s = true → RepairRoute taken flexible n s →
        canRepair taken flexible n := by
  intro h
  have hroute : RepairRoute [(1, 100), (100, 101), (101, 0), (0, 5)] (fun x => x == 5) 2 5 := by
    refine ⟨[5, 1, 100, 101, 0], by decide, by decide, ?_, ?_, ?_, ?_⟩
    · show ((5, 1) ∈ [(1, 100), (100, 101), (101, 0), (0, 5)] ∨ (5 == 5) = true) ∧
        ((1, 100) ∈ [(1, 100), (100, 101), (101, 0), (0, 5)] ∨ (1 == 5) = true) ∧
        ((100, 101) ∈ [(1, 100), (100, 101), (101, 0), (0, 5)] ∨ (100 == 5) = true) ∧
        ((101, 0) ∈ [(1, 100), (100, 101), (101, 0), (0, 5)] ∨ (101 == 5) = true) ∧ True
      exact ⟨by decide, by decide, by decide, by decide, trivial⟩
    · intro b hb
      obtain rfl | rfl := (by omega : b = 0 ∨ b = 1)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
    · intro a ha
      obtain rfl | rfl := (by omega : a = 0 ∨ a = 1)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
    · show 5 ∈ reachIter 2 [(1, 100), (100, 101), (101, 0), (0, 5)] [0]
      decide
  obtain ⟨added, hadd, hsc⟩ := h (taken := [(1, 100), (100, 101), (101, 0), (0, 5)])
    (flexible := fun x => x == 5) (n := 2) (final := [5]) (s := 5)
    (by decide) (by decide) hroute
  have hreach : 0 ∈ reachIter 2 ([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added) [1] :=
    hsc 1 (by omega) 0 (by omega)
  have hstep1 : step ([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added) [1] = [1, 100] := by
    show [1] ++ (([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added).filterMap
      fun p : Nat × Nat => if p.1 ∈ [1] then some p.2 else none) = [1, 100]
    rw [List.filterMap_append]
    have hfa : (added.filterMap fun p => if p.1 ∈ [1] then some p.2 else none) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro p hp
      have hp5 : p.1 = 5 := Nat.eq_of_beq_eq_true (hadd p hp)
      rw [ite_eq_right (by rw [List.mem_singleton]; omega)]
    rw [hfa]
    decide
  have hstep2 : step ([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added) [1, 100] =
      [1, 100, 100, 101] := by
    show [1, 100] ++ (([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added).filterMap
      fun p : Nat × Nat => if p.1 ∈ [1, 100] then some p.2 else none) = [1, 100, 100, 101]
    rw [List.filterMap_append]
    have hfa : (added.filterMap fun p => if p.1 ∈ [1, 100] then some p.2 else none) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro p hp
      have hp5 : p.1 = 5 := Nat.eq_of_beq_eq_true (hadd p hp)
      rw [ite_eq_right (by rw [List.mem_cons, List.mem_singleton]; omega)]
    rw [hfa]
    decide
  have hfinal : reachIter 2 ([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added) [1] =
      [1, 100, 100, 101] := by
    show step ([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added)
      (step ([(1, 100), (100, 101), (101, 0), (0, 5)] ++ added) [1]) = _
    rw [hstep1, hstep2]
  rw [hfinal] at hreach
  exact absurd hreach (by decide)

-- If the final SCC is not sealed, some state in it is flexible.
theorem exists_flexible_of_not_sealed {final : List Nat} {flexible : Nat → Bool}
    (h : sealed final flexible = false) : ∃ s ∈ final, flexible s = true := by
  induction final with
  | nil => simp [sealed] at h
  | cons x xs ih =>
    have h2 : (!flexible x && sealed xs flexible) = false := by
      have h1 := h
      simp only [sealed, List.all_cons] at h1
      exact h1
    cases hfx : flexible x with
    | true => exact ⟨x, List.mem_cons_self, hfx⟩
    | false =>
      have hxs : sealed xs flexible = false := by
        simp only [hfx, Bool.not_false, Bool.true_and] at h2
        exact h2
      obtain ⟨s, hs, hfl⟩ := ih hxs
      exact ⟨s, List.mem_cons_of_mem x hs, hfl⟩

-- The exact-repair theorem, as stated in the note: behaviour-preserving
-- rewiring can make the graph strongly connected iff C_m is not sealed.
-- The forward direction is `exact_repair_necessity` (proved); the reverse
-- direction is `exact_repair_sufficiency` (sorry + TODO above), so this
-- theorem is proved modulo that one sorry.
theorem exact_repair_iff {taken : List (Nat × Nat)} {flexible : Nat → Bool}
    {n : Nat} {final : List Nat} {fin outside : Nat}
    (hfin : fin ∈ final) (hfinN : fin < n) (hout : outside < n)
    (houtF : outside ∉ final)
    (hsink : ∀ a ∈ final, ∀ b, (a, b) ∈ taken → b ∈ final)
    (hroute : sealed final flexible = false →
      ∃ s, s ∈ final ∧ flexible s = true ∧ RepairRoute taken flexible n s) :
    canRepair taken flexible n ↔ sealed final flexible = false := by
  constructor
  · intro hrep
    cases hsb : sealed final flexible with
    | false => rfl
    | true =>
      exact absurd hrep (exact_repair_necessity hfin hfinN hout houtF hsink hsb)
  · intro hsealF
    obtain ⟨s, hs, hflex, hr⟩ := hroute hsealF
    exact exact_repair_sufficiency hs hflex hr

-- Small case 1: M2 `1RB0LZ_1LB1RZ` (n = 2, 3 steps; §4). Taken
-- transitions A0, B0, B1; only A1 is untaken, so only A is flexible; the
-- final SCC {B} is sealed, hence unrepairable. Smallest exact failure.
def m2Table : Nat → Bool → Entry
  | 0, false => ⟨true, false, some 1⟩
  | 0, true => ⟨false, true, none⟩
  | 1, false => ⟨true, true, some 1⟩
  | 1, true => ⟨true, false, none⟩
  | _, _ => ⟨false, false, none⟩

theorem m2_table_edges : tableEdges m2Table 2 = [(0, 1), (1, 1)] := by decide

def m2Taken : List (Nat × Nat) := [(0, 1), (1, 1)]

def m2Flexible : Nat → Bool
  | 0 => true
  | _ => false

theorem m2_sink : ∀ a ∈ [1], ∀ b, (a, b) ∈ m2Taken → b ∈ [1] := by
  intro a ha b hb
  rw [List.mem_singleton] at ha
  subst ha
  have hb2 : b = 1 := by
    simp only [m2Taken, List.mem_cons, Prod.mk.injEq] at hb
    rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩ | hnil
    · exact absurd h1 (by decide)
    · exact h2
    · simp at hnil
  subst hb2
  simp

theorem m2_sealed : sealed [1] m2Flexible = true := by decide

theorem m2_not_repairable : ¬ canRepair m2Taken m2Flexible 2 := by
  apply exact_repair_necessity (final := [1]) (fin := 1) (outside := 0)
  · decide
  · decide
  · decide
  · decide
  · exact m2_sink
  · exact m2_sealed

-- Small case 2: a repairable 2-state example. Taken edge A -> B only;
-- B is flexible, so adding B -> A makes the graph strongly connected.
def exTaken : List (Nat × Nat) := [(0, 1)]

def exFlexible : Nat → Bool
  | 1 => true
  | _ => false

theorem ex_repairable : canRepair exTaken exFlexible 2 := by
  refine ⟨[(1, 0)], ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    decide
  · apply scB_to_sc
    decide

-- Enumeration count identities (§3): distinct machines 12^4 = 20,736 at
-- n = 2 and 16^6 = 16,777,216 at n = 3; halting non-SC counts 7,360 and
-- 6,376,960, totalling 6,384,320; exact failures 192 at n = 2 and
-- 272,384 at n = 3; the n = 3 hub identity.
theorem count_n2_total : 12 ^ 4 = 20736 := by decide
theorem count_n3_total : 16 ^ 6 = 16777216 := by decide
theorem count_n2_halting : 9784 - 2424 = 7360 := by decide
theorem count_n3_halting : 7571840 - 1194880 = 6376960 := by decide
theorem count_total_nonSC : 7360 + 6376960 = 6384320 := by decide
theorem count_failures_total : 192 + 272384 = 272576 := by decide
theorem hub_identity_n3 : 4747264 + 4471296 - 2841600 = 6376960 := by decide

-- The enumeration claim itself: every halting non-SC machine at n = 2, 3
-- satisfies the chain / sink data that `exact_repair_iff` needs, so the
-- iff applies to it with 0 disagreements. `IsHaltingNonSC` is the
-- simulator-defined notion (halting, non-SC, at n states), carried as a
-- variable because the TM simulator is not formalised here.
variable (IsHaltingNonSC : List (Nat × Nat) → (Nat → Bool) → Nat → Prop)

theorem enumeration_chain_data (n : Nat) (hn : n = 2 ∨ n = 3)
    (taken : List (Nat × Nat)) (flexible : Nat → Bool)
    (h : IsHaltingNonSC taken flexible n) :
    ∃ final : List Nat, ∃ fin outside : Nat,
      fin ∈ final ∧ fin < n ∧ outside < n ∧ outside ∉ final ∧
      (∀ a ∈ final, ∀ b, (a, b) ∈ taken → b ∈ final) ∧
      (sealed final flexible = true ∨
        ∃ s, s ∈ final ∧ flexible s = true ∧ RepairRoute taken flexible n s) := by
  sorry -- FALSE AS STATED (step 3): see `enumeration_chain_data_counterexample`
        -- below (`IsHaltingNonSC` is an arbitrary predicate). The intended
        -- claim needs the formalised WS4 simulator predicate plus the
        -- 6,384,320-machine enumeration (7,360 at n = 2 and 6,376,960 at
        -- n = 3); it will not reduce by kernel `decide` at this scale.

-- COUNTEREXAMPLE (step 3, 2026-12-09): `enumeration_chain_data` is FALSE
-- as stated, because `IsHaltingNonSC` is an arbitrary predicate carried
-- as a section variable: taking it to be constantly `True` refutes the
-- claim. With n = 2, taken = [(0,1),(1,0)] (a 2-cycle) and flexible
-- constantly false, any sink `final` containing 0 must contain 1 and
-- vice versa, so `final` is ∅ or {0,1}; `fin ∈ final` forces {0,1},
-- leaving no `outside < 2` outside `final`. The intended claim is about
-- the specific WS4 simulator predicate, which is not formalised here;
-- the statement must be restated with that predicate (and the
-- 6,384,320-machine enumeration verified) before it can be proved.
-- The original sorry is left in place.
theorem enumeration_chain_data_counterexample :
    ¬ ∀ (P : List (Nat × Nat) → (Nat → Bool) → Nat → Prop) (n : Nat),
      n = 2 ∨ n = 3 → ∀ (taken : List (Nat × Nat)) (flexible : Nat → Bool),
        P taken flexible n →
        ∃ final : List Nat, ∃ fin outside : Nat,
          fin ∈ final ∧ fin < n ∧ outside < n ∧ outside ∉ final ∧
          (∀ a ∈ final, ∀ b, (a, b) ∈ taken → b ∈ final) ∧
          (sealed final flexible = true ∨
            ∃ s, s ∈ final ∧ flexible s = true ∧ RepairRoute taken flexible n s) := by
  intro h
  obtain ⟨final, fin, outside, hfin, hfin2, hout2, hout, hsink, _⟩ :=
    h (fun _ _ _ => True) 2 (Or.inl rfl) [(0, 1), (1, 0)] (fun _ => false) trivial
  have h01 : 0 ∈ final → 1 ∈ final := fun h0 => hsink 0 h0 1 (by decide)
  have h10 : 1 ∈ final → 0 ∈ final := fun h1 => hsink 1 h1 0 (by decide)
  have h0 : 0 ∈ final := by
    obtain rfl | rfl := (by omega : fin = 0 ∨ fin = 1)
    · exact hfin
    · exact h10 hfin
  have h1 : 1 ∈ final := h01 h0
  obtain rfl | rfl := (by omega : outside = 0 ∨ outside = 1)
  · exact hout h0
  · exact hout h1
