/-
  The depth-annotated encoding does NOT beat H: the boundary-mark
  collision — BACKLOG rank 57 (a).
  Status 2026-12-06: write-only draft, NOT compiled. Core Lean 4.36.0,
  no imports, no Mathlib. Bug-fixing is step 2.

  Source: `~/workspace/busy-beaver/analysis-busy-beaver-depth-annotated.md`
  and `~/workspace/busy-beaver/analysis-busy-beaver-depth-ws1-representation.md`
  (§§1-3, 6), plus `~/workspace/busy-beaver/depth-ws2b-verification.md`
  (Bug 2). The note states: the representation is sound (depth-word
  ↔ tree bijection); the parent-depth lemma (parent of the last node
  is the first node to its left with depth exactly d-1); absolute
  depths are invariant under a hydra step. The killer is the
  boundary-mark collision, proved on tape: the copy source ends
  exactly at the word end, so the two marks are the same pair, and
  moving the end mark on the first append destroys the source-end
  mark on the second. The ~340 total (12+7+65+18+3+218+17) is a
  costed estimate, NOT an exact proved total, and is not stated as a
  theorem here; neither is H's ~75-90.

  The depth-word encoding: a tree is the list of its nodes in
  preorder; the node at absolute depth d is the block `1` followed
  by `0^d`. Every bit is a PAIR cell (value, mark flag): (0,0) = 0,
  (1,0) = 1, (0,1) = marked 0, (1,1) = marked 1.
-/

namespace BoundaryMark

-- All valid preorder depth sequences with exactly n nodes:
-- d_0 = 0 and 1 ≤ d_i ≤ d_{i-1} + 1. Their counts by size are
-- 1, 1, 2, 5, 14, 42 (Catalan numbers); 65 trees up to 6 nodes.
def extendDepths (ds : List Nat) : List (List Nat) :=
  match ds.getLast? with
  | none => [[0]]
  | some d => (List.range (d + 1)).map (fun k => ds ++ [k + 1])

def genDepths : Nat → List (List Nat)
  | 0 => []
  | 1 => [[0]]
  | n + 2 => (genDepths (n + 1)).flatMap extendDepths

def allTreesUpTo6 : List (List Nat) :=
  (List.range 6).flatMap (fun n => genDepths (n + 1))

theorem treesUpTo6Count : allTreesUpTo6.length = 65 := by decide

-- A depth list is valid iff it starts at 0 and never jumps up by
-- more than 1. (The generator produces valid lists by construction;
-- this is the independent check.)
def validDepthsAux : List Nat → Bool
  | [] => true
  | [_] => true
  | d :: e :: ds => (Nat.ble e (d + 1)) && validDepthsAux (e :: ds)

def validDepths : List Nat → Bool
  | [] => false
  | d :: ds => (d == 0) && validDepthsAux (d :: ds)

theorem generatedTreesValid :
    (allTreesUpTo6.all validDepths) = true := by decide

-- The parent of the last node: the nearest index to its left whose
-- depth is exactly d-1, where d is the last node's depth.
def findLastEq : Nat → List Nat → Nat → Option Nat
  | _, [], _ => none
  | x, y :: ys, i =>
    match findLastEq x ys (i + 1) with
    | some j => some j
    | none => if y = x then some i else none

def parentIdx (ds : List Nat) : Option Nat :=
  match ds.getLast? with
  | none => none
  | some d => findLastEq (d - 1) ds.dropLast 0

-- Parent-depth check on one tree: the parent has depth exactly d-1,
-- and every node strictly between parent and leaf has depth ≥ d.
def parentCheck (ds : List Nat) : Bool :=
  match ds.getLast? with
  | none => true
  | some d =>
    if d = 0 then true
    else match parentIdx ds with
    | none => false
    | some p =>
      (ds[p]? == some (d - 1)) &&
        ((ds.drop (p + 1)).dropLast.all (fun x => Nat.ble d x))

-- Checked on all 65 plane trees up to 6 nodes, as in the note
-- (Claim 1: 64 trees × 3 assertions in the WS-1 check script).
theorem parentDepthLemmaOnAllTreesUpTo6 :
    (allTreesUpTo6.all parentCheck) = true := by decide

-- Helpers for the parent-depth lemma. `findLastEq` returns the
-- rightmost occurrence of a value; the three lemmas below are its
-- specification (value at the returned index, nothing after it, and
-- `none` iff the value is absent).
theorem validDepthsAux_cons (d e : Nat) (ds : List Nat)
    (h : validDepthsAux (d :: e :: ds) = true) : validDepthsAux (e :: ds) = true := by
  simp only [validDepthsAux] at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem validDepthsAux_le (d e : Nat) (ds : List Nat)
    (h : validDepthsAux (d :: e :: ds) = true) : e ≤ d + 1 := by
  simp only [validDepthsAux] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem validDepthsAux_drop (ds : List Nat) (k : Nat)
    (h : validDepthsAux ds = true) : validDepthsAux (ds.drop k) = true := by
  induction k generalizing ds with
  | zero => simpa using h
  | succ k ih =>
    cases ds with
    | nil => rfl
    | cons d ds' =>
      show validDepthsAux (ds'.drop k) = true
      apply ih
      cases ds' with
      | nil => rfl
      | cons e ds'' => exact validDepthsAux_cons d e ds'' h

theorem validDepths_aux (ds : List Nat) (h : validDepths ds = true) :
    validDepthsAux ds = true := by
  cases ds with
  | nil => simp [validDepths] at h
  | cons d ds' =>
    simp only [validDepths] at h
    exact (Bool.and_eq_true_iff.mp h).2

-- In an aux-valid list whose head is below its last value, the last
-- value minus one occurs strictly before the end. Induction on a
-- length bound: the tail's head is below `d`, because the step bound
-- `y ≤ x + 1` together with `x ≠ d - 1` and `x < d` forces `y ≤ d - 1`.
theorem exists_pred_last_aux : ∀ (n : Nat) (ds : List Nat),
    ds.length ≤ n → validDepthsAux ds = true →
    ∀ {h d : Nat}, ds.head? = some h → ds.getLast? = some d → h < d →
    ∃ p, p < ds.length - 1 ∧ ds[p]? = some (d - 1) := by
  intro n
  induction n with
  | zero =>
    intro ds hlen _haux _h _d hhead _hlast _hlt
    cases ds with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ds hlen haux h d hhead hlast hlt
    cases ds with
    | nil => simp at hhead
    | cons x xs =>
      cases xs with
      | nil =>
        simp at hhead hlast
        omega
      | cons y ys =>
        by_cases hxy : x = d - 1
        · refine ⟨0, by simp, ?_⟩
          rw [List.getElem?_cons_zero]
          exact congrArg some hxy
        · have haux' : validDepthsAux (y :: ys) = true :=
            validDepthsAux_cons x y ys haux
          have hlast' : (y :: ys).getLast? = some d := by
            rwa [List.getLast?_cons_cons] at hlast
          have hxh : x = h := by
            have h2 := hhead
            simp only [List.head?_cons, Option.some.injEq] at h2
            exact h2
          have hy : y < d := by
            have hle : y ≤ x + 1 := validDepthsAux_le x y ys haux
            omega
          obtain ⟨p', hp'len, hp'⟩ := ih (y :: ys)
            (by simp at hlen ⊢; omega) haux' rfl hlast' hy
          refine ⟨p' + 1, by simp at hp'len ⊢; omega, ?_⟩
          rw [List.getElem?_cons_succ]
          exact hp'

theorem findLastEq_none (x : Nat) : ∀ (l : List Nat) (i : Nat),
    findLastEq x l i = none → ∀ q, q < l.length → l[q]? ≠ some x := by
  intro l
  induction l with
  | nil =>
    intro i _ q hq
    simp at hq
  | cons y ys ih =>
    intro i h q hq
    cases hrec : findLastEq x ys (i + 1) with
    | some j =>
      simp only [findLastEq, hrec] at h
      exact (Option.some_ne_none j h).elim
    | none =>
      simp only [findLastEq, hrec] at h
      have hy : y ≠ x := by
        intro hyx
        rw [ite_eq_left hyx] at h
        exact Option.some_ne_none i h
      cases q with
      | zero =>
        rw [List.getElem?_cons_zero]
        exact fun hcontra => hy (Option.some.inj hcontra)
      | succ q' =>
        rw [List.getElem?_cons_succ]
        exact ih (i + 1) hrec q' (by simp at hq ⊢; omega)

theorem findLastEq_some (x : Nat) : ∀ (l : List Nat) (i : Nat) (p : Nat),
    findLastEq x l i = some p → i ≤ p ∧ p < i + l.length ∧ l[p - i]? = some x := by
  intro l
  induction l with
  | nil =>
    intro i p h
    simp only [findLastEq] at h
    exact absurd h.symm (Option.some_ne_none p)
  | cons y ys ih =>
    intro i p h
    cases hrec : findLastEq x ys (i + 1) with
    | some j =>
      simp only [findLastEq, hrec] at h
      obtain rfl : j = p := Option.some.inj h
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) j hrec
      have hji : j - i = (j - (i + 1)) + 1 := by omega
      refine ⟨by omega, by simp at h2 ⊢; omega, ?_⟩
      rw [hji, List.getElem?_cons_succ]
      exact h3
    | none =>
      simp only [findLastEq, hrec] at h
      by_cases hyx : y = x
      · rw [ite_eq_left hyx] at h
        obtain rfl : i = p := Option.some.inj h
        refine ⟨Nat.le_refl _, by simp only [List.length_cons]; omega, ?_⟩
        simp [hyx]
      · rw [ite_eq_right hyx] at h
        exact (Option.some_ne_none p h.symm).elim

theorem findLastEq_gt (x : Nat) : ∀ (l : List Nat) (i : Nat) (p : Nat),
    findLastEq x l i = some p → ∀ q, p < q → q < i + l.length →
      l[q - i]? ≠ some x := by
  intro l
  induction l with
  | nil =>
    intro i p h q _ _
    simp only [findLastEq] at h
    exact absurd h.symm (Option.some_ne_none p)
  | cons y ys ih =>
    intro i p h q hpq hq
    cases hrec : findLastEq x ys (i + 1) with
    | some j =>
      simp only [findLastEq, hrec] at h
      obtain rfl : j = p := Option.some.inj h
      have hj1 : i + 1 ≤ j := (findLastEq_some x ys (i + 1) j hrec).1
      have hq2 : q < (i + 1) + ys.length := by
        simp only [List.length_cons] at hq
        omega
      have hqi : q - i = (q - (i + 1)) + 1 := by omega
      rw [hqi, List.getElem?_cons_succ]
      exact ih (i + 1) j hrec q hpq hq2
    | none =>
      simp only [findLastEq, hrec] at h
      by_cases hyx : y = x
      · rw [ite_eq_left hyx] at h
        obtain rfl : i = p := Option.some.inj h
        have hq' : q - (i + 1) < ys.length := by
          simp only [List.length_cons] at hq
          omega
        have hne := findLastEq_none x ys (i + 1) hrec (q - (i + 1)) hq'
        have hqi : q - i = (q - (i + 1)) + 1 := by omega
        rw [hqi, List.getElem?_cons_succ]
        exact hne
      · rw [ite_eq_right hyx] at h
        exact (Option.some_ne_none p h.symm).elim

-- An element of the middle segment `(ds.drop (p + 1)).dropLast` is an
-- element of `ds` at an index strictly between `p` and the last index.
theorem mem_dropLast_drop {ds : List Nat} {x : Nat} {p : Nat}
    (hx : x ∈ (ds.drop (p + 1)).dropLast) :
    ∃ j, p < j ∧ j < ds.length - 1 ∧ ds[j]? = some x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  have hlt : i < (ds.drop (p + 1)).length - 1 := by
    by_cases hc : i < (ds.drop (p + 1)).length - 1
    · exact hc
    · rw [List.getElem?_dropLast, ite_eq_right hc] at hi
      exact (Option.some_ne_none x hi.symm).elim
  have hi' : (ds.drop (p + 1))[i]? = some x := by
    rw [List.getElem?_dropLast, ite_eq_left hlt] at hi
    exact hi
  rw [List.getElem?_drop] at hi'
  refine ⟨p + 1 + i, by omega, ?_, hi'⟩
  rw [List.length_drop] at hlt
  omega

-- The parent-depth lemma in general (Claim 1 of WS-1, strengthened
-- by the coordinator: the parent has depth EXACTLY d-1).
theorem parentDepthLemma (ds : List Nat) (hvalid : validDepths ds = true)
    (hlast : ds.getLast? = some d) (hd : 1 ≤ d) :
    ∃ p, parentIdx ds = some p ∧ ds[p]? = some (d - 1) ∧
      ((ds.drop (p + 1)).dropLast.all (fun x => Nat.ble d x)) = true := by
  have haux : validDepthsAux ds = true := validDepths_aux ds hvalid
  have hhead : ds.head? = some 0 := by
    cases ds with
    | nil => simp [validDepths] at hvalid
    | cons x xs =>
      have h1 : (x == 0) = true := by
        simp only [validDepths] at hvalid
        exact (Bool.and_eq_true_iff.mp hvalid).1
      have hx : x = 0 := Nat.eq_of_beq_eq_true h1
      subst hx
      rfl
  obtain ⟨p0, hp0len, hp0⟩ := exists_pred_last_aux ds.length ds
    (Nat.le_refl _) haux hhead hlast (by omega)
  have hp0dl : ds.dropLast[p0]? = some (d - 1) := by
    rw [List.getElem?_dropLast, ite_eq_left hp0len, hp0]
  cases hfind : findLastEq (d - 1) ds.dropLast 0 with
  | none =>
    have hne := findLastEq_none (d - 1) ds.dropLast 0 hfind p0
      (by rw [List.length_dropLast]; omega)
    exact absurd hp0dl hne
  | some p =>
    obtain ⟨_, hplen, hpget⟩ := findLastEq_some (d - 1) ds.dropLast 0 p hfind
    simp only [Nat.sub_zero] at hpget
    have hplen' : p < ds.length - 1 := by
      rw [List.length_dropLast] at hplen
      omega
    have hpget' : ds[p]? = some (d - 1) := by
      rw [List.getElem?_dropLast, ite_eq_left hplen'] at hpget
      exact hpget
    refine ⟨p, ?_, hpget', ?_⟩
    · simp only [parentIdx, hlast, hfind]
    · rw [List.all_eq_true]
      intro x hx
      obtain ⟨j, hpj, hjlen, hjx⟩ := mem_dropLast_drop hx
      by_cases hle : d ≤ x
      · exact Nat.ble_eq_true_of_le hle
      · exfalso
        have hxd : x < d := by omega
        have hauxs : validDepthsAux (ds.drop j) = true :=
          validDepthsAux_drop ds j haux
        have hheads : (ds.drop j).head? = some x := by
          rw [List.head?_drop]
          exact hjx
        have hlasts : (ds.drop j).getLast? = some d := by
          rw [List.getLast?_drop, ite_eq_right (by omega : ¬ ds.length ≤ j)]
          exact hlast
        obtain ⟨q, hqlen, hq⟩ := exists_pred_last_aux (ds.drop j).length
          (ds.drop j) (Nat.le_refl _) hauxs hheads hlasts (by omega)
        have hq' : ds[j + q]? = some (d - 1) := by
          rw [← List.getElem?_drop]
          exact hq
        have hdropLen : (ds.drop j).length = ds.length - j := List.length_drop
        have hgt := findLastEq_gt (d - 1) ds.dropLast 0 p hfind (j + q)
          (by omega) (by rw [List.length_dropLast]; omega)
        have hdl : ds.dropLast[j + q]? = some (d - 1) := by
          rw [List.getElem?_dropLast,
            ite_eq_left (by omega : j + q < ds.length - 1)]
          exact hq'
        exact hgt (by simpa using hdl)

-- One hydra step on depth sequences (variant A, copy count n), as in
-- HydraSortTable: cut the last leaf; no regrowth when the parent is
-- the root; otherwise append n copies of the parent-minus-leaf
-- segment, depths unchanged.
def hydraStep (ds : List Nat) (n : Nat) : List Nat :=
  match ds.getLast? with
  | none => []
  | some d =>
    match findLastEq (d - 1) ds.dropLast 0 with
    | none => ds.dropLast
    | some p =>
      if p = 0 then ds.dropLast
      else ds.dropLast ++ (List.replicate n ((ds.drop p).dropLast)).flatten

-- Absolute-depth invariance, checked on all 65 trees for n ∈ {1,2,3}:
-- the survivors are the old list minus the last node, verbatim, and
-- the result is again a valid depth sequence -- except for the
-- single-node tree [0], whose hydra step is the empty (terminated)
-- sequence, which `validDepths` counts as invalid by its "starts at
-- 0" clause. The check therefore treats the empty result as vacuous;
-- the general statement below carries the same disjunct.
def invarianceCheck (ds : List Nat) (n : Nat) : Bool :=
  ((hydraStep ds n).take (ds.length - 1) == ds.dropLast) &&
    (validDepths (hydraStep ds n) || (hydraStep ds n) == [])

theorem depthInvarianceOnAllTreesUpTo6 :
    (allTreesUpTo6.all (fun ds => ([1, 2, 3].all (invarianceCheck ds)))) = true := by decide

-- Helpers for the general invariance proof (step 3). The validity
-- of a hydra step is assembled from: validity survives `dropLast`;
-- validity is preserved when appending a list whose first element
-- fits after the previous list's last element; and the copied
-- segments are `n` copies of one valid segment, whose junctions all
-- fit because the second-to-last survivor has depth ≥ d-1.

theorem validDepths_head_zero (ds : List Nat) (h : validDepths ds = true) (x : Nat)
    (hx : ds.head? = some x) : x = 0 := by
  cases ds with
  | nil => simp at hx
  | cons y ys =>
    have h1 : (y == 0) = true := by
      simp only [validDepths] at h
      exact (Bool.and_eq_true_iff.mp h).1
    have hy : y = 0 := Nat.eq_of_beq_eq_true h1
    simp only [List.head?_cons] at hx
    exact (Option.some.inj hx).symm.trans hy

theorem head?_dropLast (ds : List Nat) (h : 2 ≤ ds.length) :
    ds.dropLast.head? = ds.head? := by
  cases ds with
  | nil => simp at h
  | cons _ xs =>
    cases xs with
    | nil => simp at h
    | cons _ _ => rfl

theorem validDepthsAux_dropLast (ds : List Nat)
    (h : validDepthsAux ds = true) : validDepthsAux ds.dropLast = true := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h1 : validDepthsAux (y :: ys) = true := validDepthsAux_cons x y ys h
      have hble : y ≤ x + 1 := validDepthsAux_le x y ys h
      have ih' : validDepthsAux (y :: ys).dropLast = true := ih h1
      show validDepthsAux (x :: (y :: ys).dropLast) = true
      cases hdl : (y :: ys).dropLast with
      | nil => rfl
      | cons z zs =>
        have hys : ys ≠ [] := by
          intro hcon
          rw [hcon] at hdl
          simp at hdl
        have hlen2 : 2 ≤ (y :: ys).length := by
          cases ys with
          | nil => exact absurd rfl hys
          | cons _ _ => simp
        have hzy : z = y := by
          have hh := head?_dropLast (y :: ys) hlen2
          rw [hdl] at hh
          simp only [List.head?_cons] at hh
          exact Option.some.inj hh
        subst hzy
        rw [hdl] at ih'
        simp only [validDepthsAux]
        apply Bool.and_eq_true_iff.mpr
        exact ⟨Nat.ble_eq_true_of_le hble, ih'⟩

theorem validDepths_dropLast (ds : List Nat) (h : validDepths ds = true) :
    validDepths ds.dropLast = true ∨ ds.dropLast = [] := by
  cases ds with
  | nil => simp [validDepths] at h
  | cons x xs =>
    cases xs with
    | nil =>
      right
      rfl
    | cons y ys =>
      left
      show validDepths (x :: (y :: ys).dropLast) = true
      simp only [validDepths]
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, ?_⟩
      · have h1 : (x == 0) = true := by
          simp only [validDepths] at h
          exact (Bool.and_eq_true_iff.mp h).1
        exact h1
      · have haux : validDepthsAux (x :: y :: ys) = true := by
          simp only [validDepths] at h
          exact (Bool.and_eq_true_iff.mp h).2
        exact validDepthsAux_dropLast (x :: y :: ys) haux

theorem head?_append_of_ne_nil {α : Type} (l1 l2 : List α) (h : l1 ≠ []) :
    (l1 ++ l2).head? = l1.head? := by
  rw [List.head?_append]
  cases h1 : l1.head? with
  | none =>
    have : l1 = [] := by
      cases l1 with
      | nil => rfl
      | cons _ _ => simp at h1
    exact absurd this h
  | some _ => simp

theorem getLast?_append_of_ne_nil {α : Type} (l1 l2 : List α) (h : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  rw [List.getLast?_append]
  cases h2 : l2.getLast? with
  | none =>
    have : l2 = [] := List.getLast?_eq_none_iff.mp h2
    exact absurd this h
  | some _ => simp

theorem validDepthsAux_cons' (x : Nat) (rest : List Nat)
    (hhead : ∀ y, rest.head? = some y → y ≤ x + 1)
    (haux : validDepthsAux rest = true) : validDepthsAux (x :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons y ys =>
    simp only [validDepthsAux]
    apply Bool.and_eq_true_iff.mpr
    exact ⟨Nat.ble_eq_true_of_le (hhead y rfl), haux⟩

theorem validDepthsAux_append (l1 l2 : List Nat) (h2 : validDepthsAux l2 = true) :
    validDepthsAux l1 = true →
    (∀ a b, l1.getLast? = some a → l2.head? = some b → b ≤ a + 1) →
    validDepthsAux (l1 ++ l2) = true := by
  induction l1 with
  | nil => intro _ _; simpa using h2
  | cons x xs ih =>
    intro h1 hj
    cases xs with
    | nil =>
      exact validDepthsAux_cons' x l2 (fun y hy => hj x y rfl hy) h2
    | cons y ys =>
      have hcons : validDepthsAux (y :: ys) = true := validDepthsAux_cons x y ys h1
      have hble : y ≤ x + 1 := validDepthsAux_le x y ys h1
      have hj' : ∀ a b, (y :: ys).getLast? = some a → l2.head? = some b → b ≤ a + 1 := by
        intro a b ha hb
        apply hj a b
        · rw [List.getLast?_cons_cons]; exact ha
        · exact hb
      have ih' := ih hcons hj'
      refine validDepthsAux_cons' x ((y :: ys) ++ l2) ?_ ih'
      intro y0 hy0
      rw [head?_append_of_ne_nil (y :: ys) l2 (by simp)] at hy0
      simp only [List.head?_cons] at hy0
      have : y0 = y := (Option.some.inj hy0).symm
      rw [this]
      exact hble

theorem head?_flatten_replicate (seg : List Nat) (n : Nat) (hne : seg ≠ []) :
    ((List.replicate (n + 1) seg).flatten).head? = seg.head? := by
  rw [List.replicate_succ, List.flatten_cons, head?_append_of_ne_nil seg _ hne]

theorem validDepthsAux_append_replicate (seg : List Nat)
    (hseg : validDepthsAux seg = true) (hne : seg ≠ [])
    (hj2 : ∀ a b, seg.getLast? = some a → seg.head? = some b → b ≤ a + 1) :
    ∀ (base : List Nat) (n : Nat),
      validDepthsAux base = true →
      (∀ a b, base.getLast? = some a → seg.head? = some b → b ≤ a + 1) →
      validDepthsAux (base ++ (List.replicate n seg).flatten) = true := by
  intro base n
  induction n generalizing base with
  | zero =>
    intro hbase _
    simpa using hbase
  | succ n ih =>
    intro hbase hj1
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc]
    apply validDepthsAux_append
    · exact ih [] rfl (fun a b ha _ => by simp at ha)
    · exact validDepthsAux_append base seg hseg hbase hj1
    · intro a b ha hb
      cases n with
      | zero => simp at hb
      | succ n' =>
        rw [head?_flatten_replicate seg n' hne] at hb
        rw [getLast?_append_of_ne_nil base seg hne] at ha
        exact hj2 a b ha hb

-- The general invariance statement (Claim 2 of WS-1): every surviving
-- node's depth is unchanged and every copied node's depth equals its
-- original's depth. Stated here as: the survivor prefix is verbatim
-- and the result is valid -- unless the step terminates the hydra, in
-- which case the result is the empty sequence. (As originally stated
-- here -- validity unconditionally -- the claim is FALSE: the
-- single-node tree [0] steps to [], and validDepths [] = false. The
-- disjunct below is the corrected statement.)
theorem depthInvariance (ds : List Nat) (hvalid : validDepths ds = true) (n : Nat) :
    (hydraStep ds n).take (ds.length - 1) = ds.dropLast ∧
      (validDepths (hydraStep ds n) = true ∨ hydraStep ds n = []) := by
  have haux : validDepthsAux ds = true := validDepths_aux ds hvalid
  cases hlast : ds.getLast? with
  | none =>
    have hds : ds = [] := by
      cases ds with
      | nil => rfl
      | cons x xs => simp at hlast
    subst hds
    simp [hydraStep]
  | some d =>
    cases hfind : findLastEq (d - 1) ds.dropLast 0 with
    | none =>
      have hstep : hydraStep ds n = ds.dropLast := by
        simp only [hydraStep, hlast, hfind]
      rw [hstep]
      refine ⟨?_, validDepths_dropLast ds hvalid⟩
      rw [← List.length_dropLast, List.take_of_length_le (Nat.le_refl _)]
    | some p =>
      by_cases hp0 : p = 0
      · subst hp0
        have hstep : hydraStep ds n = ds.dropLast := by
          simp [hydraStep, hlast, hfind]
        rw [hstep]
        refine ⟨?_, validDepths_dropLast ds hvalid⟩
        rw [← List.length_dropLast, List.take_of_length_le (Nat.le_refl _)]
      · -- p ≠ 0: copies are appended; prove validity of the result.
        have hstep : hydraStep ds n =
            ds.dropLast ++ (List.replicate n ((ds.drop p).dropLast)).flatten := by
          simp only [hydraStep, hlast, hfind, ite_eq_right hp0]
        obtain ⟨hpget, hplen⟩ : ds[p]? = some (d - 1) ∧ p < ds.length - 1 := by
          obtain ⟨_, hplen, hpget⟩ := findLastEq_some (d - 1) ds.dropLast 0 p hfind
          simp only [Nat.sub_zero] at hpget
          have hplen' : p < ds.length - 1 := by
            rw [List.length_dropLast] at hplen
            omega
          refine ⟨?_, hplen'⟩
          rw [List.getElem?_dropLast, ite_eq_left hplen'] at hpget
          exact hpget
        have hseg_aux : validDepthsAux (ds.drop p).dropLast = true :=
          validDepthsAux_dropLast _ (validDepthsAux_drop _ _ haux)
        have hseglen : ((ds.drop p).dropLast).length = ds.length - p - 1 := by
          rw [List.length_dropLast, List.length_drop]
        have hseg_ne : (ds.drop p).dropLast ≠ [] := by
          intro hcon
          rw [hcon] at hseglen
          simp at hseglen
          omega
        have hseg_head : ((ds.drop p).dropLast).head? = some (d - 1) := by
          have h1 : (ds.drop p).dropLast.head? = (ds.drop p).head? :=
            head?_dropLast (ds.drop p) (by rw [List.length_drop]; omega)
          rw [h1, List.head?_drop]
          exact hpget
        -- The second-to-last survivor has depth ≥ d-1: it is either
        -- the parent itself (depth d-1) or a middle node (depth ≥ d).
        have hsecond : ∀ v, ds[ds.length - 2]? = some v → d - 1 ≤ v := by
          intro v hv
          by_cases hd0 : d = 0
          · subst hd0
            simp
          · have hd1 : 1 ≤ d := by omega
            obtain ⟨p', hpIdx, hpget', hbetween⟩ :=
              parentDepthLemma ds hvalid hlast hd1
            have hpIdx' : findLastEq (d - 1) ds.dropLast 0 = some p' := by
              have h2 := hpIdx
              simp only [parentIdx, hlast] at h2
              exact h2
            rw [hfind] at hpIdx'
            have hpp : p = p' := Option.some.inj hpIdx'
            subst hpp
            by_cases hp2 : p = ds.length - 2
            · rw [← hp2] at hv
              rw [hpget'] at hv
              have hv_eq : v = d - 1 := (Option.some.inj hv).symm
              rw [hv_eq]
              exact Nat.le_refl _
            · have hmem : v ∈ (ds.drop (p + 1)).dropLast := by
                rw [List.mem_iff_getElem?]
                refine ⟨ds.length - 2 - (p + 1), ?_⟩
                rw [List.getElem?_dropLast, ite_eq_left (by rw [List.length_drop]; omega)]
                rw [List.getElem?_drop]
                have heq : p + 1 + (ds.length - 2 - (p + 1)) = ds.length - 2 := by omega
                rw [heq]
                exact hv
              rw [List.all_eq_true] at hbetween
              have hdle : d ≤ v := of_decide_eq_true (hbetween v hmem)
              omega
        have hdrop_last : ∀ a, ds.dropLast.getLast? = some a → ds[ds.length - 2]? = some a := by
          intro a ha
          rw [List.getLast?_dropLast] at ha
          by_cases hle : ds.length ≤ 1
          · rw [ite_eq_left hle] at ha
            exact (Option.some_ne_none a ha.symm).elim
          · rw [ite_eq_right hle] at ha
            exact ha
        have hseg_last : ∀ a, ((ds.drop p).dropLast).getLast? = some a →
            ds[ds.length - 2]? = some a := by
          intro a ha
          rw [List.getLast?_eq_getElem?] at ha
          have hlt : ((ds.drop p).dropLast).length - 1 < ((ds.drop p).dropLast).length := by
            omega
          rw [List.getElem?_dropLast,
            ite_eq_left (by rw [List.length_drop]; omega)] at ha
          rw [List.getElem?_drop] at ha
          have heq : p + (((ds.drop p).dropLast).length - 1) = ds.length - 2 := by omega
          rw [heq] at ha
          exact ha
        have hj_base : ∀ a b, ds.dropLast.getLast? = some a →
            ((ds.drop p).dropLast).head? = some b → b ≤ a + 1 := by
          intro a b ha hb
          rw [hseg_head] at hb
          have hb_eq : b = d - 1 := (Option.some.inj hb).symm
          have ha2 := hdrop_last a ha
          have hle := hsecond a ha2
          rw [hb_eq]
          omega
        have hj_seg : ∀ a b, ((ds.drop p).dropLast).getLast? = some a →
            ((ds.drop p).dropLast).head? = some b → b ≤ a + 1 := by
          intro a b ha hb
          rw [hseg_head] at hb
          have hb_eq : b = d - 1 := (Option.some.inj hb).symm
          have ha2 := hseg_last a ha
          have hle := hsecond a ha2
          rw [hb_eq]
          omega
        have hvalid_step : validDepths (hydraStep ds n) = true := by
          rw [hstep]
          cases hdl : ds.dropLast with
          | nil =>
            exfalso
            have hll : ds.dropLast.length = ds.length - 1 := List.length_dropLast
            rw [hdl] at hll
            simp at hll
            omega
          | cons y ys =>
            have hy : y = 0 := by
              have h1 : ds.dropLast.head? = some y := by rw [hdl]; rfl
              have h2 : ds.head? = some y := by
                rw [← head?_dropLast ds (by omega : 2 ≤ ds.length)]
                exact h1
              exact validDepths_head_zero ds hvalid y h2
            have haux' : validDepthsAux (ds.dropLast ++
                (List.replicate n ((ds.drop p).dropLast)).flatten) = true :=
              validDepthsAux_append_replicate ((ds.drop p).dropLast) hseg_aux hseg_ne hj_seg
                ds.dropLast n
                (validDepthsAux_dropLast _ haux) hj_base
            show validDepths (y :: (ys ++ (List.replicate n ((ds.drop p).dropLast)).flatten)) = true
            simp only [validDepths, hy]
            rw [hdl, hy] at haux'
            exact Bool.and_eq_true_iff.mpr ⟨rfl, haux'⟩
        refine ⟨?_, Or.inl hvalid_step⟩
        rw [hstep, List.take_append_of_le_length
          (by have h := List.length_dropLast (xs := ds); omega :
            ds.length - 1 ≤ ds.dropLast.length),
          ← List.length_dropLast, List.take_of_length_le (Nat.le_refl _)]

-- Depth-word parsing: split a pair-word into per-node blocks. A node
-- block is one `1` pair followed by its `0` pairs; the `1` positions
-- are exactly the node boundaries, so the parse is forced.
def splitAtOne : List (Nat × Nat) → List (Nat × Nat) × List (Nat × Nat)
  | [] => ([], [])
  | (v, m) :: ps =>
    if v = 1 then ([], (v, m) :: ps)
    else let (zs, rest) := splitAtOne ps; ((v, m) :: zs, rest)

-- Fuelled worker for `depthsOfPairs`: the naive recursion on `rest`
-- (a suffix of the tail, from `splitAtOne`) is not structural, and
-- the match is non-exhaustive (a pair value other than 0 or 1 has no
-- case). Fuel bounds the number of blocks: each recursive call
-- consumes at least the leading `1` pair, so the block count is at
-- most the input length, and `depthsOfPairsAux ps.length ps` never
-- runs out of fuel on a well-formed word.
def depthsOfPairsAux : Nat → List (Nat × Nat) → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, (1, _) :: ps =>
    let (zs, rest) := splitAtOne ps
    zs.length :: depthsOfPairsAux fuel rest
  | _, _ :: _ => []

def depthsOfPairs (ps : List (Nat × Nat)) : List Nat :=
  depthsOfPairsAux ps.length ps

def pairsOfDepths : List Nat → List (Nat × Nat) :=
  fun ds => ds.flatMap (fun d => (1, 0) :: List.replicate d (0, 0))

-- Round-trip on all 65 trees: word → depth list → word is the
-- identity, i.e. the depth-word encoding is unambiguous (WS-1 §2).
theorem depthWordRoundTripOnAllTreesUpTo6 :
    (allTreesUpTo6.all (fun ds => depthsOfPairs (pairsOfDepths ds) == ds)) = true := by decide

-- Helper: splitting the zero-run of one node block off a pair-word.
-- `splitAtOne` stops exactly at the next node's leading `1` pair.
theorem splitAtOne_replicate_pairs (d : Nat) (ds : List Nat) :
    splitAtOne (List.replicate d (0, 0) ++ pairsOfDepths ds) =
      (List.replicate d (0, 0), pairsOfDepths ds) := by
  induction d generalizing ds with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases ds with
    | nil => rfl
    | cons e ds' => rfl
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, splitAtOne, ih]
    exact ite_eq_right (by decide)

-- The parse is the inverse of the encoding, by induction on the depth
-- list: the leading `1` pair plus its `d` zero pairs form one block of
-- length `d`, and the rest parses by the induction hypothesis (fuel is
-- the input length, so it never runs out).
theorem depthsOfPairsAux_pairs (ds : List Nat) (fuel : Nat)
    (hfuel : (pairsOfDepths ds).length ≤ fuel) :
    depthsOfPairsAux fuel (pairsOfDepths ds) = ds := by
  induction ds generalizing fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ f => rfl
  | cons d ds' ih =>
    have hlen : (pairsOfDepths (d :: ds')).length =
        1 + d + (pairsOfDepths ds').length := by
      simp only [pairsOfDepths, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_replicate]
      omega
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have hpair : pairsOfDepths (d :: ds') =
        (1, 0) :: (List.replicate d (0, 0) ++ pairsOfDepths ds') := rfl
    rw [hpair]
    simp only [depthsOfPairsAux]
    rw [splitAtOne_replicate_pairs, List.length_replicate]
    congr 1
    apply ih
    omega

-- The general soundness statement (word ↔ depth list ↔ tree
-- bijection). The word ↔ depth-list half is the parse above; the
-- depth-list ↔ tree half is the stack reconstruction of WS-1 §2.
theorem depthWordBijection (ds : List Nat) (_hvalid : validDepths ds = true) :
    depthsOfPairs (pairsOfDepths ds) = ds := by
  exact depthsOfPairsAux_pairs ds _ (Nat.le_refl _)

-- The boundary-mark collision, demonstrated on tape (WS-2b
-- verification, Bug 2, chain(3), n = 1). Tape cells are (value,
-- mark) pairs. After the first append the boundary pair — the
-- first-appended pair, at the word end — is marked (1,1). The
-- append-write's shared move-mark (step L, clear old end mark,
-- step R) clears the mark on the pair left of the newly written
-- pair; on the second append that pair IS the boundary pair.
def clearMarkAt : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: ps, 0 => (p.1, 0) :: ps
  | p :: ps, i + 1 => p :: clearMarkAt ps i

-- Chain(3) depth word, as pairs: root `1`, child `1 0`,
-- grandchild `1 0 0`.
def chain3Pairs : List (Nat × Nat) :=
  [(1, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]

-- The tape after the first append: the first-appended pair sits at
-- index 6, the word end, marked (1,1) — it is simultaneously the
-- source-end mark and the word-end mark.
def tapeAfterAppend1 : List (Nat × Nat) :=
  chain3Pairs ++ [(1, 1)]

theorem boundaryIsAtWordEnd :
    tapeAfterAppend1.length - 1 = 6 := by decide

theorem boundaryMarkedAfterAppend1 :
    tapeAfterAppend1[6]? = some (1, 1) := by decide

-- The second append's move-mark destroys it.
theorem boundaryDestroyedBySecondAppend :
    (clearMarkAt tapeAfterAppend1 6)[6]? = some (1, 0) := by decide

theorem boundaryDestroyedIsUnmarked :
    ((clearMarkAt tapeAfterAppend1 6)[6]?.map (·.2)) = some 0 := by decide

-- The general collision: whenever the copy source ends exactly at
-- the word end, the source-end mark and the word-end mark are the
-- same pair, so moving the end mark clears the source-end mark.
-- (The source suffix ends exactly at the word end on all 65 trees
-- in the WS-2b verification; the tape instance above is chain(3).)
theorem boundaryMarkCollision (t : List (Nat × Nat)) (i : Nat)
    (hend : i = t.length - 1) (hmark : t[i]? = some (1, 1)) :
    (clearMarkAt t i)[i]? = some (1, 0) := by
  induction t generalizing i with
  | nil => simp at hmark
  | cons p ps ih =>
    cases i with
    | zero =>
      cases ps with
      | nil =>
        have hp : p = (1, 1) := by
          have h := hmark
          simp only [List.getElem?_cons_zero] at h
          exact Option.some.inj h
        subst hp
        rfl
      | cons q qs =>
        simp only [List.length_cons] at hend
        omega
    | succ j =>
      have hend' : j = ps.length - 1 := by
        simp only [List.length_cons] at hend
        omega
      have hmark' : ps[j]? = some (1, 1) := by
        have h := hmark
        rwa [List.getElem?_cons_succ] at h
      have ih' := ih j hend' hmark'
      show (p :: clearMarkAt ps j)[j + 1]? = some (1, 0)
      rw [List.getElem?_cons_succ]
      exact ih'

-- Per-phase budget arithmetic from the note (costed, not built):
-- INIT 12, FIND-LAST-LEAF 7, FIND-PARENT 65, CUT-LEAF 18,
-- HALT-CHECK 3, COPY-INSERT ~218, STEP-COUNTER 17; total ~340.
-- The worker's 225-state COPY-INSERT is BROKEN (Bug 1: first-pair
-- return lands on the parent, +4 states; Bug 2 above, fatal).
theorem depthAnnotatedBudget :
    12 + 7 + 65 + 18 + 3 + 218 + 17 = 340 := by decide

theorem workerCopyInsertTotal : 14 + 27 + 120 + 31 + 22 + 11 = 225 := by decide

end BoundaryMark
