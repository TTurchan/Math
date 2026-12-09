-- HydraWitnesses.lean
--
-- Rank 54 -- A hydra step cannot be encoded as a counter program.
-- Source: busy-beaver/analysis-busy-beaver-ai-factories.md, section 3
-- (WS-A). Core Lean 4.36.0, NO imports, NO Mathlib.
-- Shadow only: the three explicit witness tree pairs with their computed
-- observables and one-step successors, as decidable finite facts. The
-- conclusion "no counter program in the tool's class encodes a hydra
-- step" additionally presupposes the tool's language definition
-- (ai_counter.py); it is formalised below only in the conditional form
-- the witnesses support (a step determined by the observables cannot
-- match both members of a witness pair). The exhaustive search over all
-- 2,056 trees with <= 9 nodes is recorded as the Catalan sum, not
-- replayed here.
--
-- Trees are nested tuples: () is a leaf, ((), (), ()) a node with three
-- leaf children. The hydra step below is the fixed-k game at k = 1
-- (copy count 1): find the last leaf in preorder; let p be its parent,
-- g its grandparent; p becomes p-minus-leaf; append 1 copy of
-- p-minus-leaf as a child of g after p. If p is the root, just delete
-- the leaf (no regrowth).

-- (Core Lean's `deriving DecidableEq` does not apply to this
-- nested-recursive inductive, and no theorem below needs it: every
-- `decide` is on Nat or List Nat equalities.)
inductive HTree where
  | node : List HTree → HTree

def hLeaf : HTree := HTree.node []

def isLeaf : HTree → Bool
  | HTree.node [] => true
  | _ => false

-- Node count, height, depth of the last leaf in preorder, and the
-- node count at each depth. All are mutual recursions over a tree and
-- its children list (the last leaf is always in the last child).
mutual
def nodeCount : HTree → Nat
  | HTree.node cs => 1 + nodeCountList cs
def nodeCountList : List HTree → Nat
  | [] => 0
  | t :: ts => nodeCount t + nodeCountList ts
end

mutual
def treeHeight : HTree → Nat
  | HTree.node [] => 0
  | HTree.node cs => 1 + heightList cs
def heightList : List HTree → Nat
  | [] => 0
  | t :: ts => max (treeHeight t) (heightList ts)
end

mutual
def lastLeafDepth : HTree → Nat
  | HTree.node [] => 0
  | HTree.node cs => 1 + lastLeafDepthList cs
def lastLeafDepthList : List HTree → Nat
  | [] => 0
  | [t] => lastLeafDepth t
  | _ :: ts => lastLeafDepthList ts
end

mutual
def nodesAtDepth : Nat → HTree → Nat
  | 0, _ => 1
  | d + 1, HTree.node cs => nodesAtDepthList d cs
def nodesAtDepthList : Nat → List HTree → Nat
  | _, [] => 0
  | d, t :: ts => nodesAtDepth d t + nodesAtDepthList d ts
end

-- The tree with its last leaf removed (p-minus-leaf, applied at p).
mutual
def removeLastLeaf : HTree → HTree
  | HTree.node cs => HTree.node (removeLastLeafList cs)
def removeLastLeafList : List HTree → List HTree
  | [] => []
  | [t] => if isLeaf t then [] else [removeLastLeaf t]
  | t :: ts => t :: removeLastLeafList ts
end

def dropLastList : List HTree → List HTree
  | [] => []
  | [_] => []
  | t :: ts => t :: dropLastList ts

-- One hydra step at k = 1. At the level of g's children, the last child
-- is p: if p's last leaf is its direct child, p becomes p-minus-leaf
-- plus one appended copy; otherwise the step recurses inside p.
mutual
def hydraStep : HTree → HTree
  | HTree.node [] => HTree.node []
  | HTree.node cs =>
    if lastLeafDepth (HTree.node cs) = 1 then HTree.node (dropLastList cs)
    else HTree.node (hydraStepList cs)
def hydraStepList : List HTree → List HTree
  | [] => []
  | [t] =>
    if lastLeafDepth t = 1 then [removeLastLeaf t, removeLastLeaf t]
    else [hydraStep t]
  | t :: ts => t :: hydraStepList ts
end

-- Observables from the note: L_w = word length (2 * nodes),
-- d = depth of the last leaf, s = |p-minus-leaf|, h = height of
-- p-minus-leaf. p is the ancestor at depth d-1 on the last-leaf path.
mutual
def parentNodeCount : HTree → Nat
  | HTree.node cs =>
    if lastLeafDepth (HTree.node cs) = 1 then nodeCount (HTree.node cs)
    else parentNodeCountList cs
def parentNodeCountList : List HTree → Nat
  | [] => 0
  | [t] => parentNodeCount t
  | _ :: ts => parentNodeCountList ts
end

mutual
def parentMinusHeight : HTree → Nat
  | HTree.node cs =>
    if lastLeafDepth (HTree.node cs) = 1 then
      treeHeight (removeLastLeaf (HTree.node cs))
    else parentMinusHeightList cs
def parentMinusHeightList : List HTree → Nat
  | [] => 0
  | [t] => parentMinusHeight t
  | _ :: ts => parentMinusHeightList ts
end

def wordLen (t : HTree) : Nat := 2 * nodeCount t

def obsS (t : HTree) : Nat := parentNodeCount t - 1

def obsH (t : HTree) : Nat := parentMinusHeight t

def depthProfile (t : HTree) : List Nat :=
  (List.range (treeHeight t + 1)).map (fun d => nodesAtDepth d t)

-- The exhaustive witness search covered all trees with <= 9 nodes:
-- Catalan sum 1+1+2+5+14+42+132+429+1430 = 2,056.
theorem catalan_sum_9 : 1 + 1 + 2 + 5 + 14 + 42 + 132 + 429 + 1430 = 2056 := by
  decide

-- W1 -- same (L_w, d, s) = (8, 1, 3), different d' and s'.
-- T1 = ((), (), ()), T2 = (((),), ()).
def w1t1 : HTree := HTree.node [hLeaf, hLeaf, hLeaf]

def w1t2 : HTree := HTree.node [HTree.node [hLeaf], hLeaf]

theorem w1_observables :
    (wordLen w1t1, lastLeafDepth w1t1, obsS w1t1) = (8, 1, 3) ∧
    (wordLen w1t2, lastLeafDepth w1t2, obsS w1t2) = (8, 1, 3) := by decide

theorem w1_successors :
    (lastLeafDepth (hydraStep w1t1), obsS (hydraStep w1t1)) = (1, 2) ∧
    (lastLeafDepth (hydraStep w1t2), obsS (hydraStep w1t2)) = (2, 1) := by
  decide

-- W1 blocks the encoding: a step determined by (L_w, d, s) cannot give
-- d' = 1, s' = 2 on T1 and d' = 2, s' = 1 on T2.
theorem w1_blocks_encoding
    (isCounterProgramStep : HTree → HTree → Prop)
    (hFunc : ∀ t₁ t₂ : HTree,
      (wordLen t₁, lastLeafDepth t₁, obsS t₁)
        = (wordLen t₂, lastLeafDepth t₂, obsS t₂) →
      isCounterProgramStep t₁ (hydraStep t₁) →
      isCounterProgramStep t₂ (hydraStep t₂) →
      (lastLeafDepth (hydraStep t₁), obsS (hydraStep t₁))
        = (lastLeafDepth (hydraStep t₂), obsS (hydraStep t₂))) :
    ¬ (isCounterProgramStep w1t1 (hydraStep w1t1) ∧
       isCounterProgramStep w1t2 (hydraStep w1t2)) := by
  intro h
  have hObs : (wordLen w1t1, lastLeafDepth w1t1, obsS w1t1)
      = (wordLen w1t2, lastLeafDepth w1t2, obsS w1t2) := by decide
  have heq := hFunc w1t1 w1t2 hObs h.1 h.2
  have hne : (lastLeafDepth (hydraStep w1t1), obsS (hydraStep w1t1))
      ≠ (lastLeafDepth (hydraStep w1t2), obsS (hydraStep w1t2)) := by decide
  exact hne heq

-- W2 -- same (L_w, d, s, h) = (10, 3, 1, 0), same growth and d' = 2,
-- different s' = 2 vs 3. Enriching with h does not save the encoding.
-- T1 = ((), (((),),)), T2 = (((), ((),)),).
def w2t1 : HTree := HTree.node [hLeaf, HTree.node [HTree.node [hLeaf]]]

def w2t2 : HTree :=
  HTree.node [HTree.node [hLeaf, HTree.node [hLeaf]]]

theorem w2_observables :
    (wordLen w2t1, lastLeafDepth w2t1, obsS w2t1, obsH w2t1) = (10, 3, 1, 0) ∧
    (wordLen w2t2, lastLeafDepth w2t2, obsS w2t2, obsH w2t2) = (10, 3, 1, 0) := by
  decide

theorem w2_successors :
    nodeCount (hydraStep w2t1) = nodeCount w2t1 ∧
    nodeCount (hydraStep w2t2) = nodeCount w2t2 ∧
    lastLeafDepth (hydraStep w2t1) = 2 ∧
    lastLeafDepth (hydraStep w2t2) = 2 ∧
    obsS (hydraStep w2t1) = 2 ∧ obsS (hydraStep w2t2) = 3 := by decide

-- W3 -- same depth profile (1, 2, 1), different growth 0 vs -1.
-- T1 = ((), ((),)), T2 = (((),), ()).
def w3t1 : HTree := HTree.node [hLeaf, HTree.node [hLeaf]]

def w3t2 : HTree := HTree.node [HTree.node [hLeaf], hLeaf]

theorem w3_observables :
    depthProfile w3t1 = [1, 2, 1] ∧ depthProfile w3t2 = [1, 2, 1] := by decide

theorem w3_successors :
    nodeCount (hydraStep w3t1) = nodeCount w3t1 ∧
    nodeCount (hydraStep w3t2) = nodeCount w3t2 - 1 := by decide

-- The single-step length change (note section 3.3): Delta N = -1 + n*s
-- if d >= 2, Delta N = -1 if d = 1, at k = 1 (n = 1). As Nat facts:
-- W2 (d = 3) has Delta N = 0 = -1 + 1*1; W3 T2 (d = 1) has Delta N = -1.
theorem w2_length_change :
    nodeCount (hydraStep w2t1) = nodeCount w2t1 - 1 + 1 * obsS w2t1 ∧
    nodeCount (hydraStep w2t2) = nodeCount w2t2 - 1 + 1 * obsS w2t2 := by
  decide

-- The node-count update N' = N - 1 + k*s is doubly blocked (note
-- section 3.3): it needs s as a counter, whose update is non-functional
-- by W1/W2 above, and the update itself is not affine in the tool's
-- language (updates must be x |-> +/-x + const; the tool rejects the
-- update with ValueError). The non-affine part is a claim about
-- ai_counter.py's update language, not a Lean fact, so it is recorded
-- here as a comment only, not as a theorem.
