/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnNode
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.GroupSound
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.FamilyShift

/-!
# The outputs of a node of the ball family as a program of the node

## Motivation

A node module of the ball family of the raw residual columns of the odd family of Hou, Wang
and Yang (arXiv:2509.25116v3, (4.78), p. 43) proves six closed statements about literals: five
group checks against the literals of the table rows and one output check against a literal of
the outputs, which is computed from the literals of the table rows. The rule over the nodes
sums the outputs of all nodes. Which function of the node alone do the stored outputs
tabulate, and what do the six checks give for it?

## The idea

The table rows of a node are a program of the node (`ballTables p i`), and so are the outputs
of the node kernel on them (`ballOut p i`), both at the scale `familyShift p` of the panel. A
passed group check says that the stored rows of
the group are the computed ones, so the stored rows of the five groups are `ballTables p i`
when they vanish beyond the fifth group; the passed output check then says that the stored
outputs are `ballOut p i`, and that the flag of each of the five blocks is `1`. The output of
a block is read from its slot of the five outputs side by side, because an output of the node
kernel for 30 fields is below `2 ^ (128 · 931)`.

## Main results

* `wideNodeOut_lt` (scope: all type assignments, sector data, lists of fields and caps): the
  output of the node kernel for a list of `n` fields is below `2 ^ (128 (n (n + 1) + 1))`.
* `blockOut_lt`, `slot_nodeOutputs` (scope: all nodes, scales, stored rows and blocks `g < 5`):
  the slot `g` of the five outputs side by side is the output of the block `g`.
* `outputCheck_spec` (scope: all nodes, scales, stored rows and literals): the three parts of
  a passed output check.
* `ballTables`, `ballOut`, `ballBlockOut`: the table rows, the outputs and the output of a
  block at the node `i` of the panel `p` of the rule with `64` panels, as programs of the node
  (definitions; one example, the November data).
* `eq_ballTables_of_groupCheck`, `ballOut_eq_of_checks`, `ballBlockOut_eq_blockOut`,
  `flag_ballBlockOut_of_checks`, `entryRowsOk_of_outputCheck` (scope: every node and all
  literals that pass the six checks): the stored rows are `ballTables p i`, the stored outputs
  are `ballOut p i`, the output of a block is the node kernel of the block on `ballTables p i`,
  its flag is `1`, and the unscaled entry rows fit `56` bits.
* `NodeChecks p i out`, `nodeChecks_of_checks`, `nodeChecks_of_five` (scope: every node): the
  four facts of a checked node in one proposition, from the six theorems of a node module.

## Relations

`familyShift` (`FamilyShift.lean`), `scaledGroupCheck`, `scaledOutputCheck`
(`ScaledNodeCommand.lean`); `groupCheck_spec` (`GroupSound.lean`); `blockOut_eq`,
`length_nodeFields` (`ColumnNode.lean`);
`wideNodeOut_eq_parts`, `length_widePairRowList` (`Exact/OddBall/NodeModel.lean`); level 8's
`tablePairsPacked_lt`, `tablePairsPacked_snd` (`Ball/QGram/TableNodeSound.lean`); SymLean's
`slot_packed_eq` and `natAll_spec`. The node theorem of a block is `blockOut_cs`
(`ColumnNode.lean`); with `ballBlockOut_eq_blockOut` it speaks of the stored outputs.

## What stays open

No node is checked here: the six checks are hypotheses, and the node modules prove them.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.November (entryKind oddPsiData)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The size of an output of the node kernel -/

/-- **The output of the node kernel for a list of `n` fields is below
`2 ^ (128 (n (n + 1) + 1))`**, for every type assignment, sector data, list of fields and caps:
the pairs fill `n (n + 1)` slots of width `128`, and the flag is one bit above them. -/
theorem wideNodeOut_lt (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (fs : List (ℕ × TableRows)) (ac gc wc : ℕ) :
    wideNodeOut isSin D q μ row0 row1 fs ac gc wc <
      2 ^ (128 * (fs.length * (fs.length + 1) + 1)) := by
  have hP2 : (tablePairsPackedFrom (widePairRowList isSin D q μ row0 row1 fs) (0, 0)).2 =
      fs.length * (fs.length + 1) := by
    rw [tablePairsPacked_snd, length_widePairRowList]
  have hlt := tablePairsPacked_lt (widePairRowList isSin D q μ row0 row1 fs)
  rw [hP2] at hlt
  have hflag : Nat.shiftLeft (if wideGuardsOk isSin D q μ row0 row1 fs ac gc wc then 1 else 0)
      (Nat.mul 128 (fs.length * (fs.length + 1))) ≤ 2 ^ (128 * (fs.length * (fs.length + 1))) := by
    change (if wideGuardsOk isSin D q μ row0 row1 fs ac gc wc then 1 else 0) <<<
      (128 * (fs.length * (fs.length + 1))) ≤ 2 ^ (128 * (fs.length * (fs.length + 1)))
    rw [Nat.shiftLeft_eq]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
      exact Nat.zero_le _
  have hpow : (2 : ℕ) ^ (128 * (fs.length * (fs.length + 1) + 1)) =
      2 ^ (128 * (fs.length * (fs.length + 1))) * 2 ^ 128 := by
    rw [← pow_add, Nat.mul_add, Nat.mul_one]
  have htwo : (2 : ℕ) ≤ 2 ^ 128 := by norm_num
  rw [wideNodeOut_eq_parts, hP2, hpow]
  calc Nat.add (tablePairsPackedFrom (widePairRowList isSin D q μ row0 row1 fs) (0, 0)).1
        (Nat.shiftLeft (if wideGuardsOk isSin D q μ row0 row1 fs ac gc wc then 1 else 0)
          (Nat.mul 128 (fs.length * (fs.length + 1))))
      < 2 ^ (128 * (fs.length * (fs.length + 1))) +
          2 ^ (128 * (fs.length * (fs.length + 1))) := Nat.add_lt_add_of_lt_of_le hlt hflag
    _ = 2 ^ (128 * (fs.length * (fs.length + 1))) * 2 := (Nat.mul_two _).symm
    _ ≤ 2 ^ (128 * (fs.length * (fs.length + 1))) * 2 ^ 128 := Nat.mul_le_mul_left _ htwo

/-- The output of the node kernel of a block of the family, 30 fields, is below
`2 ^ (128 · 931)`, at every node, scale and stored rows. -/
theorem blockOut_lt (u v s : ℕ) (tabs : ℕ → ℕ) (g : ℕ) :
    blockOut u v s tabs g < 2 ^ (128 * 931) := by
  have h := wideNodeOut_lt entryKind oddPsiData (scaledEntryRows s u v) gramMomentZ
    (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
    (nodeFields tabs g) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)
  have he : 128 * (30 * (30 + 1) + 1) = 128 * 931 := by norm_num
  rw [length_nodeFields, he] at h
  rw [blockOut_eq]
  exact h

/-- The five outputs of a node side by side are the packed number of the outputs of the five
blocks, in slots of width `128 · 931`. By definition. -/
theorem nodeOutputs_eq_packSlots (u v s : ℕ) (tabs : ℕ → ℕ) :
    nodeOutputs u v s tabs = packSlots (128 * 931) 5 (blockOut u v s tabs) :=
  rfl

/-- **The slot `g < 5` of the five outputs of a node is the output of the block `g`**, at
every node, scale and stored rows. -/
theorem slot_nodeOutputs (u v s : ℕ) (tabs : ℕ → ℕ) {g : ℕ} (hg : g < 5) :
    slot (128 * 931) g (nodeOutputs u v s tabs) = blockOut u v s tabs g := by
  rw [nodeOutputs_eq_packSlots, slot_packed_eq (fun k _ ↦ blockOut_lt u v s tabs k), ite_eq_left hg]

/-! ### The parts of a passed output check -/

/-- **The three parts of a passed output check**, at every node, scale, stored rows and
literal: the five outputs side by side are the literal, the unscaled entry rows fit `56` bits,
and the flag of each of the five blocks, the slot `930` of its slot, is `1`. -/
theorem outputCheck_spec {u v s : ℕ} {tabs : ℕ → ℕ} {out : ℕ}
    (h : outputCheck u v s tabs out = true) :
    nodeOutputs u v s tabs = out ∧ entryRowsOk u v = true ∧
      ∀ g < 5, slot 128 930 (slot (128 * 931) g out) = 1 := by
  unfold outputCheck at h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  exact ⟨Nat.eq_of_beq_eq_true h1, h2, fun g hg ↦ Nat.eq_of_beq_eq_true (natAll_spec h3 hg)⟩

/-! ### The node of the family -/

/-- **The table rows of the group `g` at the node `i` of the panel `p` of the rule with `64`
panels, as a program of the node**: `scaledGroupTables (familyShift p) p i g`, the rows at the
scale of the panel, for the five groups, and `0` beyond them. -/
def ballTables (p i g : ℕ) : ℕ := if g < 5 then scaledGroupTables (familyShift p) p i g else 0

/-- **The outputs of the five blocks at the node `i` of the panel `p`, as a program of the
node**: the node kernel on the computed table rows `ballTables p i`. -/
def ballOut (p i : ℕ) : ℕ := scaledNodeOutputs (familyShift p) p i (ballTables p i)

/-- The output of the block `g` at the node `i` of the panel `p`: the slot `g` of `ballOut p i`.
The first two arguments of the rule over the nodes are the panel and the node, so the block
comes first. -/
def ballBlockOut (g p i : ℕ) : ℕ := slot (128 * 931) g (ballOut p i)

/-- **Stored table rows that pass the five group checks of a node are the computed ones.** If
`tabs g` passes the group check of the node `i` of the panel `p` for every `g < 5` and
vanishes for `g ≥ 5`, then `tabs` is `ballTables p i`. -/
theorem eq_ballTables_of_groupCheck {p i : ℕ} {tabs : ℕ → ℕ}
    (hg : ∀ g < 5, scaledGroupCheck (familyShift p) p i g (tabs g) = true)
    (h0 : ∀ g, 5 ≤ g → tabs g = 0) : tabs = ballTables p i := by
  funext g
  unfold ballTables
  split_ifs with h
  · have h' : groupCheck (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i)
        (gramNodeV 64 i) (familyShift p) g (tabs g) = true := hg g h
    exact (groupCheck_spec h').2.2.2.symm
  · exact h0 g (by omega)

/-- **Stored outputs that pass the output check of a node are the computed ones.** If the
stored table rows `tabs` pass the five group checks of the node `i` of the panel `p` and vanish
beyond the fifth group, and the literal `out` passes the output check on them, then `out` is
`ballOut p i`. -/
theorem ballOut_eq_of_checks {p i : ℕ} {tabs : ℕ → ℕ} {out : ℕ}
    (hg : ∀ g < 5, scaledGroupCheck (familyShift p) p i g (tabs g) = true)
    (h0 : ∀ g, 5 ≤ g → tabs g = 0)
    (ho : scaledOutputCheck (familyShift p) p i tabs out = true) : ballOut p i = out := by
  have ho' : outputCheck (gramNodeU p i) (gramNodeV 64 i) (familyShift p) tabs out = true := ho
  rw [eq_ballTables_of_groupCheck hg h0] at ho'
  exact (outputCheck_spec ho').1

/-- **The output of a block of a node of the family is the node kernel of the block on the
computed table rows**, for every node and block `g < 5`. -/
theorem ballBlockOut_eq_blockOut (p i : ℕ) {g : ℕ} (hg : g < 5) :
    ballBlockOut g p i =
      blockOut (gramNodeU p i) (gramNodeV 64 i) (familyShift p) (ballTables p i) g :=
  slot_nodeOutputs (gramNodeU p i) (gramNodeV 64 i) (familyShift p) (ballTables p i) hg

/-- **The flag of every block of a node that passes its six checks is `1`**: under the
hypotheses of `ballOut_eq_of_checks`, the slot `930` of `ballBlockOut g p i` is `1` for `g < 5`,
so every guard of the node kernel passes. -/
theorem flag_ballBlockOut_of_checks {p i : ℕ} {tabs : ℕ → ℕ} {out : ℕ}
    (hg : ∀ g < 5, scaledGroupCheck (familyShift p) p i g (tabs g) = true)
    (h0 : ∀ g, 5 ≤ g → tabs g = 0)
    (ho : scaledOutputCheck (familyShift p) p i tabs out = true) {g : ℕ} (hgl : g < 5) :
    slot 128 930 (ballBlockOut g p i) = 1 := by
  have ho' : outputCheck (gramNodeU p i) (gramNodeV 64 i) (familyShift p) tabs out = true := ho
  unfold ballBlockOut
  rw [ballOut_eq_of_checks hg h0 ho]
  exact (outputCheck_spec ho').2.2 g hgl

/-- A passed output check of a node of the family gives that the unscaled entry rows of the
node fit `56` bits, whatever the stored rows and the literal. -/
theorem entryRowsOk_of_outputCheck {p i : ℕ} {tabs : ℕ → ℕ} {out : ℕ}
    (ho : scaledOutputCheck (familyShift p) p i tabs out = true) :
    entryRowsOk (gramNodeU p i) (gramNodeV 64 i) = true := by
  have ho' : outputCheck (gramNodeU p i) (gramNodeV 64 i) (familyShift p) tabs out = true := ho
  exact (outputCheck_spec ho').2.1

/-! ### What a node module gives -/

/-- **A node of the family that passed its six checks, with its stored outputs `out`.** The
outputs of the node are `out`, the flag of each of its five blocks is `1`, the unscaled entry
rows fit `56` bits, and the computed table rows of each group pass the group check (the check
of the row program of its five fields and of the eigenfunction, and the sums of its rows). -/
structure NodeChecks (p i out : ℕ) : Prop where
  /-- The outputs of the node are the stored literal. -/
  out_eq : ballOut p i = out
  /-- The flag of each of the five blocks is `1`. -/
  flags : ∀ g < 5, slot 128 930 (ballBlockOut g p i) = 1
  /-- The unscaled entry rows of the node fit `56` bits. -/
  entry : entryRowsOk (gramNodeU p i) (gramNodeV 64 i) = true
  /-- The computed table rows of each group pass the group check. -/
  groups : ∀ g < 5, scaledGroupCheck (familyShift p) p i g (ballTables p i g) = true

/-- **The six checks of a node give `NodeChecks`**, for stored table rows that vanish beyond
the fifth group. -/
theorem nodeChecks_of_checks {p i : ℕ} {tabs : ℕ → ℕ} {out : ℕ}
    (hg : ∀ g < 5, scaledGroupCheck (familyShift p) p i g (tabs g) = true)
    (h0 : ∀ g, 5 ≤ g → tabs g = 0)
    (ho : scaledOutputCheck (familyShift p) p i tabs out = true) : NodeChecks p i out where
  out_eq := ballOut_eq_of_checks hg h0 ho
  flags _ hgl := flag_ballBlockOut_of_checks hg h0 ho hgl
  entry := entryRowsOk_of_outputCheck ho
  groups g hgl := by
    rw [← eq_ballTables_of_groupCheck hg h0]
    exact hg g hgl

/-- **The six theorems of a node module give `NodeChecks`**: the five group checks against the
literals `t0, …, t4` and the output check on the function that reads these five literals, at the
scale `s` of the node module, which is the scale `familyShift p` of the panel. A module of the
command `oball_node` has `s = nodeShift p` (its checks `ballGroupCheck`, `ballOutputCheck` are
the scaled checks at that scale), a module of `oball_node_at s` has the literal `s`. -/
theorem nodeChecks_of_five {s p i t0 t1 t2 t3 t4 out : ℕ} (hs : familyShift p = s)
    (h0 : scaledGroupCheck s p i 0 t0 = true) (h1 : scaledGroupCheck s p i 1 t1 = true)
    (h2 : scaledGroupCheck s p i 2 t2 = true) (h3 : scaledGroupCheck s p i 3 t3 = true)
    (h4 : scaledGroupCheck s p i 4 t4 = true)
    (ho : scaledOutputCheck s p i (fun g ↦ List.getD [t0, t1, t2, t3, t4] g 0) out = true) :
    NodeChecks p i out := by
  subst hs
  refine nodeChecks_of_checks (tabs := fun g ↦ List.getD [t0, t1, t2, t3, t4] g 0) ?_ ?_ ho
  · intro g hg
    interval_cases g
    exacts [h0, h1, h2, h3, h4]
  · intro g hg
    exact List.getD_eq_default _ _ hg

end NavierStokes.Nonuniqueness.Exact.OddBall
