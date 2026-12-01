/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
public import NavierStokes.Nonuniqueness.Ball.QMatrix.NodeWeightSound
public import NavierStokes.Nonuniqueness.Ball.QMatrix.AngularSound
public import NavierStokes.Nonuniqueness.Ball.QTables.QBudget

/-!
# Accuracy of the node weights of the assembly

The node weight of frame slot pair `j` of a block at node `k` is the rounded sum
`c = ⌊(∑ₙ Tₙ G'ₙ + 2 ^ 59) / 2 ^ 60⌋` of the angular values `Tₙ` of the pair and the radial
combinations `G'ₙ` of the node (`weightAt_eq`). With the angular values within `7` of
`2 ^ 54` times the angular integrals and the radial combinations from the rounded weighted
modes, `c / 2 ^ 48` lies within `900 / 2 ^ 48` of `h wᵢ x² ∑ₙ Aₙ ∑ₘ qₘₙ ρₘ(π x / 64)`
(`abs_weightAt_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile Finset Real

/-! ### Frame slot pairs -/

/-- The frame index of the row factor of frame slot pair `j`. -/
def fpI (kA kB : ModeKind) (j : ℕ) : Fin 3 :=
  match kA, kB with
  | .meridional, .meridional => if j < 2 then 0 else 1
  | .meridional, .azimuthal => if j = 0 then 0 else 1
  | .azimuthal, _ => 2

/-- The frame index of the column factor of frame slot pair `j`. -/
def fpJ (kA kB : ModeKind) (j : ℕ) : Fin 3 :=
  match kA, kB with
  | .meridional, .meridional => if j % 2 = 0 then 0 else 1
  | .azimuthal, .meridional => if j = 0 then 0 else 1
  | _, .azimuthal => 2

/-- For any valid frame-slot pair `j`, the row component has the canonical radial frame
weight of its mode kind, and its reduced component selector is exactly `fpRow kA kB j`. -/
theorem fp_row_facts {kA kB : ModeKind} {j : ℕ} (hj : j < fpCount kA kB) (α : ℝ) :
    radialFrameWeight kA α (fpI kA kB j) =
        radialFrameWeight kA α (if kA = .meridional then 0 else 2) ∧
      min (radialFrameComponent kA (fpI kA kB j)) 1 = fpRow kA kB j := by
  cases kA <;> cases kB <;> simp only [fpCount] at hj <;> interval_cases j <;>
    simp [radialFrameWeight, radialFrameComponent, fpI, fpRow]

/-- For any valid frame-slot pair `j`, the column component has the canonical radial frame
weight of its mode kind, and its reduced component selector is exactly `fpCol kA kB j`. -/
theorem fp_col_facts {kA kB : ModeKind} {j : ℕ} (hj : j < fpCount kA kB) (α : ℝ) :
    radialFrameWeight kB α (fpJ kA kB j) =
        radialFrameWeight kB α (if kB = .meridional then 0 else 2) ∧
      min (radialFrameComponent kB (fpJ kA kB j)) 1 = fpCol kA kB j := by
  cases kA <;> cases kB <;> simp only [fpCount] at hj <;> interval_cases j <;>
    simp [radialFrameWeight, radialFrameComponent, fpJ, fpCol]

/-- For each valid frame pair, its stored entry index selects exactly the compensation matrix entry
at the corresponding physical frame indices. -/
theorem fpEntry_eq {kA kB : ModeKind} {j : ℕ} (hj : j < fpCount kA kB) :
    fpEntry kA kB j = compensationSlot (fpI kA kB j) (fpJ kA kB j) := by
  cases kA <;> cases kB <;> simp only [fpCount] at hj <;> interval_cases j <;> rfl

/-- A valid frame-pair index selects its cached angular row together with the bias-correction
constant computed from that same row. -/
theorem pairAt_blockAngularRows (G G' : ModeGroup) {j : ℕ} (hj : j < fpCount G.kind G'.kind) :
    pairAt (blockAngularRows G G') j =
      (angularRowFast G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j),
        cNodeConst (angularRowFast G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j))) := by
  obtain ⟨kA, lA, _, _⟩ := G
  obtain ⟨kB, lB, _, _⟩ := G'
  cases kA <;> cases kB <;> simp only [fpCount] at hj <;> interval_cases j <;> rfl

/-- The coefficient sums of the angular factors of degree `l` are at most `64 · 4 ^ l`. -/
def angularCoeffSumCheck (l : ℕ) : Bool :=
  Nat.ble (natSum (l / 2 + 1) (angularCoeff l)) (64 * 4 ^ l) &&
    Nat.ble (natSum (l / 2 + 1) (angularSinCoeff l)) (64 * 4 ^ l)

/-- For every degree below 100, both cosine and sine coefficient sums are at most `64 * 4^l`; these
bounds control the weights of both product-to-sum runs. -/
theorem angularCoeffSumCheck_all : ∀ l : Fin 100, angularCoeffSumCheck l = true := by
  cega [fast, batch := 10]

/-- Reversing a finite coefficient row preserves its total weight, including the empty row. -/
theorem natSum_reverseCoeffs (J : ℕ) (v : ℕ → ℕ) :
    natSum J (PDE.Analysis.reverseCoeffs J v) = natSum J v := by
  rw [natSum_eq_sum, natSum_eq_sum]
  exact sum_range_reflect v J

private theorem add_mul_le {a b c d A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ A)
    (hd : d ≤ B) : a * b + c * d ≤ 2 * A * B := by
  have h1 := Nat.mul_le_mul ha hb
  have h2 := Nat.mul_le_mul hc hd
  rw [two_mul, add_mul]
  exact Nat.add_le_add h1 h2

/-- The weight of the angular values of degrees `l, l' < 100` is at most
`2 (64 · 4 ^ l) (64 · 4 ^ l')`. -/
theorem angularWeightFast_le {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3}
    (hl : l < 100) (hl' : l' < 100) :
    angularWeightFast k l k' l' i j ≤ 2 * (64 * 4 ^ l) * (64 * 4 ^ l') := by
  have h1 := angularCoeffSumCheck_all ⟨l, hl⟩
  have h2 := angularCoeffSumCheck_all ⟨l', hl'⟩
  simp only [angularCoeffSumCheck, Bool.and_eq_true, Nat.ble_eq] at h1 h2
  unfold angularWeightFast collectedAngularSum
  rcases angularFactorKind_cases k i with h | h | h <;>
    rcases angularFactorKind_cases k' j with h' | h' | h' <;>
    simp only [h, h', weightFast, natSum_reverseCoeffs, id]
  · exact add_mul_le h1.1 h2.1 h1.1 h2.1
  · exact add_mul_le h1.1 h2.2 h1.1 h2.2
  · omega
  · rw [Nat.mul_comm (natSum (l' / 2 + 1) (angularCoeff l'))]
    exact add_mul_le h1.2 h2.1 h1.2 h2.1
  · exact add_mul_le h1.2 h2.2 h1.2 h2.2
  all_goals omega

/-- The angular check of a frame slot pair: the row is stored. -/
def angularPairCheck (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : Bool :=
  !Nat.beq (angularRowFast k l k' l' i j) 0

/-- The angular checks of all frame slot pairs of a block. -/
def blockAngularCheck (G G' : ModeGroup) : Bool :=
  natAll (fpCount G.kind G'.kind) fun j ↦
    angularPairCheck G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j)

/-- The angular values of a checked pair are within `7` of `2 ^ 54` times the angular integrals
and below `2 ^ 63`. -/
theorem angularPairCheck_spec {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3}
    (hl : l < 100) (hl' : l' < 100) (h : angularPairCheck k l k' l' i j = true) :
    angularRowFast k l k' l' i j = angularModeRow k l k' l' i j ∧
      ∀ n < 150, |(angularModeFixed k l k' l' i j n : ℝ)| < 2 ^ 63 ∧
        |(angularModeFixed k l k' l' i j n : ℝ) -
          2 ^ 54 * compensationAngularIntegral k l k' l' i j n| ≤ 7 := by
  unfold angularPairCheck at h
  simp only [Bool.not_eq_true'] at h
  have h0' : angularRowFast k l k' l' i j ≠ 0 := fun h' ↦ by simp [h'] at h
  obtain ⟨hrow, hc⟩ := angularRowFast_spec hl hl' h0'
  refine ⟨hrow, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hc' := hc
    unfold angularModeCheck at hc'
    simp only [Bool.and_eq_true, natAll_eq_true, Nat.blt_eq] at hc'
    have := hc'.2 n hn
    have h63 : ((angularModeFixed k l k' l' i j n).natAbs : ℝ) < 2 ^ 63 := by exact_mod_cast this
    rwa [Nat.cast_natAbs, Int.cast_abs] at h63
  · have ha := abs_angularModeFixed_sub_le (n := n) (by omega) (by omega) hc hn
    refine ha.trans ?_
    rw [← angularWeightFast_eq]
    have hW : (angularWeightFast k l k' l' i j : ℝ) ≤ 2 * (64 * 4 ^ l) * (64 * 4 ^ l') := by
      exact_mod_cast angularWeightFast_le hl hl'
    have hpos : (0 : ℝ) < 2 ^ (20 + 2 * (l + l')) := by positivity
    have e : (2 : ℝ) ^ (20 + 2 * (l + l')) = 2 ^ 20 * (4 ^ l * 4 ^ l') := by
      rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_add]
    have : 793 * (angularWeightFast k l k' l' i j : ℝ) / 2 ^ (20 + 2 * (l + l')) ≤ 13 / 2 := by
      rw [div_le_iff₀ hpos, e]
      have h4 : (0 : ℝ) < 4 ^ l * 4 ^ l' := by positivity
      have hW' : (angularWeightFast k l k' l' i j : ℝ) ≤ 8192 * (4 ^ l * 4 ^ l') :=
        hW.trans (le_of_eq (by ring))
      calc 793 * (angularWeightFast k l k' l' i j : ℝ) ≤ 793 * (8192 * (4 ^ l * 4 ^ l')) :=
            mul_le_mul_of_nonneg_left hW' (by norm_num)
        _ ≤ 13 / 2 * (2 ^ 20 * (4 ^ l * 4 ^ l')) := by
            have e1 : (793 : ℝ) * (8192 * (4 ^ l * 4 ^ l')) = 6496256 * (4 ^ l * 4 ^ l') := by
              ring
            have e2 : (13 / 2 : ℝ) * (2 ^ 20 * (4 ^ l * 4 ^ l')) = 6815744 * (4 ^ l * 4 ^ l') := by
              ring
            rw [e1, e2]
            linarith
    linarith

/-- The node weight of a block from the angular values and the radial combinations. -/
theorem weightAt_eq {G G' : ModeGroup} {k j : ℕ} (hk : k < 768) (hj : j < fpCount G.kind G'.kind)
    (hl : G.degree < 100) (hl' : G'.degree < 100)
    (hc : angularPairCheck G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) = true) :
    (weightAt G G' (blockAngularRows G G') k j : ℤ) - 2 ^ 140 =
      (∑ n ∈ range 150, angularModeFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) n *
        ((slot 136 n (gNodeRowStored (fpEntry G.kind G'.kind j) (k / 32) (k % 32)) : ℤ) - 2 ^ 63) +
          2 ^ 59) / 2 ^ 60 := by
  obtain ⟨hrow, hT⟩ := angularPairCheck_spec hl hl' hc
  set T := angularModeFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j) with hTdef
  set g := gNodeRowStored (fpEntry G.kind G'.kind j) (k / 32) (k % 32) with hg
  have hT63 : ∀ n < 150, |T n| < 2 ^ 63 := fun n hn ↦ by
    have := (hT n hn).1
    exact_mod_cast this
  have htf : ∀ q, (T (149 - q) + 2 ^ 63).toNat < 2 ^ 64 := fun q ↦ by
    have := hT63 (149 - q) (by omega)
    rw [abs_lt] at this
    omega
  have hglt : g < 2 ^ (136 * 150) := slot_lt _ _ _
  have hgf : ∀ q, slot 136 q g < 2 ^ 64 := fun q ↦ by
    rcases lt_or_ge q 150 with hq | hq
    · exact gNodeRowStored_slot_lt _ (by omega) (Nat.mod_lt _ (by norm_num)) hq
    · rw [slot_eq_zero_of_lt hglt hq]
      norm_num
  have hgAt : gAt k (fpEntry G.kind G'.kind j) = packSlots 136 150 fun q ↦ slot 136 q g := by
    rw [gAt, gNodeRowTwo_eq _ _ (Nat.mod_lt _ (by norm_num)), packSlots_slot hglt]
  unfold weightAt fpWeight
  rw [pairAt_blockAngularRows G G' hj, hrow]
  dsimp only
  rw [hgAt]
  unfold angularModeRow
  rw [← hTdef, cNodeFast_eq htf hgf, add_sub_cancel_right]
  congr 2
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' : n < 150 := mem_range.mp hn
  have hpos := hT63 n hn'
  rw [abs_lt] at hpos
  rw [show 149 - (149 - n) = n by omega, Int.toNat_of_nonneg (by omega), add_sub_cancel_right]

/-! ### The weighted radial modes and the radial combinations -/

/-- The weight `h wᵢ x²` of node `i` of panel `p`. -/
def nodeW (p : ℕ) (i : Fin 32) : ℝ :=
  32 / 24 / 2 * radialRule.weight i * radialRule.panelNode 0 32 24 p i ^ 2

/-- The radial quadrature weight, including the squared-radius factor, is nonnegative at every
natural panel index. -/
theorem nodeW_nonneg (p : ℕ) (i : Fin 32) : 0 ≤ nodeW p i :=
  mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast (radialRule_weight_pos i).le))
    (sq_nonneg _)

/-- Every node of the 24-panel rule has radial weight at most 129, using the stored weight enclosure
to obtain a uniform product-error constant. -/
theorem nodeW_le {p : ℕ} (hp : p < 24) (i : Fin 32) : nodeW p i ≤ 129 := by
  have h := abs_nodeWeight_sub_le hp i
  have hk : (32 * p + i) / 32 = p ∧ (32 * p + i) % 32 = i := by omega
  have hlt := nodeWeight_lt ⟨32 * p + i, by omega⟩
  simp only [hk.1, hk.2] at hlt
  have hlt' : (nodeWeight p i : ℝ) < 2 ^ 71 := by exact_mod_cast hlt
  rw [abs_le] at h
  unfold nodeW
  nlinarith [h.1]

/-- All six compensation entries use one of two radial mode families; selecting entry zero or two by
`rhoType` preserves the radial mode exactly. -/
theorem compensationRadialMode_rhoType (s : Fin 6) (m : ℕ) (t : ℝ) :
    compensationRadialMode (if rhoType s = 0 then 0 else 2) m t = compensationRadialMode s m t := by
  fin_cases s <;> rfl

/-- The weighted radial mode `m` of entry `s` at node `i` of panel `p` is within `310000` of
`2 ^ 72 h wᵢ x² ρₘ(π x / 64)`. -/
theorem abs_rhoWeighted_sub_le (s : Fin 6) {m p : ℕ} (hm : m < 300) (hp : p < 24) (i : Fin 32) :
    |(rhoWeighted (rhoType s) m p i : ℝ) - 2 ^ 72 * nodeW p i *
        compensationRadialMode s m (π * radialRule.panelNode 0 32 24 p i / 64)| ≤ 310000 := by
  set ρ := compensationRadialMode s m (π * radialRule.panelNode 0 32 24 p i / 64)
  set A := compensationModeApprox 72 (if rhoType s = 0 then 0 else 2) m (radialNodeU p i)
    (radialNodeV i)
  have hA := abs_compensationModeApprox_node_sub_le (P := 72) (by norm_num)
    (if rhoType s = 0 then 0 else 2) hp i (m := m) (by
      have : 8 * (2 * m + 2) ≤ 8 * 600 := by omega
      exact this.trans (by norm_num))
  rw [compensationRadialMode_rhoType] at hA
  have hρ : |ρ| ≤ 1 := abs_compensationRadialMode_le_one _ _ _
  have hW := abs_nodeWeight_sub_le hp i
  have hR := abs_roundShift_sub_le 64 (by norm_num) ((nodeWeight p i : ℤ) * A)
  have hW0 := nodeW_nonneg p i
  have hW1 := nodeW_le hp i
  have hm' : (4 * (2 * (m : ℝ) + 2)) ≤ 2400 := by
    have : (m : ℝ) ≤ 299 := by exact_mod_cast Nat.le_of_lt_succ hm
    linarith
  have hAabs : |(A : ℝ)| ≤ 2 ^ 72 + 2400 := by
    have h1 : |(A : ℝ) - 2 ^ 72 * ρ| ≤ 2400 := hA.trans hm'
    have h2 : |(2 : ℝ) ^ 72 * ρ| ≤ 2 ^ 72 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [abs_nonneg ρ]
    calc |(A : ℝ)| = |((A : ℝ) - 2 ^ 72 * ρ) + 2 ^ 72 * ρ| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  unfold rhoWeighted
  push_cast at hR
  have e : (nodeWeight p i : ℝ) * A / 2 ^ 64 - 2 ^ 72 * nodeW p i * ρ =
      ((nodeWeight p i : ℝ) - 2 ^ 64 * nodeW p i) * A / 2 ^ 64 +
        nodeW p i * ((A : ℝ) - 2 ^ 72 * ρ) := by ring
  have h1 : |((nodeWeight p i : ℝ) - 2 ^ 64 * nodeW p i) * A / 2 ^ 64| ≤
      1 / 2 * (2 ^ 72 + 2400) / 2 ^ 64 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    gcongr
    · exact hW
  have h2 : |nodeW p i * ((A : ℝ) - 2 ^ 72 * ρ)| ≤ 129 * 2400 := by
    rw [abs_mul, abs_of_nonneg hW0]
    exact mul_le_mul hW1 (hA.trans hm') (abs_nonneg _) (by norm_num)
  calc |(roundShift 64 ((nodeWeight p i : ℤ) * A) : ℝ) - 2 ^ 72 * nodeW p i * ρ|
      = |((roundShift 64 ((nodeWeight p i : ℤ) * A) : ℝ) - (nodeWeight p i : ℝ) * A / 2 ^ 64) +
          (((nodeWeight p i : ℝ) - 2 ^ 64 * nodeW p i) * A / 2 ^ 64 +
            nodeW p i * ((A : ℝ) - 2 ^ 72 * ρ))| := by rw [← e]; ring_nf
    _ ≤ 1 / 2 + (1 / 2 * (2 ^ 72 + 2400) / 2 ^ 64 + 129 * 2400) :=
        (abs_add_le _ _).trans (add_le_add hR ((abs_add_le _ _).trans (add_le_add h1 h2)))
    _ ≤ 310000 := by norm_num

/-- The radial combination `n` of entry `s` at node `i` of panel `p` is within
`1 / 2 + 310000 ∑ₘ |q̂ₘₙ| / 2 ^ 146` of `2 ^ 54 h wᵢ x² ∑ₘ qₘₙ ρₘ(π x / 64)`, with the grid
numerators `q̂ₘₙ = 2 ^ 128 qₘₙ`. -/
theorem abs_gNode_sub_le (s : Fin 6) {p n : ℕ} (hp : p < 24) (i : Fin 32) (hn : n < 150) :
    |((slot 136 n (gNodeRowStored s p i) : ℝ) - 2 ^ 63) - 2 ^ 54 * nodeW p i *
        ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
          compensationRadialMode s m (π * radialRule.panelNode 0 32 24 p i / 64)| ≤
      1 / 2 + 310000 * ∑ m ∈ range 300, |(qNum s m n : ℝ)| / 2 ^ 146 := by
  have h := gNodeRowStored_slot s hp i.isLt hn
  set X := gCombination s p i n with hX
  have hr : (slot 136 n (gNodeRowStored s p i) : ℤ) - 2 ^ 63 = roundShift 146 X := by
    rw [h, roundShift]
    norm_num
  have hr' : ((slot 136 n (gNodeRowStored s p i) : ℝ) - 2 ^ 63) = (roundShift 146 X : ℝ) := by
    exact_mod_cast hr
  have hround := abs_roundShift_sub_le 146 (by norm_num) X
  set ρ := fun m : ℕ ↦ compensationRadialMode s m (π * radialRule.panelNode 0 32 24 p i / 64)
  have hdiff : (X : ℝ) / 2 ^ 146 - 2 ^ 54 * nodeW p i *
      ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 * ρ m =
      ∑ m ∈ range 300, ((rhoWeighted (rhoType s) m p i : ℝ) - 2 ^ 72 * nodeW p i * ρ m) *
        (qNum s m n : ℝ) / 2 ^ 146 := by
    rw [hX, gCombination]
    push_cast
    rw [sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  have hbound : |∑ m ∈ range 300, ((rhoWeighted (rhoType s) m p i : ℝ) - 2 ^ 72 * nodeW p i * ρ m) *
      (qNum s m n : ℝ) / 2 ^ 146| ≤ 310000 * ∑ m ∈ range 300, |(qNum s m n : ℝ)| / 2 ^ 146 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 146), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (abs_rhoWeighted_sub_le s (mem_range.mp hm) hp i)
      (by positivity)
  rw [hr']
  calc |(roundShift 146 X : ℝ) - 2 ^ 54 * nodeW p i *
        ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 * ρ m|
      = |((roundShift 146 X : ℝ) - X / 2 ^ 146) + ((X : ℝ) / 2 ^ 146 - 2 ^ 54 * nodeW p i *
          ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 * ρ m)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hround (hdiff ▸ hbound))

/-! ### The node weights -/

/-- **Rounded products of two rows.** For angular values `Tₙ` within `eT` of `2 ^ 54 Aₙ` and
below `2 ^ 63`, the rounded sum `⌊(∑ₙ Tₙ G'ₙ + 2 ^ 59) / 2 ^ 60⌋` lies within
`1/2 + (eT ∑ |G'ₙ| + (2 ^ 63 + eT) ∑ |G'ₙ - 2 ^ 54 Gₙ|) / 2 ^ 60` of `2 ^ 48 ∑ₙ Aₙ Gₙ`. -/
theorem abs_cNode_sub_le {T Gp : ℕ → ℤ} {A Gt : ℕ → ℝ} {eT : ℝ}
    (hT : ∀ n < 150, |(T n : ℝ) - 2 ^ 54 * A n| ≤ eT) (hT' : ∀ n < 150, |(T n : ℝ)| ≤ 2 ^ 63) :
    |((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) -
        2 ^ 48 * ∑ n ∈ range 150, A n * Gt n| ≤
      1 / 2 + (eT * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        (2 ^ 63 + eT) * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n|) / 2 ^ 60 := by
  set X := ∑ n ∈ range 150, T n * Gp n with hX
  have hround : |((((X + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) - X / 2 ^ 60| ≤ 1 / 2 := by
    have h := abs_roundShift_sub_le 60 (by norm_num) X
    have e : roundShift 60 X = (X + 2 ^ 59) / 2 ^ 60 := by
      rw [roundShift]
      norm_num
    rwa [e] at h
  have hdiff : (X : ℝ) / 2 ^ 60 - 2 ^ 48 * ∑ n ∈ range 150, A n * Gt n =
      (∑ n ∈ range 150, (((T n : ℝ) - 2 ^ 54 * A n) * Gp n +
        2 ^ 54 * A n * ((Gp n : ℝ) - 2 ^ 54 * Gt n))) / 2 ^ 60 := by
    rw [hX]
    push_cast
    rw [mul_sum, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    ring
  have hA : ∀ n < 150, |(2 : ℝ) ^ 54 * A n| ≤ 2 ^ 63 + eT := fun n hn ↦ by
    have h1 := hT n hn
    have h2 := hT' n hn
    calc |(2 : ℝ) ^ 54 * A n| = |(T n : ℝ) - ((T n : ℝ) - 2 ^ 54 * A n)| := by ring_nf
      _ ≤ |(T n : ℝ)| + |(T n : ℝ) - 2 ^ 54 * A n| := abs_sub _ _
      _ ≤ _ := add_le_add h2 h1
  have hsum : |∑ n ∈ range 150, (((T n : ℝ) - 2 ^ 54 * A n) * Gp n +
        2 ^ 54 * A n * ((Gp n : ℝ) - 2 ^ 54 * Gt n))| ≤
      eT * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        (2 ^ 63 + eT) * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn ↦ ?_
    have hn' := mem_range.mp hn
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hT n hn') (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA n hn') (abs_nonneg _)
  calc |((((X + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) - 2 ^ 48 * ∑ n ∈ range 150, A n * Gt n|
      = |(((((X + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) - X / 2 ^ 60) +
          ((X : ℝ) / 2 ^ 60 - 2 ^ 48 * ∑ n ∈ range 150, A n * Gt n)| := by ring_nf
    _ ≤ 1 / 2 + (eT * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        (2 ^ 63 + eT) * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n|) / 2 ^ 60 := by
      refine (abs_add_le _ _).trans (add_le_add hround ?_)
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
      exact div_le_div_of_nonneg_right hsum (by positivity)

/-- The node `k` of the composite rule: node `k % 32` of panel `k / 32`. -/
def nodeR (k : ℕ) : ℝ := radialRule.panelNode 0 32 24 (k / 32) ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩

/-- The weight `h wᵢ x²` of node `k`. -/
def nodeWAt (k : ℕ) : ℝ := nodeW (k / 32) ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩

/-- **Node weights.** The node weight of frame slot pair `j` of a block at node `k` lies within
`900 / 2 ^ 48` of `h wᵢ x² ∑ₙ Aₙ ∑ₘ qₘₙ ρₘ(π x / 64)`, for the angular integrals `Aₙ` of the pair
and the coefficients `qₘₙ` of its stored entry. -/
theorem abs_weightAt_sub_le {G G' : ModeGroup} {k j : ℕ} (hk : k < 768)
    (hj : j < fpCount G.kind G'.kind) (hl : G.degree < 100) (hl' : G'.degree < 100)
    (hc : angularPairCheck G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) = true) :
    |((weightAt G G' (blockAngularRows G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 - nodeWAt k *
        ∑ n ∈ range 150, compensationAngularIntegral G.kind G.degree G'.kind G'.degree
          (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n *
          ∑ m ∈ range 300, (qNum (fpEntry G.kind G'.kind j) m n : ℝ) / 2 ^ 128 *
            compensationRadialMode (fpEntry G.kind G'.kind j) m (π * nodeR k / 64)| ≤
      900 / 2 ^ 48 := by
  have hp : k / 32 < 24 := by omega
  set i : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
  set s := fpEntry G.kind G'.kind j
  obtain ⟨-, hT⟩ := angularPairCheck_spec hl hl' hc
  have hw := weightAt_eq hk hj hl hl' hc
  set T := angularModeFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j)
  set A := compensationAngularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j)
  set Gp : ℕ → ℤ := fun n ↦ (slot 136 n (gNodeRowStored s (k / 32) (k % 32)) : ℤ) - 2 ^ 63
  set Gt : ℕ → ℝ := fun n ↦ nodeWAt k * ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
    compensationRadialMode s m (π * nodeR k / 64)
  have hc' := abs_cNode_sub_le (T := T) (Gp := Gp) (A := A) (Gt := Gt) (eT := 7)
    (fun n hn ↦ (hT n hn).2) (fun n hn ↦ (hT n hn).1.le)
  have hG : ∀ n < 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| ≤
      1 / 2 + 310000 * ∑ m ∈ range 300, |(qNum s m n : ℝ)| / 2 ^ 146 := fun n hn ↦ by
    have := abs_gNode_sub_le s hp i hn
    simp only [Gp, Gt]
    push_cast
    convert this using 2
    simp only [nodeWAt, nodeR, i]
    ring
  have hQ := sum_abs_qNum_le s
  have hGsum : ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| ≤ 90 := by
    calc ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n|
        ≤ ∑ n ∈ range 150, (1 / 2 + 310000 * ∑ m ∈ range 300, |(qNum s m n : ℝ)| / 2 ^ 146) :=
          sum_le_sum fun n hn ↦ hG n (mem_range.mp hn)
      _ = 75 + 310000 / 2 ^ 146 * ∑ m ∈ range 300, ∑ n ∈ range 150, |(qNum s m n : ℝ)| := by
          rw [sum_add_distrib, sum_comm]
          simp only [sum_const, card_range, nsmul_eq_mul, ← sum_div, ← mul_sum]
          ring
      _ ≤ 75 + 310000 / 2 ^ 146 * (12 * 2 ^ 128) := by gcongr
      _ ≤ 90 := by norm_num
  have hWk : nodeWAt k ≤ 129 := nodeW_le hp i
  have hW0 : 0 ≤ nodeWAt k := nodeW_nonneg _ _
  have hGt : ∑ n ∈ range 150, |(2 : ℝ) ^ 54 * Gt n| ≤ 2 ^ 54 * 129 * 12 := by
    calc ∑ n ∈ range 150, |(2 : ℝ) ^ 54 * Gt n|
        ≤ ∑ n ∈ range 150, 2 ^ 54 * (129 * ∑ m ∈ range 300, |(qNum s m n : ℝ)| / 2 ^ 128) := by
          refine sum_le_sum fun n _ ↦ ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [Gt]
          rw [abs_mul, abs_of_nonneg hW0]
          refine mul_le_mul hWk ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_))
            (abs_nonneg _) (by norm_num)
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
          exact mul_le_of_le_one_right (by positivity) (abs_compensationRadialMode_le_one _ _ _)
      _ = 2 ^ 54 * 129 * ((∑ m ∈ range 300, ∑ n ∈ range 150, |(qNum s m n : ℝ)|) / 2 ^ 128) := by
          rw [sum_comm]
          simp only [mul_sum, sum_div]
          refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ 2 ^ 54 * 129 * ((12 * 2 ^ 128) / 2 ^ 128) := by gcongr
      _ = 2 ^ 54 * 129 * 12 := by field_simp
  have hGp : ∑ n ∈ range 150, |(Gp n : ℝ)| ≤ 2 ^ 54 * 129 * 12 + 90 := by
    calc ∑ n ∈ range 150, |(Gp n : ℝ)|
        ≤ ∑ n ∈ range 150, (|(2 : ℝ) ^ 54 * Gt n| + |(Gp n : ℝ) - 2 ^ 54 * Gt n|) :=
          sum_le_sum fun n _ ↦ by
            calc |(Gp n : ℝ)| = |2 ^ 54 * Gt n + ((Gp n : ℝ) - 2 ^ 54 * Gt n)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hGt hGsum
  have hw' : ((weightAt G G' (blockAngularRows G G') k j : ℝ) - 2 ^ 140) =
      ((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) := by exact_mod_cast hw
  have hsplit : nodeWAt k * ∑ n ∈ range 150, A n * ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
      compensationRadialMode s m (π * nodeR k / 64) = ∑ n ∈ range 150, A n * Gt n := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [Gt]
    ring
  rw [hw', hsplit]
  have e : ((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) / 2 ^ 48 -
      ∑ n ∈ range 150, A n * Gt n = (((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) -
        2 ^ 48 * ∑ n ∈ range 150, A n * Gt n) / 2 ^ 48 := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  refine div_le_div_of_nonneg_right (hc'.trans ?_) (by positivity)
  have h7 : (7 : ℝ) * ∑ n ∈ range 150, |(Gp n : ℝ)| ≤ 7 * (2 ^ 54 * 129 * 12 + 90) := by gcongr
  have h8 : ((2 : ℝ) ^ 63 + 7) * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| ≤
      (2 ^ 63 + 7) * 90 := by gcongr
  calc 1 / 2 + (7 * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        (2 ^ 63 + 7) * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n|) / 2 ^ 60
      ≤ 1 / 2 + (7 * (2 ^ 54 * 129 * 12 + 90) + (2 ^ 63 + 7) * 90) / 2 ^ 60 := by
        gcongr
    _ ≤ 900 := by norm_num

end NavierStokes.Nonuniqueness.Ball
