/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualInstance

/-!
# The stored pairings of a family as sums over the `θ` nodes

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta`: the decoded rows of the node `i` (first
stages `stAt R i`) are `θ` series on the grid `2^-48`, and every stored velocity, pressure and mixed
pairing of the node is `∑_n w̃_n ∑_k (X_a X_b - Z_a Z_b)` with `X` the series of the parity of the
component and `Z` the other one (`litVel_eq`, `litPress_eq`, `litMix_eq`); with the checked pairings
of every node (`R : ResidualNodes 𝒟`) the Gram entries of the stored pairings are the split forms of
the decoded rows (`storedGram_eq_splitForm`). The `θ` weights and the compact pairings are those of
the route.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open PDE.Analysis CAS.Numerics Finset ResidualRows

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-! ### The decoded rows of a node as `θ` series -/

/-- The first-stage vectors of the fields at the node `i`. -/
def stAt (i : ℕ) : ℕ → ℕ := fun v ↦ ℛ.kernel.stage1 v i

/-- The decoded residual row `k` of the field `a` at the node `i`, on the window `601`. -/
def nodeVelRow (i a k : ℕ) : ℕ → ℝ :=
  expandRow (kParity k) (rLen k) fun t ↦ (nodeXi (stAt ℛ i) (pstAt i) i a k t : ℝ) / 2 ^ 48

/-- The decoded reduced pressure row `k` of the field `a` at the node `i`, on the window `300`. -/
def nodePressRow (i a k : ℕ) : ℕ → ℝ :=
  expandRow 1 300 fun t ↦ (nodeY (stAt ℛ i) i a k t : ℝ) / 2 ^ 48

/-- The widened reduced pressure row, on the window `601`. -/
def nodePressRowW (i a k : ℕ) : ℕ → ℝ :=
  expandRow 0 602 fun t ↦ (nodeYw (stAt ℛ i) i a k t : ℝ) / 2 ^ 48

/-- The velocity values of the node rows in the parity of their component: the cosine series of
the radial row, the sine series of the others. -/
def kernelX (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentCos 601 (nodeVelRow ℛ i a k) (thetaK n)
  else laurentSin 601 (nodeVelRow ℛ i a k) (thetaK n)

/-- The velocity values in the other parity. -/
def kernelZ (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentSin 601 (nodeVelRow ℛ i a k) (thetaK n)
  else laurentCos 601 (nodeVelRow ℛ i a k) (thetaK n)

/-- The pressure values of the node rows in the parity of their component. -/
def kernelY (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentCos 300 (nodePressRow ℛ i a 0) (thetaK n)
  else if k = 1 then laurentSin 300 (nodePressRow ℛ i a 1) (thetaK n) else 0

/-- The pressure values in the other parity. -/
def kernelZy (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentSin 300 (nodePressRow ℛ i a 0) (thetaK n)
  else if k = 1 then laurentCos 300 (nodePressRow ℛ i a 1) (thetaK n) else 0

/-- A sum against the widened pressure row is the sum against the pressure row at the even slots. -/
private theorem sum_nodeYw (i a k : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ range 602, (nodeYw (stAt ℛ i) i a k t : ℝ) / 2 ^ 48 * g (2 * t) =
      ∑ t ∈ range 300, (nodeY (stAt ℛ i) i a k t : ℝ) / 2 ^ 48 * g (2 * t + 302) := by
  have hs : range 602 = range 151 ∪ (((range 300).map (addLeftEmbedding 151)) ∪
      (range 151).map (addLeftEmbedding 451)) := by
    ext t; simp only [mem_union, mem_range, mem_map, addLeftEmbedding_apply]; constructor
    · intro h
      by_cases h1 : t < 151
      · exact Or.inl h1
      · by_cases h2 : t < 451
        · exact Or.inr (Or.inl ⟨t - 151, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨t - 451, by omega, by omega⟩)
    · rintro (h | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> omega
  rw [hs, sum_union (by
      rw [disjoint_union_right]; constructor <;>
        · rw [disjoint_left]; intro t ht ht'
          simp only [mem_range, mem_map, addLeftEmbedding_apply] at ht ht'
          omega),
    sum_union (by
      rw [disjoint_left]; intro t ht ht'
      simp only [mem_range, mem_map, addLeftEmbedding_apply] at ht ht'
      omega), sum_map, sum_map]
  have z1 : ∑ t ∈ range 151, (nodeYw (stAt ℛ i) i a k t : ℝ) / 2 ^ 48 * g (2 * t) = 0 :=
    sum_eq_zero fun t ht ↦ by
      have := mem_range.mp ht
      unfold nodeYw; rw [ite_eq_right (by omega)]; simp
  have z2 : ∑ t ∈ range 151, (nodeYw (stAt ℛ i) i a k (451 + t) : ℝ) / 2 ^ 48 * g (2 * (451 + t)) =
      0 := sum_eq_zero fun t ht ↦ by
    unfold nodeYw; rw [ite_eq_right (by omega)]; simp
  simp only [addLeftEmbedding_apply]
  rw [z1, z2, zero_add, add_zero]
  refine sum_congr rfl fun t ht ↦ ?_
  have := mem_range.mp ht
  unfold nodeYw
  rw [ite_eq_left (by omega), show 151 + t - 151 = t by omega, show 2 * (151 + t) = 2 * t + 302 by
    ring]

/-- The cosine series of the widened pressure row is that of the pressure row. -/
theorem laurentCos_nodePressRowW (i a k : ℕ) (θ : ℝ) :
    laurentCos 601 (nodePressRowW ℛ i a k) θ = laurentCos 300 (nodePressRow ℛ i a k) θ := by
  unfold laurentCos nodePressRowW nodePressRow
  rw [sum_expandRow (q := 602) (T := 601) (by norm_num) (by norm_num) (by norm_num),
    sum_expandRow (q := 300) (T := 300) (by norm_num) (by norm_num) (by norm_num)]
  simp only [Nat.add_zero]
  rw [sum_nodeYw ℛ i a k (fun x ↦ Real.cos ((((x : ℕ) : ℝ) - ((601 : ℕ) : ℝ)) * θ))]
  refine sum_congr rfl fun t _ ↦ ?_
  push_cast
  ring_nf

/-- The sine series of the widened pressure row is that of the pressure row. -/
theorem laurentSin_nodePressRowW (i a k : ℕ) (θ : ℝ) :
    laurentSin 601 (nodePressRowW ℛ i a k) θ = laurentSin 300 (nodePressRow ℛ i a k) θ := by
  unfold laurentSin nodePressRowW nodePressRow
  rw [sum_expandRow (q := 602) (T := 601) (by norm_num) (by norm_num) (by norm_num),
    sum_expandRow (q := 300) (T := 300) (by norm_num) (by norm_num) (by norm_num)]
  simp only [Nat.add_zero]
  rw [sum_nodeYw ℛ i a k (fun x ↦ Real.sin ((((x : ℕ) : ℝ) - ((601 : ℕ) : ℝ)) * θ))]
  refine sum_congr rfl fun t _ ↦ ?_
  push_cast
  ring_nf

/-! ### The stored pairings of a node over the `θ` nodes -/

/-- A velocity pairing over `2^136` as a sum over the `θ` nodes of the decoded rows. -/
theorem compactPair_vel_div (i a b k : ℕ) :
    (compactPair (rLen k) (nodeXi (stAt ℛ i) (pstAt i) i a k) (nodeXi (stAt ℛ i) (pstAt i) i b k) :
        ℝ) / 2 ^ 136 = ∑ n : Fin 613, resThetaWeight n *
      (laurentCos 601 (nodeVelRow ℛ i a k) (thetaK n) * laurentCos 601 (nodeVelRow ℛ i b k) (thetaK
          n) -
        laurentSin 601 (nodeVelRow ℛ i a k) (thetaK n) *
          laurentSin 601 (nodeVelRow ℛ i b k) (thetaK n)) := by
  have hT : 2 * 601 = 2 * (rLen k - 1) + 2 * kParity k := by
    rcases rLen_cases k with h | h <;> rw [h.2] <;> unfold kParity
    · rw [ite_eq_left h.1]
    · rw [ite_eq_right h.1]
  have hr : kParity k < 2 := by unfold kParity; split_ifs <;> norm_num
  exact compactPair_div_eq hr hT (rLen_le k).2 (by norm_num) _ _

/-- A pressure pairing over `2^136` as a sum over the `θ` nodes of the decoded rows. -/
theorem compactPair_press_div (i a b k : ℕ) :
    (compactPair 300 (nodeY (stAt ℛ i) i a k) (nodeY (stAt ℛ i) i b k) : ℝ) / 2 ^ 136 =
      ∑ n : Fin 613, resThetaWeight n *
      (laurentCos 300 (nodePressRow ℛ i a k) (thetaK n) *
        laurentCos 300 (nodePressRow ℛ i b k) (thetaK n) -
        laurentSin 300 (nodePressRow ℛ i a k) (thetaK n) *
          laurentSin 300 (nodePressRow ℛ i b k) (thetaK n)) :=
  compactPair_div_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _

/-- A mixed pairing over `2^136` as a sum over the `θ` nodes of the decoded rows. -/
theorem compactPair_mix_div (i a b k : ℕ) (hk : k < 2) :
    (compactPair 602 (nodeXi (stAt ℛ i) (pstAt i) i a k) (nodeYw (stAt ℛ i) i b k) : ℝ) / 2 ^ 136 =
      ∑ n : Fin 613, resThetaWeight n *
      (laurentCos 601 (nodeVelRow ℛ i a k) (thetaK n) *
        laurentCos 300 (nodePressRow ℛ i b k) (thetaK n) -
        laurentSin 601 (nodeVelRow ℛ i a k) (thetaK n) *
          laurentSin 300 (nodePressRow ℛ i b k) (thetaK n)) := by
  have h := compactPair_div_eq (r := 0) (q := 602) (T := 601) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (nodeXi (stAt ℛ i) (pstAt i) i a k) (nodeYw (stAt ℛ i) i b k)
  have hv : nodeVelRow ℛ i a k = expandRow 0 602 fun t ↦ (nodeXi (stAt ℛ i) (pstAt i) i a k t : ℝ) /
      2 ^ 48 := by
    unfold nodeVelRow kParity
    rw [ite_eq_right (by omega), show rLen k = 602 by interval_cases k <;> rfl]
  have hw : nodePressRowW ℛ i b k = expandRow 0 602 fun t ↦
      (nodeYw (stAt ℛ i) i b k t : ℝ) / 2 ^ 48 :=
    rfl
  rw [h, ← hv, ← hw]
  simp only [laurentCos_nodePressRowW, laurentSin_nodePressRowW]

variable {i a b : ℕ}

/-- **The velocity pairing of a node over the `θ` nodes.** -/
theorem velPair_div_eq (hga : residualRows.fieldGuards (stAt ℛ i) (pstAt i) a i = true)
    (hgb : residualRows.fieldGuards (stAt ℛ i) (pstAt i) b i = true) :
    ((residualRows.velPair (stAt ℛ i) (pstAt i) i a b : ℝ) - 2 ^ 166) / 2 ^ 136 =
      ∑ n : Fin 613, resThetaWeight n * ∑ k : Fin 3,
        (kernelX ℛ a n i k * kernelX ℛ b n i k - kernelZ ℛ a n i k * kernelZ ℛ b n i k) := by
  have e := cast_velPair (stAt ℛ i) (pstAt i) i hga hgb
  have e' : (residualRows.velPair (stAt ℛ i) (pstAt i) i a b : ℝ) - 2 ^ 166 =
      (compactPair (rLen 0) (nodeXi (stAt ℛ i) (pstAt i) i a 0) (nodeXi (stAt ℛ i) (pstAt i) i b 0)
          :
        ℝ) - compactPair (rLen 1) (nodeXi (stAt ℛ i) (pstAt i) i a 1)
          (nodeXi (stAt ℛ i) (pstAt i) i b 1) -
        compactPair (rLen 2) (nodeXi (stAt ℛ i) (pstAt i) i a 2)
          (nodeXi (stAt ℛ i) (pstAt i) i b 2) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) e
    push_cast at this
    rw [this]; ring
  rw [e', sub_div, sub_div, compactPair_vel_div ℛ i a b 0,
    compactPair_vel_div ℛ i a b 1, compactPair_vel_div ℛ i a b 2,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, kernelX, kernelZ]
  norm_num
  ring

/-- **The pressure pairing of a node over the `θ` nodes.** -/
theorem pressPair_div_eq (hga : residualRows.fieldGuards (stAt ℛ i) (pstAt i) a i = true)
    (hgb : residualRows.fieldGuards (stAt ℛ i) (pstAt i) b i = true) :
    ((residualRows.pressPair (stAt ℛ i) i a b : ℝ) - 2 ^ 166) / 2 ^ 136 =
      ∑ n : Fin 613, resThetaWeight n * ∑ k : Fin 3,
        (kernelY ℛ a n i k * kernelY ℛ b n i k - kernelZy ℛ a n i k * kernelZy ℛ b n i k) := by
  have e := cast_pressPair (stAt ℛ i) (pstAt i) i hga hgb
  have e' : (residualRows.pressPair (stAt ℛ i) i a b : ℝ) - 2 ^ 166 =
      (compactPair 300 (nodeY (stAt ℛ i) i a 0) (nodeY (stAt ℛ i) i b 0) : ℝ) -
        compactPair 300 (nodeY (stAt ℛ i) i a 1) (nodeY (stAt ℛ i) i b 1) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) e
    push_cast at this
    rw [this]; ring
  rw [e', sub_div, compactPair_press_div ℛ i a b 0, compactPair_press_div ℛ i a b 1,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, kernelY, kernelZy]
  norm_num
  ring

/-- **The mixed pairing of a node over the `θ` nodes.** -/
theorem mixPair_div_eq (hga : residualRows.fieldGuards (stAt ℛ i) (pstAt i) a i = true)
    (hgb : residualRows.fieldGuards (stAt ℛ i) (pstAt i) b i = true) :
    ((residualRows.mixPair (stAt ℛ i) (pstAt i) i a b : ℝ) - 2 ^ 166) / 2 ^ 136 =
      ∑ n : Fin 613, resThetaWeight n * ∑ k : Fin 3,
        (kernelX ℛ a n i k * kernelY ℛ b n i k - kernelZ ℛ a n i k * kernelZy ℛ b n i k) := by
  have e := cast_mixPair (stAt ℛ i) (pstAt i) i hga hgb
  have e' : (residualRows.mixPair (stAt ℛ i) (pstAt i) i a b : ℝ) - 2 ^ 166 =
      (compactPair 602 (nodeXi (stAt ℛ i) (pstAt i) i a 0) (nodeYw (stAt ℛ i) i b 0) : ℝ) -
        compactPair 602 (nodeXi (stAt ℛ i) (pstAt i) i a 1) (nodeYw (stAt ℛ i) i b 1) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) e
    push_cast at this
    rw [this]; ring
  rw [e', sub_div, compactPair_mix_div ℛ i a b 0 (by norm_num),
    compactPair_mix_div ℛ i a b 1 (by norm_num), ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, kernelX, kernelZ,
    kernelY, kernelZy]
  norm_num
  ring

/-! ### The kernel Gram sum as a split form -/

/-- The node values of the field `a` as arrays over the `θ` nodes, the `β` nodes and the
components. -/
def kernelXA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ kernelX ℛ a n i k

/-- See `kernelXA`. -/
def kernelZA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ kernelZ ℛ a n i k

/-- See `kernelXA`. -/
def kernelYA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ kernelY ℛ a n i k

/-- See `kernelXA`. -/
def kernelZyA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ kernelZy ℛ a n i k

end NavierStokes.Nonuniqueness.Shifted
