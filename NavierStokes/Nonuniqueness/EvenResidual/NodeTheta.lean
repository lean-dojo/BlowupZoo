/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.NodeDecode
public import NavierStokes.Nonuniqueness.EvenResidual.NodesStored
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta

/-!
# The stored pairings of the even kernel as sums over the `θ` nodes

The even kernel pairs rows of one frequency parity with the rounded moments
`m̃_s = -evMomentNat s / 2^56` (`1` at `s = 0`, `evResidualMoment`): a compact pairing is `2^56`
times the pairing against `m̃` at the compact distances (`evCompactPair_eq`), hence, with the
coefficients at their Laurent slots, the sum over the `613` nodes `θ_n = nπ/1224` of the weights
`w̃_n = cosineRuleWeight 612 m̃ n` times `C_x C_y - S_x S_y` (`evCompactPair_div_eq`). Every stored
velocity, pressure and mixed value of a node is such a sum of the decoded rows in the parity of
their components less the same sum in the other parity (`evVelPair_div_eq`, `evPressPair_div_eq`,
`evMixPair_div_eq`), and the weighted sum of the stored values of a field over the `β` nodes is a
difference of two split forms (`evStoredGram_eq_splitForm`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics PDE.Analysis Finset NavierStokes.Nonuniqueness.Determinant
open CAS.Analysis

/-- The rounded moments of the even kernel: `1` at `0`, `-evMomentNat s / 2^56` otherwise. -/
def evResidualMoment (s : ℕ) : ℝ := if s = 0 then 1 else -((evMomentNat s : ℝ) / 2 ^ 56)

private theorem evMomentEntry_eq (q t u : ℕ) (ht : t < q) (hu : u < q) :
    (evMomentEntry q ((q - 1 - t) + (q - 1) - u) : ℝ) =
      if compactDist q t u = 0 then 0 else (evMomentNat (compactDist q t u) : ℝ) := by
  unfold evMomentEntry compactDist
  have hd : Nat.add (Nat.sub ((q - 1 - t) + (q - 1) - u) (q - 1))
      (Nat.sub (q - 1) ((q - 1 - t) + (q - 1) - u)) =
      (t + u - (q - 1)) + ((q - 1) - (t + u)) := by
    change ((q - 1 - t) + (q - 1) - u - (q - 1)) + ((q - 1) - ((q - 1 - t) + (q - 1) - u)) = _
    omega
  simp only [hd]
  by_cases h0 : (t + u - (q - 1)) + ((q - 1) - (t + u)) = 0
  · rw [h0]
    simp
  · have : Nat.blt 0 ((t + u - (q - 1)) + ((q - 1) - (t + u))) = true := by
      simpa using Nat.pos_of_ne_zero h0
    rw [this, ite_eq_right h0]
    rfl

/-- **The compact pairing** is `2^56` times the pairing against the rounded moments. -/
theorem evCompactPair_eq (q : ℕ) (ξ η : ℕ → ℤ) :
    (evCompactPair q ξ η : ℝ) = 2 ^ 56 * ∑ t ∈ range q, ∑ u ∈ range q,
      (ξ t : ℝ) * η u * evResidualMoment (compactDist q t u) := by
  unfold evCompactPair
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  have hη : (η (q - 1 - t) : ℝ) = ∑ u ∈ range q, (if u = q - 1 - t then (η u : ℝ) else 0) := by
    rw [sum_ite_eq' (range q) (q - 1 - t) (fun u ↦ (η u : ℝ))]
    rw [ite_eq_left (mem_range.mpr (by omega))]
  rw [hη, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  rw [evMomentEntry_eq q t u ht' hu', evResidualMoment]
  by_cases h : u = q - 1 - t
  · have h0 : compactDist q t u = 0 := by unfold compactDist; omega
    rw [ite_eq_left h, ite_eq_left h0, ite_eq_left h0]
    ring
  · have h0 : compactDist q t u ≠ 0 := by unfold compactDist; omega
    rw [ite_eq_right h, ite_eq_right h0, ite_eq_right h0]
    ring

/-- **The compact pairing as a Laurent pairing** against any moments. -/
theorem compactMoment_sum_eq_laurent_of (μ : ℕ → ℝ) {r q T : ℕ} (hr : r < 2)
    (hT : 2 * T = 2 * (q - 1) + 2 * r) (hq : 0 < q) (x y : ℕ → ℝ) :
    ∑ t ∈ range q, ∑ u ∈ range q, x t * y u * μ (compactDist q t u) =
      ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * T + 1), expandRow r q x i * expandRow r q y j *
        cosineRuleLaurentMoment μ (((i + j : ℕ) : ℤ) - 2 * T) := by
  have inner : ∀ i, ∑ j ∈ range (2 * T + 1), expandRow r q x i * expandRow r q y j *
      cosineRuleLaurentMoment μ (((i + j : ℕ) : ℤ) - 2 * T) =
      expandRow r q x i * ∑ u ∈ range q, y u *
        cosineRuleLaurentMoment μ (((i + (2 * u + r) : ℕ) : ℤ) - 2 * T) := by
    intro i
    have h := sum_expandRow hr hT hq y
      (fun j ↦ cosineRuleLaurentMoment μ (((i + j : ℕ) : ℤ) - 2 * T))
    rw [← h, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [inner]
  rw [sum_expandRow hr hT hq x]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have ht' := mem_range.mp ht
  have hu' := mem_range.mp hu
  have hd : ((((2 * t + r) + (2 * u + r) : ℕ) : ℤ) - 2 * T).natAbs / 2 = compactDist q t u := by
    unfold compactDist
    omega
  rw [cosineRuleLaurentMoment, hd]
  ring

/-- The `θ` weights of the even kernel pairings: the cosine rule of the rounded moments. -/
def evThetaWeight (n : ℕ) : ℝ := cosineRuleWeight 612 evResidualMoment n

/-- **A compact pairing as a sum over the `θ` nodes.** -/
theorem evCompactPair_div_eq {r q T : ℕ} (hr : r < 2) (hT : 2 * T = 2 * (q - 1) + 2 * r)
    (hTP : T ≤ 612) (ξ η : ℕ → ℤ) :
    (evCompactPair q ξ η : ℝ) / 2 ^ 152 = ∑ n : Fin 613, evThetaWeight n *
      (laurentCos T (expandRow r q fun t ↦ (ξ t : ℝ) / 2 ^ 48) (thetaNode 612 n) *
          laurentCos T (expandRow r q fun t ↦ (η t : ℝ) / 2 ^ 48) (thetaNode 612 n) -
        laurentSin T (expandRow r q fun t ↦ (ξ t : ℝ) / 2 ^ 48) (thetaNode 612 n) *
          laurentSin T (expandRow r q fun t ↦ (η t : ℝ) / 2 ^ 48) (thetaNode 612 n)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hz : ∀ φ : ℕ → ℝ, expandRow r 0 φ = fun _ ↦ 0 := fun φ ↦ funext fun i ↦ by
      simp [expandRow]
    simp [evCompactPair, hz, laurentCos, laurentSin]
  have h1 := compactMoment_sum_eq_laurent_of evResidualMoment hr hT hq
    (fun t ↦ (ξ t : ℝ) / 2 ^ 48) (fun t ↦ (η t : ℝ) / 2 ^ 48)
  have h2 := sum_cosineRuleWeight_mul_laurent_sub (P := 612) (T := T) (r := r) (by norm_num) hTP
    evResidualMoment (hasLaurentParity_expandRow q fun t ↦ (ξ t : ℝ) / 2 ^ 48)
    (hasLaurentParity_expandRow q fun t ↦ (η t : ℝ) / 2 ^ 48)
  have e : ∀ n : Fin 613, thetaNode 612 n = (n : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ)) := by
    intro n; unfold thetaNode; norm_num
  simp only [evThetaWeight, e]
  rw [h2, ← h1, evCompactPair_eq, mul_sum, sum_div]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  ring

/-! ### The decoded rows of a node as `θ` series -/

/-- The first-stage vectors of the fields at the node `i`. -/
def evStAt (i : ℕ) : ℕ → ℕ := fun v ↦ evStage1 evenKernel v i

/-- The first-stage vectors of the profile at the node `i`. -/
def evPstAt (i : ℕ) : ℕ → ℕ := fun v ↦ evenKernel.profStage1 v i

/-- The parity of the Laurent slots of the residual row `k` on the window `601`: odd for the
even components (even frequencies), even for the azimuthal one. -/
def evKParity (k : ℕ) : ℕ := if k = 2 then 0 else 1

/-- The decoded residual row `k` of the field `a` at the node `i`, on the window `601`. -/
def evNodeVelRow (i a k : ℕ) : ℕ → ℝ :=
  expandRow (evKParity k) (evRLen k) fun t ↦ (evNodeXi (evStAt i) (evPstAt i) i a k t : ℝ) / 2 ^ 48

/-- The decoded reduced pressure row `k` of the field `a` at the node `i`, on the window `300`. -/
def evNodePressRow (i a k : ℕ) : ℕ → ℝ :=
  expandRow 0 301 fun t ↦ (evNodeY (evStAt i) i a k t : ℝ) / 2 ^ 48

/-- The widened reduced pressure row, on the window `601`. -/
def evNodePressRowW (i a k : ℕ) : ℕ → ℝ :=
  expandRow 1 601 fun t ↦ (evNodeYw (evStAt i) i a k t : ℝ) / 2 ^ 48

/-- The velocity values of the node rows in the parity of their component: the cosine series of
the radial row, the sine series of the others. -/
def evKernelX (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentCos 601 (evNodeVelRow i a k) (thetaK n)
  else laurentSin 601 (evNodeVelRow i a k) (thetaK n)

/-- The velocity values in the other parity. -/
def evKernelZ (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentSin 601 (evNodeVelRow i a k) (thetaK n)
  else laurentCos 601 (evNodeVelRow i a k) (thetaK n)

/-- The pressure values of the node rows in the parity of their component. -/
def evKernelY (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentCos 300 (evNodePressRow i a 0) (thetaK n)
  else if k = 1 then laurentSin 300 (evNodePressRow i a 1) (thetaK n) else 0

/-- The pressure values in the other parity. -/
def evKernelZy (a n i k : ℕ) : ℝ :=
  if k = 0 then laurentSin 300 (evNodePressRow i a 0) (thetaK n)
  else if k = 1 then laurentCos 300 (evNodePressRow i a 1) (thetaK n) else 0

private theorem sum_evNodeYw (i a k : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ range 601, (evNodeYw (evStAt i) i a k t : ℝ) / 2 ^ 48 * g (2 * t + 1) =
      ∑ t ∈ range 301, (evNodeY (evStAt i) i a k t : ℝ) / 2 ^ 48 * g (2 * t + 301) := by
  have hs : range 601 = range 150 ∪ (((range 301).map (addLeftEmbedding 150)) ∪
      (range 150).map (addLeftEmbedding 451)) := by
    ext t; simp only [mem_union, mem_range, mem_map, addLeftEmbedding_apply]; constructor
    · intro h
      by_cases h1 : t < 150
      · exact Or.inl h1
      · by_cases h2 : t < 451
        · exact Or.inr (Or.inl ⟨t - 150, by omega, by omega⟩)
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
  have z1 : ∑ t ∈ range 150, (evNodeYw (evStAt i) i a k t : ℝ) / 2 ^ 48 * g (2 * t + 1) = 0 :=
    sum_eq_zero fun t ht ↦ by
      have := mem_range.mp ht
      unfold evNodeYw; rw [ite_eq_right (by omega)]; simp
  have z2 : ∑ t ∈ range 150, (evNodeYw (evStAt i) i a k (451 + t) : ℝ) / 2 ^ 48 *
      g (2 * (451 + t) + 1) = 0 := sum_eq_zero fun t ht ↦ by
    unfold evNodeYw; rw [ite_eq_right (by omega)]; simp
  simp only [addLeftEmbedding_apply]
  rw [z1, z2, zero_add, add_zero]
  refine sum_congr rfl fun t ht ↦ ?_
  have := mem_range.mp ht
  unfold evNodeYw
  rw [ite_eq_left (by omega), show 150 + t - 150 = t by omega,
    show 2 * (150 + t) + 1 = 2 * t + 301 by ring]

/-- Widening the 301 decoded pressure coefficients into the 601-slot residual layout preserves their
cosine synthesis, since the coefficient shift matches the change of center. -/
theorem laurentCos_evNodePressRowW (i a k : ℕ) (θ : ℝ) :
    laurentCos 601 (evNodePressRowW i a k) θ = laurentCos 300 (evNodePressRow i a k) θ := by
  unfold laurentCos evNodePressRowW evNodePressRow
  rw [sum_expandRow (q := 601) (T := 601) (by norm_num) (by norm_num) (by norm_num),
    sum_expandRow (q := 301) (T := 300) (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_evNodeYw i a k (fun x ↦ Real.cos ((((x : ℕ) : ℝ) - ((601 : ℕ) : ℝ)) * θ))]
  refine sum_congr rfl fun t _ ↦ ?_
  push_cast
  ring_nf

/-- The same pressure-row widening preserves sine synthesis, including the zero coefficients outside
the central pressure block. -/
theorem laurentSin_evNodePressRowW (i a k : ℕ) (θ : ℝ) :
    laurentSin 601 (evNodePressRowW i a k) θ = laurentSin 300 (evNodePressRow i a k) θ := by
  unfold laurentSin evNodePressRowW evNodePressRow
  rw [sum_expandRow (q := 601) (T := 601) (by norm_num) (by norm_num) (by norm_num),
    sum_expandRow (q := 301) (T := 300) (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_evNodeYw i a k (fun x ↦ Real.sin ((((x : ℕ) : ℝ) - ((601 : ℕ) : ℝ)) * θ))]
  refine sum_congr rfl fun t _ ↦ ?_
  push_cast
  ring_nf

/-! ### The stored pairings of a node over the `θ` nodes -/

/-- A decoded residual component paired with itself, divided by `2^152`, is the 613-node
rounded-moment quadrature of its cosine square minus its sine square, with coefficient scale
`2^-48`. -/
theorem evCompactPair_vel_div (i a k : ℕ) :
    (evCompactPair (evRLen k) (evNodeXi (evStAt i) (evPstAt i) i a k)
        (evNodeXi (evStAt i) (evPstAt i) i a k) : ℝ) / 2 ^ 152 = ∑ n : Fin 613, evThetaWeight n *
      (laurentCos 601 (evNodeVelRow i a k) (thetaK n) *
          laurentCos 601 (evNodeVelRow i a k) (thetaK n) -
        laurentSin 601 (evNodeVelRow i a k) (thetaK n) *
          laurentSin 601 (evNodeVelRow i a k) (thetaK n)) := by
  have hT : 2 * 601 = 2 * (evRLen k - 1) + 2 * evKParity k := by
    rcases evRLen_cases k with h | h <;> rw [h.2] <;> unfold evKParity
    · rw [ite_eq_left h.1]
    · rw [ite_eq_right h.1]
  have hr : evKParity k < 2 := by unfold evKParity; split_ifs <;> norm_num
  exact evCompactPair_div_eq hr hT (by norm_num) _ _

/-- A 301-slot decoded pressure self-pairing divided by `2^152` is the rounded-moment quadrature of
its cosine square minus its sine square on center 300. -/
theorem evCompactPair_press_div (i a k : ℕ) :
    (evCompactPair 301 (evNodeY (evStAt i) i a k) (evNodeY (evStAt i) i a k) : ℝ) / 2 ^ 152 =
      ∑ n : Fin 613, evThetaWeight n *
      (laurentCos 300 (evNodePressRow i a k) (thetaK n) *
        laurentCos 300 (evNodePressRow i a k) (thetaK n) -
        laurentSin 300 (evNodePressRow i a k) (thetaK n) *
          laurentSin 300 (evNodePressRow i a k) (thetaK n)) :=
  evCompactPair_div_eq (by norm_num) (by norm_num) (by norm_num) _ _

/-- For the radial and polar components, the compact residual/pressure pairing divided by `2^152` is
the rounded-moment quadrature of cosine products minus sine products; pressure widening leaves
its synthesis unchanged. -/
theorem evCompactPair_mix_div (i a k : ℕ) (hk : k < 2) :
    (evCompactPair 601 (evNodeXi (evStAt i) (evPstAt i) i a k) (evNodeYw (evStAt i) i a k) : ℝ) /
      2 ^ 152 = ∑ n : Fin 613, evThetaWeight n *
      (laurentCos 601 (evNodeVelRow i a k) (thetaK n) *
        laurentCos 300 (evNodePressRow i a k) (thetaK n) -
        laurentSin 601 (evNodeVelRow i a k) (thetaK n) *
          laurentSin 300 (evNodePressRow i a k) (thetaK n)) := by
  have h := evCompactPair_div_eq (r := 1) (q := 601) (T := 601) (by norm_num) (by norm_num)
    (by norm_num) (evNodeXi (evStAt i) (evPstAt i) i a k) (evNodeYw (evStAt i) i a k)
  have hv : evNodeVelRow i a k = expandRow 1 601 fun t ↦
      (evNodeXi (evStAt i) (evPstAt i) i a k t : ℝ) / 2 ^ 48 := by
    unfold evNodeVelRow evKParity
    rw [ite_eq_right (by omega), show evRLen k = 601 by interval_cases k <;> rfl]
  have hw : evNodePressRowW i a k = expandRow 1 601 fun t ↦
      (evNodeYw (evStAt i) i a k t : ℝ) / 2 ^ 48 := rfl
  rw [h, ← hv, ← hw]
  simp only [laurentCos_evNodePressRowW, laurentSin_evNodePressRowW]

variable {i a : ℕ}

/-- **The velocity pairing of a node over the `θ` nodes.** -/
theorem evVelPair_div_eq (hga : evFieldGuards evenRows (evStAt i) (evPstAt i) a i = true) :
    ((evVelPair evenRows (evStAt i) (evPstAt i) i a : ℝ) - 2 ^ 190) / 2 ^ 152 =
      ∑ n : Fin 613, evThetaWeight n * ∑ k : Fin 3,
        (evKernelX a n i k * evKernelX a n i k - evKernelZ a n i k * evKernelZ a n i k) := by
  have e := cast_evVelPair (evStAt i) (evPstAt i) i hga
  have e' : (evVelPair evenRows (evStAt i) (evPstAt i) i a : ℝ) - 2 ^ 190 =
      (evCompactPair (evRLen 0) (evNodeXi (evStAt i) (evPstAt i) i a 0)
        (evNodeXi (evStAt i) (evPstAt i) i a 0) : ℝ) -
        evCompactPair (evRLen 1) (evNodeXi (evStAt i) (evPstAt i) i a 1)
          (evNodeXi (evStAt i) (evPstAt i) i a 1) -
        evCompactPair (evRLen 2) (evNodeXi (evStAt i) (evPstAt i) i a 2)
          (evNodeXi (evStAt i) (evPstAt i) i a 2) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) e
    push_cast at this
    rw [this]; ring
  rw [e', sub_div, sub_div, evCompactPair_vel_div i a 0, evCompactPair_vel_div i a 1,
    evCompactPair_vel_div i a 2, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, evKernelX, evKernelZ]
  norm_num
  ring

/-- **The pressure pairing of a node over the `θ` nodes.** -/
theorem evPressPair_div_eq (hga : evFieldGuards evenRows (evStAt i) (evPstAt i) a i = true) :
    ((evPressPair evenRows (evStAt i) i a : ℝ) - 2 ^ 190) / 2 ^ 152 =
      ∑ n : Fin 613, evThetaWeight n * ∑ k : Fin 3,
        (evKernelY a n i k * evKernelY a n i k - evKernelZy a n i k * evKernelZy a n i k) := by
  have e := cast_evPressPair (evStAt i) (evPstAt i) i hga
  have e' : (evPressPair evenRows (evStAt i) i a : ℝ) - 2 ^ 190 =
      (evCompactPair 301 (evNodeY (evStAt i) i a 0) (evNodeY (evStAt i) i a 0) : ℝ) -
        evCompactPair 301 (evNodeY (evStAt i) i a 1) (evNodeY (evStAt i) i a 1) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) e
    push_cast at this
    rw [this]; ring
  rw [e', sub_div, evCompactPair_press_div i a 0, evCompactPair_press_div i a 1,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, evKernelY, evKernelZy]
  norm_num
  ring

/-- **The mixed pairing of a node over the `θ` nodes.** -/
theorem evMixPair_div_eq (hga : evFieldGuards evenRows (evStAt i) (evPstAt i) a i = true) :
    ((evMixPair evenRows (evStAt i) (evPstAt i) i a : ℝ) - 2 ^ 190) / 2 ^ 152 =
      ∑ n : Fin 613, evThetaWeight n * ∑ k : Fin 3,
        (evKernelX a n i k * evKernelY a n i k - evKernelZ a n i k * evKernelZy a n i k) := by
  have e := cast_evMixPair (evStAt i) (evPstAt i) i hga
  have e' : (evMixPair evenRows (evStAt i) (evPstAt i) i a : ℝ) - 2 ^ 190 =
      (evCompactPair 601 (evNodeXi (evStAt i) (evPstAt i) i a 0) (evNodeYw (evStAt i) i a 0) :
        ℝ) - evCompactPair 601 (evNodeXi (evStAt i) (evPstAt i) i a 1)
          (evNodeYw (evStAt i) i a 1) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) e
    push_cast at this
    rw [this]; ring
  rw [e', sub_div, evCompactPair_mix_div i a 0 (by norm_num),
    evCompactPair_mix_div i a 1 (by norm_num), ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, evKernelX, evKernelZ,
    evKernelY, evKernelZy]
  norm_num
  ring

/-! ### The kernel Gram sum as a split form -/

/-- The node values of the field `a` as arrays over the `θ` nodes, the `β` nodes and the
components. -/
def evKernelXA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ evKernelX a n i k

/-- See `evKernelXA`. -/
def evKernelZA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ evKernelZ a n i k

/-- See `evKernelXA`. -/
def evKernelYA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ evKernelY a n i k

/-- See `evKernelXA`. -/
def evKernelZyA (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ := fun n i k ↦ evKernelZy a n i k

omit i a in
/-- **The weighted sum of the stored values of a field is a difference of two split forms**: the
node values in the parity of their components and those in the other parity, with the `θ` weights
of the rounded moments. -/
theorem evStoredGram_eq_splitForm (τ C M : Fin 1807 → ℝ) {a : ℕ} (ha : a < 19) :
    ∑ i : Fin 1807, (τ i * ((((slot 192 a (evNodeLitN i) : ℤ) - 2 ^ 190 : ℤ) : ℝ)) +
        C i * ((((slot 192 (19 + a) (evNodeLitN i) : ℤ) - 2 ^ 190 : ℤ) : ℝ)) +
        M i * (2 * ((((slot 192 (38 + a) (evNodeLitN i) : ℤ) - 2 ^ 190 : ℤ) : ℝ)))) / 2 ^ 152 =
      splitForm (fun n : Fin 613 ↦ evThetaWeight n) τ C M (evKernelXA a) (evKernelYA a)
          (evKernelXA a) (evKernelYA a) -
        splitForm (fun n : Fin 613 ↦ evThetaWeight n) τ C M (evKernelZA a) (evKernelZyA a)
          (evKernelZA a) (evKernelZyA a) := by
  have hnode : ∀ i : Fin 1807, (τ i * ((((slot 192 a (evNodeLitN i) : ℤ) - 2 ^ 190 : ℤ) : ℝ)) +
      C i * ((((slot 192 (19 + a) (evNodeLitN i) : ℤ) - 2 ^ 190 : ℤ) : ℝ)) +
      M i * (2 * ((((slot 192 (38 + a) (evNodeLitN i) : ℤ) - 2 ^ 190 : ℤ) : ℝ)))) / 2 ^ 152 =
      ∑ n : Fin 613, evThetaWeight n * ∑ k : Fin 3,
        (τ i * (evKernelX a n i k * evKernelX a n i k - evKernelZ a n i k * evKernelZ a n i k) +
          C i * (evKernelY a n i k * evKernelY a n i k -
            evKernelZy a n i k * evKernelZy a n i k) +
          M i * ((evKernelX a n i k * evKernelY a n i k - evKernelZ a n i k * evKernelZy a n i k) +
            (evKernelX a n i k * evKernelY a n i k -
              evKernelZ a n i k * evKernelZy a n i k))) := by
    intro i
    have hc : evNodeCheck evenRows (evStAt i) (evPstAt i) i (evNodeLitN i) = true :=
      evNode_check i.isLt
    obtain ⟨hg, hs⟩ := evNodeCheck_decode hc
    obtain ⟨hv, hp, hm⟩ := hs a ha
    have hga := hg a ha
    have ev := evVelPair_div_eq (i := i) hga
    have ep := evPressPair_div_eq (i := i) hga
    have em := evMixPair_div_eq (i := i) hga
    rw [hv, hp, hm]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    rw [show ∀ x y z : ℝ, (τ i * (x - 2 ^ 190) + C i * (y - 2 ^ 190) +
        M i * (2 * (z - 2 ^ 190))) / 2 ^ 152 =
        τ i * ((x - 2 ^ 190) / 2 ^ 152) + C i * ((y - 2 ^ 190) / 2 ^ 152) +
          M i * ((z - 2 ^ 190) / 2 ^ 152 + (z - 2 ^ 190) / 2 ^ 152) from fun x y z ↦ by ring]
    rw [ev, ep, em]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  refine (sum_congr rfl fun i _ ↦ hnode i).trans (sum_comm.trans ?_)
  unfold splitForm
  refine Eq.trans ?_ (sum_sub_distrib _ _)
  refine sum_congr rfl fun n _ ↦ ?_
  refine (mul_sum _ _ _).symm.trans ?_
  refine Eq.trans ?_ (mul_sub _ _ _)
  refine congrArg (fun x ↦ evThetaWeight n * x) ?_
  refine Eq.trans ?_ (sum_sub_distrib _ _)
  refine sum_congr rfl fun i _ ↦ ?_
  refine Eq.trans ?_ (sum_sub_distrib _ _)
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [evKernelXA, evKernelYA, evKernelZA, evKernelZyA]
  ring

end NavierStokes.Nonuniqueness.EvenResidual
