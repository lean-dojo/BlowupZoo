/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodes
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualNodeTheta
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudgetNumbers

/-!
# The residual kernel sums of a family and their node terms

`ResidualNodes 𝒟` adds to the row budgets of a family the packed pairings of every node with
their kernel checks. As in `NavierStokes.Nonuniqueness.Determinant.ResidualGramNodes`: the stored
pairings of the node `i ≤ 1806` read as signed integers at the scale `2^136` are the velocity,
pressure and mixed pairings `litVel ℛ i a b`, `litPress ℛ i a b` and `litMix ℛ i a b`; with the
split weights of the route they give the kernel Gram sums `kernelGram ℛ a b` and the defect sums
`kernelDefectSum ℛ a` and `kernelDefectAbs ℛ a`. Every node term of a kernel sum is `π` or `1 / π`
times integers (`nodeV ℛ`, `nodeP ℛ`, …), up to an error that is again `π` or `1 / π` times integers
(`abs_gramTerm_sub_le`, `abs_defectTerm_sub_le`), and the Gram entries of the stored pairings are
the split forms of the decoded rows (`storedGram_eq_splitForm`). The weights, their exact integers
and the defect ratios are those of the route.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics PDE.Analysis NavierStokes.SpectralProfile
open CAS.Analysis

/-- The row budgets of a family with the packed pairings of every node `j < 1807`, checked by
`Determinant.ResidualRows.nodeCheck`: the bounds of the node constants, the guards of the series
and of the rounded residual rows, and the pairings. -/
structure ResidualNodes (𝒟 : TableFamily) extends ResidualRowBudgets 𝒟 where
  /-- The packed pairings of the node `j`. -/
  nodeLit : ℕ → ℕ
  /-- The check of every node. -/
  nodeLit_check : ∀ {j}, j < 1807 →
    residualRows.nodeCheck (fun v ↦ (residualKernelOf data dataSum).stage1 v j)
      (fun v ↦ residualKernel.profStage1 v j) j (nodeLit j) = true

variable {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟)

/-! ### The stored pairings and the kernel sums -/

/-- The velocity pairing of the fields `a ≤ b` at the node `i`, at the scale `2^136`. -/
def litVel (i a b : ℕ) : ℤ := (slot 168 (b * (b + 1) / 2 + a) (ℛ.nodeLit i) : ℤ) - 2 ^ 166

/-- The pressure pairing of the fields `a ≤ b` at the node `i`, at the scale `2^136`. -/
def litPress (i a b : ℕ) : ℤ :=
  (slot 168 (325 + b * (b + 1) / 2 + a) (ℛ.nodeLit i) : ℤ) - 2 ^ 166

/-- The mixed pairing of the fields `a`, `b` at the node `i`, at the scale `2^136`. -/
def litMix (i a b : ℕ) : ℤ := (slot 168 (650 + (b * 25 + a)) (ℛ.nodeLit i) : ℤ) - 2 ^ 166

/-- The kernel Gram sum of the fields `a ≤ b`. -/
noncomputable def kernelGram (a b : ℕ) : ℝ := ∑ i : Fin 1807,
  (splitTau 1806 i * litVel ℛ i a b + splitPress (-1) 1806 i * litPress ℛ i a b +
    splitMix (-1) 1806 i * (litMix ℛ i a b + litMix ℛ i b a)) / 2 ^ 136

/-- The signed defect sum of the field `a`. -/
noncomputable def kernelDefectSum (a : ℕ) : ℝ := ∑ i : Fin 1807,
  splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i * litPress ℛ i a a /
    2 ^ 136

/-- The absolute defect sum of the field `a`. -/
noncomputable def kernelDefectAbs (a : ℕ) : ℝ := ∑ i : Fin 1807,
  |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
    |(litPress ℛ i a a : ℝ)| / 2 ^ 136

/-- The velocity pairing of the node `i` is a signed slot of the stored pairings. -/
theorem litVel_eq (i a b : ℕ) :
    litVel ℛ i a b = pairWord (b * (b + 1) / 2 + a) (ℛ.nodeLit i) := by
  rw [litVel, pairWord]
  push_cast
  rfl

/-- The pressure pairing of the node `i` is a signed slot of the stored pairings. -/
theorem litPress_eq (i a b : ℕ) :
    litPress ℛ i a b = pairWord (325 + b * (b + 1) / 2 + a) (ℛ.nodeLit i) := by
  rw [litPress, pairWord]
  push_cast
  rfl

/-- The mixed pairing of the node `i` is a signed slot of the stored pairings. -/
theorem litMix_eq (i a b : ℕ) : litMix ℛ i a b = pairWord (650 + (b * 25 + a)) (ℛ.nodeLit i) := by
  rw [litMix, pairWord]
  push_cast
  rfl

/-! ### Integer node terms -/

/-- The symmetrized mixed pairing `m_i(a, b) + m_i(b, a)`. -/
def nodeM (i a b : ℕ) : ℤ :=
  pairWord (650 + (b * 25 + a)) (ℛ.nodeLit i) + pairWord (650 + (a * 25 + b)) (ℛ.nodeLit i)

/-- The velocity term `h_i v_i`. -/
def nodeV (i a b : ℕ) : ℤ := nodeH i * pairWord (b * (b + 1) / 2 + a) (ℛ.nodeLit i)

/-- The pressure term `h_i ĉ_i² p_i`. -/
def nodeP (i a b : ℕ) : ℤ :=
  nodeH i * nodeCosWord i ^ 2 * pairWord (325 + b * (b + 1) / 2 + a) (ℛ.nodeLit i)

/-- The mixed term `Ŝ_{1806-i} m_i`. -/
def nodeX (i a b : ℕ) : ℤ := sinMid (1806 - i) * nodeM ℛ i a b

/-- The cosine error term `h_i |p_i|`. -/
def nodeEP (i a b : ℕ) : ℤ := nodeH i * |pairWord (325 + b * (b + 1) / 2 + a) (ℛ.nodeLit i)|

/-- The sine-weight error term `g_{1806-i} |m_i|`. -/
def nodeEX (i a b : ℕ) : ℤ := sinGap (1806 - i) * |nodeM ℛ i a b|

/-- The squared sine-weight term `(2 / h_i) Ŝ_{1806-i}² p_i(a, a)`. -/
def nodeQ (i a : ℕ) : ℤ :=
  nodeHInv i * sinMid (1806 - i) ^ 2 *
    pairWord (325 + a * (a + 1) / 2 + a) (ℛ.nodeLit i)

/-- The error term `(2 / h_i) g (2 Ŝ + g) |p_i(a, a)|` of the squared sine weight. -/
def nodeEQ (i a : ℕ) : ℤ :=
  nodeHInv i * sinGap (1806 - i) *
    (2 * sinMid (1806 - i) + sinGap (1806 - i)) *
      |pairWord (325 + a * (a + 1) / 2 + a) (ℛ.nodeLit i)|

/-! ### The node terms -/

/-- **The Gram term of a node** is an affine function of `π` with integer coefficients, up to the
cosine and sine-weight errors. -/
theorem abs_gramTerm_sub_le (i : Fin 1807) (a b : ℕ) :
    |(splitTau 1806 i * litVel ℛ i a b + splitPress (-1) 1806 i * litPress ℛ i a b +
        splitMix (-1) 1806 i * (litMix ℛ i a b + litMix ℛ i b a)) -
      (Real.pi / (4 * 1806) * (nodeV ℛ i a b + nodeP ℛ i a b / 2 ^ 124) -
        nodeX ℛ i a b / (2 * 1806 * 2 ^ 100))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * nodeEP ℛ i a b) +
        nodeEX ℛ i a b / (2 * 1806 * 2 ^ 100) := by
  have hS := abs_quarterSinWeight_sub_sinMid_le (n := 1806 - i) (by omega)
  have hc := abs_nodeCosWord_sub_le i
  have hc1 := Real.abs_cos_le_one (betaNode 1806 i)
  have hsq := abs_cos_sq_sub_le hc1 hc
  rw [splitTau_eq, splitPress_eq, splitMix_eq]
  simp only [nodeV, nodeP, nodeX, nodeEP, nodeEX, nodeM, ← litVel_eq ℛ, ← litPress_eq ℛ,
    ← litMix_eq ℛ]
  push_cast
  set c := Real.cos (betaNode 1806 i)
  set S := quarterSinWeight 1806 (1806 - i)
  set ĉ := (nodeCosWord i : ℝ)
  set h := (nodeH i : ℝ)
  set p := (litPress ℛ i a b : ℝ)
  set m := (litMix ℛ i a b : ℝ) + litMix ℛ i b a
  set D : ℝ := 2 * 1806 * 2 ^ 100
  have hh : 0 ≤ h := by simp only [h]; exact_mod_cast (nodeH_pos i).le
  have hD : 0 < D := by positivity
  have hπ : 0 ≤ Real.pi / (4 * 1806) := by positivity
  have e : Real.pi / (4 * 1806) * h * (litVel ℛ i a b : ℝ) + Real.pi / (4 * 1806) * h * c ^ 2 * p +
      -S * ((litMix ℛ i a b : ℝ) + litMix ℛ i b a) -
      (Real.pi / (4 * 1806) * (h * (litVel ℛ i a b : ℝ) + h * ĉ ^ 2 * p / 2 ^ 124) -
        (sinMid (1806 - i) : ℝ) * ((litMix ℛ i a b : ℝ) + litMix ℛ i b a) / D) =
      Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p) -
        (S - (sinMid (1806 - i) : ℝ) / D) * m := by
    simp only [m]
    ring
  rw [e]
  calc |Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p) -
        (S - (sinMid (1806 - i) : ℝ) / D) * m|
      ≤ |Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p)| +
          |(S - (sinMid (1806 - i) : ℝ) / D) * m| := abs_sub _ _
    _ ≤ Real.pi / (4 * 1806) * h * ((2 ^ 63 + 1) / 2 ^ 124 * |p|) +
          (sinGap (1806 - i) : ℝ) / D * |m| := by
        simp only [abs_mul]
        rw [abs_of_nonneg hπ, abs_of_nonneg hh]
        gcongr
    _ = Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (h * |p|)) +
          (sinGap (1806 - i) : ℝ) * |m| / D := by ring

/-- **The defect term of a node** is an affine function of `π` and `1 / π` with integer
coefficients, up to the cosine and sine-weight errors. -/
theorem abs_defectTerm_sub_le (i : Fin 1807) (a : ℕ) :
    |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i * litPress ℛ i a a -
      (Real.pi / (4 * 1806) * (nodeP ℛ i a a / 2 ^ 124) -
        4 * 1806 / Real.pi * (nodeQ ℛ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * nodeEP ℛ i a a) +
        4 * 1806 / Real.pi * (nodeEQ ℛ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
  have hS := abs_quarterSinWeight_sub_sinMid_le (n := 1806 - i) (by omega)
  have hc := abs_nodeCosWord_sub_le i
  have hc1 := Real.abs_cos_le_one (betaNode 1806 i)
  have hsq := abs_cos_sq_sub_le hc1 hc
  have hq := nodeH_mul_nodeHInv i
  have hSm : (0 : ℝ) ≤ sinMid (1806 - i) := by exact_mod_cast sinMid_nonneg _
  rw [splitDefect, splitTau_eq, splitPress_eq, splitMix_eq]
  simp only [nodeP, nodeEP, nodeQ, nodeEQ, ← litPress_eq ℛ]
  push_cast
  set c := Real.cos (betaNode 1806 i)
  set S := quarterSinWeight 1806 (1806 - i)
  set ĉ := (nodeCosWord i : ℝ)
  set h := (nodeH i : ℝ)
  set q := (nodeHInv i : ℝ)
  set p := (litPress ℛ i a a : ℝ)
  set Sm := (sinMid (1806 - i) : ℝ)
  set Sg := (sinGap (1806 - i) : ℝ)
  set D : ℝ := 2 * 1806 * 2 ^ 100
  have hh : 0 < h := by simp only [h]; exact_mod_cast nodeH_pos i
  have hq0 : 0 ≤ q := by simp only [q]; exact_mod_cast nodeHInv_nonneg i
  have hD : 0 < D := by positivity
  have hπ := Real.pi_pos
  have hπ4 : 0 ≤ Real.pi / (4 * 1806) := by positivity
  have hS2 : |S ^ 2 - Sm ^ 2 / D ^ 2| ≤ Sg * (2 * Sm + Sg) / D ^ 2 := by
    have e : S ^ 2 - Sm ^ 2 / D ^ 2 = (S - Sm / D) * (S - Sm / D + 2 * (Sm / D)) := by
      field_simp
      ring
    have h1 : |S - Sm / D + 2 * (Sm / D)| ≤ Sg / D + 2 * (Sm / D) := by
      calc |S - Sm / D + 2 * (Sm / D)| ≤ |S - Sm / D| + |2 * (Sm / D)| := abs_add_le _ _
        _ ≤ Sg / D + 2 * (Sm / D) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (Sm / D))]
          gcongr
    rw [e, abs_mul]
    calc |S - Sm / D| * |S - Sm / D + 2 * (Sm / D)| ≤ Sg / D * (Sg / D + 2 * (Sm / D)) :=
          mul_le_mul hS h1 (abs_nonneg _) ((abs_nonneg _).trans hS)
      _ = Sg * (2 * Sm + Sg) / D ^ 2 := by field_simp; ring
  have e : (Real.pi / (4 * 1806) * h * c ^ 2 - (-S) ^ 2 / (Real.pi / (4 * 1806) * h)) * p -
      (Real.pi / (4 * 1806) * (h * ĉ ^ 2 * p / 2 ^ 124) -
        4 * 1806 / Real.pi * (q * Sm ^ 2 * p / (2 * D ^ 2))) =
      Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p) -
        4 * 1806 / Real.pi * (q / 2) * ((S ^ 2 - Sm ^ 2 / D ^ 2) * p) := by
    have hq' : q = 2 / h := by field_simp; linarith
    rw [hq']
    field_simp
    ring
  rw [e]
  calc |Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p) -
        4 * 1806 / Real.pi * (q / 2) * ((S ^ 2 - Sm ^ 2 / D ^ 2) * p)|
      ≤ |Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p)| +
          |4 * 1806 / Real.pi * (q / 2) * ((S ^ 2 - Sm ^ 2 / D ^ 2) * p)| := abs_sub _ _
    _ ≤ Real.pi / (4 * 1806) * h * ((2 ^ 63 + 1) / 2 ^ 124 * |p|) +
          4 * 1806 / Real.pi * (q / 2) * (Sg * (2 * Sm + Sg) / D ^ 2 * |p|) := by
        simp only [abs_mul]
        rw [abs_of_nonneg hπ4, abs_of_nonneg hh.le,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * 1806 / Real.pi),
          abs_of_nonneg (by positivity : 0 ≤ q / 2)]
        gcongr
    _ = Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (h * |p|)) +
          4 * 1806 / Real.pi * (q * Sg * (2 * Sm + Sg) * |p| / (2 * D ^ 2)) := by ring

open Finset in
/-- **The weighted sum of the stored pairings is a difference of two split forms**: the node
values in the parity of their components and those in the other parity, with the `θ` weights of
the rounded moments. -/
theorem storedGram_eq_splitForm (τ C M : Fin 1807 → ℝ)
    {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    ∑ i : Fin 1807, (τ i * ((((slot 168 (b * (b + 1) / 2 + a) (ℛ.nodeLit i) : ℤ) - 2 ^ 166 :
        ℤ) : ℝ)) + C i * ((((slot 168 (325 + b * (b + 1) / 2 + a) (ℛ.nodeLit i) : ℤ) -
          2 ^ 166 : ℤ) : ℝ)) + M i * ((((slot 168 (650 + (b * 25 + a)) (ℛ.nodeLit i) : ℤ) -
          2 ^ 166 : ℤ) : ℝ) + (((slot 168 (650 + (a * 25 + b)) (ℛ.nodeLit i) : ℤ) - 2 ^ 166 :
          ℤ) : ℝ))) / 2 ^ 136 =
      splitForm (fun n : Fin 613 ↦ resThetaWeight n) τ C M (kernelXA ℛ.toResidualData a)
          (kernelYA ℛ.toResidualData a) (kernelXA ℛ.toResidualData b)
          (kernelYA ℛ.toResidualData b) -
        splitForm (fun n : Fin 613 ↦ resThetaWeight n) τ C M (kernelZA ℛ.toResidualData a)
            (kernelZyA ℛ.toResidualData a)
          (kernelZA ℛ.toResidualData b) (kernelZyA ℛ.toResidualData b) := by
  have ha : a < 25 := by omega
  have hnode : ∀ i : Fin 1807, (τ i * ((((slot 168 (b * (b + 1) / 2 + a) (ℛ.nodeLit i) : ℤ) -
        2 ^ 166 : ℤ) : ℝ)) + C i * ((((slot 168 (325 + b * (b + 1) / 2 + a) (ℛ.nodeLit i) :
          ℤ) - 2 ^ 166 : ℤ) : ℝ)) + M i * ((((slot 168 (650 + (b * 25 + a)) (ℛ.nodeLit i) :
          ℤ) - 2 ^ 166 : ℤ) : ℝ) + (((slot 168 (650 + (a * 25 + b)) (ℛ.nodeLit i) : ℤ) -
          2 ^ 166 : ℤ) : ℝ))) / 2 ^ 136 =
      ∑ n : Fin 613, resThetaWeight n * ∑ k : Fin 3,
        (τ i * (kernelX ℛ.toResidualData a n i k * kernelX ℛ.toResidualData b n i k - kernelZ
            ℛ.toResidualData a n i k * kernelZ ℛ.toResidualData b n i k) +
          C i *
              (kernelY ℛ.toResidualData a n i k * kernelY ℛ.toResidualData b n i k - kernelZy
                  ℛ.toResidualData a n i k * kernelZy ℛ.toResidualData b n i k) +
          M i *
              ((kernelX ℛ.toResidualData a n i k * kernelY ℛ.toResidualData b n i k - kernelZ
                  ℛ.toResidualData a n i k * kernelZy ℛ.toResidualData b n i k) +
            (kernelX ℛ.toResidualData b n i k * kernelY ℛ.toResidualData a n i k - kernelZ
                ℛ.toResidualData b n i k * kernelZy ℛ.toResidualData a n i k))) := by
    intro i
    have hc : residualRows.nodeCheck (stAt ℛ.toResidualData i) (pstAt i) i (ℛ.nodeLit i) = true :=
      ℛ.nodeLit_check i.isLt
    obtain ⟨hg, hs⟩ := nodeCheck_decode hc
    obtain ⟨hv, hp, hm⟩ := hs a b ha hb
    obtain ⟨-, -, hm'⟩ := hs b a hb ha
    have hga := hg a ha
    have hgb := hg b hb
    have ev := velPair_div_eq ℛ.toResidualData (i := i) hga hgb
    have ep := pressPair_div_eq ℛ.toResidualData (i := i) hga hgb
    have em := mixPair_div_eq ℛ.toResidualData (i := i) hga hgb
    have em' := mixPair_div_eq ℛ.toResidualData (i := i) hgb hga
    rw [hv hab, hp hab, hm, hm']
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    rw [show ∀ x y z w : ℝ, (τ i * (x - 2 ^ 166) + C i * (y - 2 ^ 166) +
        M i * ((z - 2 ^ 166) + (w - 2 ^ 166))) / 2 ^ 136 =
        τ i * ((x - 2 ^ 166) / 2 ^ 136) + C i * ((y - 2 ^ 166) / 2 ^ 136) +
          M i * ((z - 2 ^ 166) / 2 ^ 136 + (w - 2 ^ 166) / 2 ^ 136) from fun x y z w ↦ by ring]
    rw [ev, ep, em, em']
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  refine (sum_congr rfl fun i _ ↦ hnode i).trans (sum_comm.trans ?_)
  unfold splitForm
  refine Eq.trans ?_ (sum_sub_distrib _ _)
  refine sum_congr rfl fun n _ ↦ ?_
  refine (mul_sum _ _ _).symm.trans ?_
  refine Eq.trans ?_ (mul_sub _ _ _)
  refine congrArg (fun x ↦ resThetaWeight n * x) ?_
  refine Eq.trans ?_ (sum_sub_distrib _ _)
  refine sum_congr rfl fun i _ ↦ ?_
  refine Eq.trans ?_ (sum_sub_distrib _ _)
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [kernelXA, kernelYA, kernelZA, kernelZyA]
  ring

end NavierStokes.Nonuniqueness.Shifted
