/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.NodesStored
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramEnclosure

/-!
# The even kernel sums and their node terms

The stored pairings of the node `i ≤ 1806` (`evNodeLitN i`) read as signed integers at the scale
`2^152` are the velocity pairing `evLitVel i a`, the pressure pairing `evLitPress i a` and the
mixed pairing `evLitMix i a` of the even field `a` with itself. With the split weights `τ_i`,
`C_i = τ_i cos² β_i` and `M_i = S_{1806-i}` (`μ = 1`) they give the kernel sum `evKernelGram a`,
and with the defects `d_i = C_i - M_i² / τ_i` the defect sums `evKernelDefectSum a` and
`evKernelDefectAbs a`. As for the odd kernel every node term is `π` or `1 / π` times integers of
the stored words, up to an error of the same form (`abs_evGramTerm_sub_le`,
`abs_evDefectTerm_sub_le`). The weights of `μ = 1` are those of `μ = -1` up to the sign of `M_i`
(`abs_splitMix_one_le`, `splitDefect_one_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics PDE.Analysis NavierStokes.SpectralProfile
open CAS.Analysis
open NavierStokes.Nonuniqueness.Determinant

/-- The pairing stored in slot `s` of the even node literal `x`, less the offset `2^190`. -/
def evPairWord (s x : ℕ) : ℤ := (slot 192 s x : ℤ) - ((2 ^ 190 : ℕ) : ℤ)

/-- The velocity pairing of the field `a` at the node `i`, at the scale `2^152`. -/
def evLitVel (i a : ℕ) : ℤ := evPairWord a (evNodeLitN i)

/-- The pressure pairing of the field `a` at the node `i`, at the scale `2^152`. -/
def evLitPress (i a : ℕ) : ℤ := evPairWord (19 + a) (evNodeLitN i)

/-- The mixed pairing of the field `a` at the node `i`, at the scale `2^152`. -/
def evLitMix (i a : ℕ) : ℤ := evPairWord (38 + a) (evNodeLitN i)

/-- The kernel sum of the field `a`. -/
def evKernelGram (a : ℕ) : ℝ := ∑ i : Fin 1807,
  (splitTau 1806 i * evLitVel i a + splitPress 1 1806 i * evLitPress i a +
    splitMix 1 1806 i * (2 * evLitMix i a)) / 2 ^ 152

/-- The signed defect sum of the field `a`. -/
def evKernelDefectSum (a : ℕ) : ℝ := ∑ i : Fin 1807,
  splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i * evLitPress i a / 2 ^ 152

/-- The absolute defect sum of the field `a`. -/
def evKernelDefectAbs (a : ℕ) : ℝ := ∑ i : Fin 1807,
  |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
    |(evLitPress i a : ℝ)| / 2 ^ 152

/-! ### The weights of `μ = 1` -/

/-- The pressure weight is unchanged when the pressure sign parameter changes from `-1` to `1`,
since it depends quadratically on that parameter. -/
theorem splitPress_one_eq (i : Fin 1807) : splitPress 1 1806 i = splitPress (-1) 1806 i := by
  unfold splitPress; ring

/-- The mixed weight changes sign when the pressure sign parameter changes from `-1` to `1`. -/
theorem splitMix_one_eq (i : Fin 1807) : splitMix 1 1806 i = -splitMix (-1) 1806 i := by
  unfold splitMix; ring

/-- The completed-square defect is unchanged by reversing the mixed-weight sign, allowing the even
kernel to reuse the odd defect bounds. -/
theorem splitDefect_one_eq (i : Fin 1807) :
    splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i =
      splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i := by
  unfold splitDefect
  rw [splitPress_one_eq, splitMix_one_eq, neg_sq]

/-- At every radial quadrature node, the even mixed weight has magnitude at most `101/100` times the
positive radial weight. -/
theorem abs_splitMix_one_le (i : Fin 1807) :
    |splitMix 1 1806 i| ≤ 101 / 100 * splitTau 1806 i := by
  rw [splitMix_one_eq, abs_neg]; exact abs_splitMix_le i

/-- The even completed-square defect is bounded in magnitude by `4/10^8` times the radial weight at
every quadrature node. -/
theorem abs_splitDefect_one_le_global (i : Fin 1807) :
    |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| ≤
      4 / 10 ^ 8 * splitTau 1806 i := by
  rw [splitDefect_one_eq]; exact abs_splitDefect_le_global i

/-- The node-specific certified dyadic defect ratio bounds the even defect relative to the radial
weight, sharpening the uniform defect estimate. -/
theorem abs_splitDefect_one_le (i : Fin 1807) :
    |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| ≤
      (defRatio i : ℝ) / 2 ^ 70 * splitTau 1806 i := by
  rw [splitDefect_one_eq]; exact abs_splitDefect_le i

/-! ### Integer node terms -/

/-- The velocity term `h_i v_i`. -/
def evNodeV (i a : ℕ) : ℤ := nodeH i * evLitVel i a

/-- The pressure term `h_i ĉ_i² p_i`. -/
def evNodeP (i a : ℕ) : ℤ := nodeH i * nodeCosWord i ^ 2 * evLitPress i a

/-- The mixed term `Ŝ_{1806-i} 2 m_i`. -/
def evNodeX (i a : ℕ) : ℤ := sinMid (1806 - i) * (2 * evLitMix i a)

/-- The cosine error term `h_i |p_i|`. -/
def evNodeEP (i a : ℕ) : ℤ := nodeH i * |evLitPress i a|

/-- The sine-weight error term `g_{1806-i} |2 m_i|`. -/
def evNodeEX (i a : ℕ) : ℤ := sinGap (1806 - i) * |2 * evLitMix i a|

/-- The squared sine-weight term `(2 / h_i) Ŝ_{1806-i}² p_i`. -/
def evNodeQ (i a : ℕ) : ℤ := nodeHInv i * sinMid (1806 - i) ^ 2 * evLitPress i a

/-- The error term `(2 / h_i) g (2 Ŝ + g) |p_i|` of the squared sine weight. -/
def evNodeEQ (i a : ℕ) : ℤ :=
  nodeHInv i * sinGap (1806 - i) * (2 * sinMid (1806 - i) + sinGap (1806 - i)) * |evLitPress i a|

/-- The defect-ratio term `ρ_i h_i |p_i|`. -/
def evNodeRP (i a : ℕ) : ℤ := (defRatio i : ℤ) * nodeH i * |evLitPress i a|

/-- **The even Gram term of a node** is an affine function of `π` with integer coefficients, up
to the cosine and sine-weight errors. -/
theorem abs_evGramTerm_sub_le (i : Fin 1807) (a : ℕ) :
    |(splitTau 1806 i * evLitVel i a + splitPress 1 1806 i * evLitPress i a +
        splitMix 1 1806 i * (2 * evLitMix i a)) -
      (Real.pi / (4 * 1806) * (evNodeV i a + evNodeP i a / 2 ^ 124) +
        evNodeX i a / (2 * 1806 * 2 ^ 100))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * evNodeEP i a) +
        evNodeEX i a / (2 * 1806 * 2 ^ 100) := by
  have hS := abs_quarterSinWeight_sub_sinMid_le (n := 1806 - i) (by omega)
  have hc := abs_nodeCosWord_sub_le i
  have hc1 := Real.abs_cos_le_one (betaNode 1806 i)
  have hsq := abs_cos_sq_sub_le hc1 hc
  rw [splitTau_eq, splitPress_one_eq, splitPress_eq, splitMix_one_eq, splitMix_eq, neg_neg]
  simp only [evNodeV, evNodeP, evNodeX, evNodeEP, evNodeEX]
  push_cast
  set c := Real.cos (betaNode 1806 i)
  set S := quarterSinWeight 1806 (1806 - i)
  set ĉ := (nodeCosWord i : ℝ)
  set h := (nodeH i : ℝ)
  set p := (evLitPress i a : ℝ)
  set m := 2 * (evLitMix i a : ℝ)
  set D : ℝ := 2 * 1806 * 2 ^ 100
  have hh : 0 ≤ h := by simp only [h]; exact_mod_cast (nodeH_pos i).le
  have hD : 0 < D := by positivity
  have hπ : 0 ≤ Real.pi / (4 * 1806) := by positivity
  have e : Real.pi / (4 * 1806) * h * (evLitVel i a : ℝ) + Real.pi / (4 * 1806) * h * c ^ 2 * p +
      S * m - (Real.pi / (4 * 1806) * (h * (evLitVel i a : ℝ) + h * ĉ ^ 2 * p / 2 ^ 124) +
        (sinMid (1806 - i) : ℝ) * m / D) =
      Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p) +
        (S - (sinMid (1806 - i) : ℝ) / D) * m := by
    ring
  rw [e]
  calc |Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p) +
        (S - (sinMid (1806 - i) : ℝ) / D) * m|
      ≤ |Real.pi / (4 * 1806) * h * ((c ^ 2 - ĉ ^ 2 / 2 ^ 124) * p)| +
          |(S - (sinMid (1806 - i) : ℝ) / D) * m| := abs_add_le _ _
    _ ≤ Real.pi / (4 * 1806) * h * ((2 ^ 63 + 1) / 2 ^ 124 * |p|) +
          (sinGap (1806 - i) : ℝ) / D * |m| := by
        simp only [abs_mul]
        rw [abs_of_nonneg hπ, abs_of_nonneg hh]
        gcongr
    _ = Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (h * |p|)) +
          (sinGap (1806 - i) : ℝ) * |m| / D := by ring

/-- **The even defect term of a node** is an affine function of `π` and `1 / π` with integer
coefficients, up to the cosine and sine-weight errors. -/
theorem abs_evDefectTerm_sub_le (i : Fin 1807) (a : ℕ) :
    |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i * evLitPress i a -
      (Real.pi / (4 * 1806) * (evNodeP i a / 2 ^ 124) -
        4 * 1806 / Real.pi * (evNodeQ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * evNodeEP i a) +
        4 * 1806 / Real.pi * (evNodeEQ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
  have hS := abs_quarterSinWeight_sub_sinMid_le (n := 1806 - i) (by omega)
  have hc := abs_nodeCosWord_sub_le i
  have hc1 := Real.abs_cos_le_one (betaNode 1806 i)
  have hsq := abs_cos_sq_sub_le hc1 hc
  have hq := nodeH_mul_nodeHInv i
  have hSm : (0 : ℝ) ≤ sinMid (1806 - i) := by exact_mod_cast sinMid_nonneg _
  rw [splitDefect_one_eq, splitDefect, splitTau_eq, splitPress_eq, splitMix_eq]
  simp only [evNodeP, evNodeEP, evNodeQ, evNodeEQ]
  push_cast
  set c := Real.cos (betaNode 1806 i)
  set S := quarterSinWeight 1806 (1806 - i)
  set ĉ := (nodeCosWord i : ℝ)
  set h := (nodeH i : ℝ)
  set q := (nodeHInv i : ℝ)
  set p := (evLitPress i a : ℝ)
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

end NavierStokes.Nonuniqueness.EvenResidual
