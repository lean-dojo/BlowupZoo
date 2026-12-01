/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumSamples
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumDerivatives
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumBudget
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumMoment
public import NavierStokes.Nonuniqueness.Profile.CompensationAngularReflection
public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation
public import NavierStokes.Nonuniqueness.Profile.FrozenParameters
public import PDE.Analysis.Approximation.BilinearInterpolation
public import PDE.Analysis.Approximation.UniformGrid

/-!
# The smallest eigenvalue of the compensation matrix

The published compensation matrix satisfies `⟪Q x v, v⟫ ≥ -δ_Q |v| ^ 2` at every point `x`, with
`δ_Q = 1 / 5000` (`publishedCompensation_quadForm_ge`).

The proof covers the square `[0, π / 2] ^ 2` of the spectral radial variable and the polar angle
by `64 × 64` blocks of `32 × 32` cells of the fine grid of spacing `h = π / 4096`.
`compensationMinimumField` gives every block its vertex cover, `2 ^ a × 2 ^ c` cells, its vertex
threshold and bounds of the second differences of the entries on its samples:

* the node checks bound, at every even fine radial node and every angular node of a block, the
  radial second difference with step `2 h` and the angular one with step `h` of the computed
  values; with the value error `35 / 2 ^ 28` and the fourth moments of the coefficients they
  bound the second derivatives at the samples, and bilinear interpolation between the samples
  bounds them on the whole block (`compensationMinimum_radial_block`,
  `compensationMinimum_angular_block`);
* the vertex tests give the bound `-(τ - 2 ^ 22) 2 ^ (-24) - 3 · 35 / 2 ^ 28` at every vertex
  (`compensationMinimum_vertex_quadForm`);
* on a cell the entries differ from their bilinear interpolants by the cell remainders, bounded
  through the block bounds of the second derivatives, and the budget of the block
  (`compensationMinimumBudgetCheck`, `compensationMinimum_budget`) keeps the vertex bound plus
  the Frobenius norm of the remainders within `1 / 5000`
  (`compensationMinimum_block_quadForm_ge`).

The equatorial reflection extends the bound to `[0, π]`, the frame transfer to the Cartesian
operator, and beyond radius `32` the matrix vanishes.

`Computation/Compensation/generate-compensation-minimum-modules.py` designs the cover (`350,840`
vertices) and writes the block table `CompensationMinimumCover` and the mechanical modules of
`Profile/Certificates/`.

## Implementation notes

Sections 4.2 and 7.4 take `Q` positive definite. We prove only `Q ≥ -δ_Q`, and the capture estimates
of `Ball` use the shifted form `Q_δ = Q + δ_Q 1_{B(0,32)} I`, which is positive semidefinite.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 4.2: the positivity of `Q` assumed with equation (4.11), in the weaker form `Q ≥ -δ_Q`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open CAS.Numerics PDE.Analysis.Approximation Finset
open PDE.CoordinateSystems.Spherical
open scoped InnerProductSpace

/-! ### The node checks -/

/-- The checks of band `p` at the even fine radial node `i`, from the values at the radial nodes
`i`, `i + 2` and `i + 4` (the fine nodes `i - 2`, `i` and `i + 2`). -/
def compensationMinimumNodeCheckAt (p i : ℕ) : Bool :=
  compensationMinimumNodeCheck p i (compensationMinimumValues 0 i) (compensationMinimumValues 1 i)
    (compensationMinimumValues 2 i) (compensationMinimumValues 3 i)
    (compensationMinimumValues 4 i) (compensationMinimumValues 5 i)
    (compensationMinimumValues 0 (i + 2)) (compensationMinimumValues 1 (i + 2))
    (compensationMinimumValues 2 (i + 2)) (compensationMinimumValues 3 (i + 2))
    (compensationMinimumValues 4 (i + 2)) (compensationMinimumValues 5 (i + 2))
    (compensationMinimumValues 0 (i + 4)) (compensationMinimumValues 1 (i + 4))
    (compensationMinimumValues 2 (i + 4)) (compensationMinimumValues 3 (i + 4))
    (compensationMinimumValues 4 (i + 4)) (compensationMinimumValues 5 (i + 4))

/-- The scan of band `p` started at the radial node `i`. -/
def compensationMinimumEvenScanAt (p e n i : ℕ) : Bool :=
  compensationMinimumEvenScan p e n (compensationMinimumValues 0 i) (compensationMinimumValues 1 i)
    (compensationMinimumValues 2 i) (compensationMinimumValues 3 i)
    (compensationMinimumValues 4 i) (compensationMinimumValues 5 i)
    (compensationMinimumValues 0 (i + 2)) (compensationMinimumValues 1 (i + 2))
    (compensationMinimumValues 2 (i + 2)) (compensationMinimumValues 3 (i + 2))
    (compensationMinimumValues 4 (i + 2)) (compensationMinimumValues 5 (i + 2))

/-- A passing even-node scan gives every node check in its step-two interval, under the stated
endpoint relation. -/
theorem compensationMinimumEvenScanAt_spec (p e : ℕ) :
    ∀ n i, i + 2 * n = e + 2 → compensationMinimumEvenScanAt p e n i = true →
      ∀ k < n, compensationMinimumNodeCheckAt p (i + 2 * k) = true := by
  intro n
  induction n with
  | zero => intro i _ _ k hk; omega
  | succ n ih =>
    intro i hi h k hk
    have hstep : ∀ c, c = e - 2 * n + 4 → compensationMinimumEvenScanAt p e (n + 1) i =
        (compensationMinimumNodeCheck p (e - 2 * n) (compensationMinimumValues 0 i)
          (compensationMinimumValues 1 i) (compensationMinimumValues 2 i)
          (compensationMinimumValues 3 i) (compensationMinimumValues 4 i)
          (compensationMinimumValues 5 i)
          (compensationMinimumValues 0 (i + 2)) (compensationMinimumValues 1 (i + 2))
          (compensationMinimumValues 2 (i + 2)) (compensationMinimumValues 3 (i + 2))
          (compensationMinimumValues 4 (i + 2)) (compensationMinimumValues 5 (i + 2))
          (compensationMinimumValues 0 c) (compensationMinimumValues 1 c)
          (compensationMinimumValues 2 c) (compensationMinimumValues 3 c)
          (compensationMinimumValues 4 c) (compensationMinimumValues 5 c) &&
        compensationMinimumEvenScan p e n
          (compensationMinimumValues 0 (i + 2)) (compensationMinimumValues 1 (i + 2))
          (compensationMinimumValues 2 (i + 2)) (compensationMinimumValues 3 (i + 2))
          (compensationMinimumValues 4 (i + 2)) (compensationMinimumValues 5 (i + 2))
          (compensationMinimumValues 0 c) (compensationMinimumValues 1 c)
          (compensationMinimumValues 2 c) (compensationMinimumValues 3 c)
          (compensationMinimumValues 4 c) (compensationMinimumValues 5 c)) := by
      intro c hc; subst hc; rfl
    have he : e - 2 * n = i := by omega
    rw [hstep _ rfl, he, Bool.and_eq_true] at h
    rcases k with _ | k
    · exact h.1
    · have := ih (i + 2) (by omega) h.2 k (by omega)
      rwa [show i + 2 + 2 * k = i + 2 * (k + 1) by ring] at this

/-- What a passing check of half `s` of band `p` gives at its nodes. -/
theorem compensationMinimumHalfCheck_spec {p s : ℕ} (h : compensationMinimumHalfCheck p s = true) :
    (∀ k < 9, compensationMinimumNodeCheckAt p (32 * p + 16 * s + 2 * k) = true) ∧
    (compensationMinimumField p 0 15 = 1 → ∀ k < 8,
      compensationMinimumOddNodeCheck p (32 * p + 16 * s + (2 * k + 1)) = true) := by
  have e : compensationMinimumHalfCheck p s =
      (compensationMinimumEvenScanAt p (32 * p + 16 * s + 16) 9 (32 * p + 16 * s) &&
        cond (Nat.beq (compensationMinimumField p 0 15) 1)
          (natAll 8 fun k ↦ compensationMinimumOddNodeCheck p (32 * p + 16 * s + (2 * k + 1)))
          true) := rfl
  rw [e, Bool.and_eq_true] at h
  refine ⟨compensationMinimumEvenScanAt_spec p _ 9 _ (by omega) h.1, fun hf k hk ↦ ?_⟩
  have h2 := h.2
  rw [hf] at h2
  simp only [show Nat.beq 1 1 = true from rfl, Bool.cond_true] at h2
  exact natAll_spec h2 hk

/-- Every even node of every band passes its checks. -/
theorem compensationMinimum_node_even {p k : ℕ} (hp : p < 64) (hk : k ≤ 16) :
    compensationMinimumNodeCheckAt p (32 * p + 2 * k) = true := by
  have hrow (s : ℕ) (hs : s < 2) : compensationMinimumHalfCheck p s = true := by
    have h := compensationMinimumRowCheck_all (h := 2 * p + s) (by omega)
    change compensationMinimumHalfCheck ((2 * p + s) / 2) ((2 * p + s) % 2) = true at h
    rwa [show (2 * p + s) / 2 = p by omega, show (2 * p + s) % 2 = s by omega] at h
  by_cases hk8 : k ≤ 8
  · have := (compensationMinimumHalfCheck_spec (hrow 0 (by norm_num))).1 k (by omega)
    simpa using this
  · have := (compensationMinimumHalfCheck_spec (hrow 1 (by norm_num))).1 (k - 8) (by omega)
    rwa [show 32 * p + 16 * 1 + 2 * (k - 8) = 32 * p + 2 * k by omega] at this

/-- In a marked band every odd node passes its vertex tests. -/
theorem compensationMinimum_node_odd {p k : ℕ} (hp : p < 64) (hk : k < 16)
    (hf : compensationMinimumField p 0 15 = 1) :
    compensationMinimumOddNodeCheck p (32 * p + (2 * k + 1)) = true := by
  have hrow (s : ℕ) (hs : s < 2) : compensationMinimumHalfCheck p s = true := by
    have h := compensationMinimumRowCheck_all (h := 2 * p + s) (by omega)
    change compensationMinimumHalfCheck ((2 * p + s) / 2) ((2 * p + s) % 2) = true at h
    rwa [show (2 * p + s) / 2 = p by omega, show (2 * p + s) % 2 = s by omega] at h
  by_cases hk8 : k < 8
  · have := (compensationMinimumHalfCheck_spec (hrow 0 (by norm_num))).2 hf k hk8
    simpa using this
  · have := (compensationMinimumHalfCheck_spec (hrow 1 (by norm_num))).2 hf (k - 8) (by omega)
    rwa [show 32 * p + 16 * 1 + (2 * (k - 8) + 1) = 32 * p + (2 * k + 1) by omega] at this

/-- A passing minimum node check includes the three-sample derivative check for each of the six
compensation entries. -/
theorem compensationMinimumNodeCheckAt_derivative {p i : ℕ}
    (h : compensationMinimumNodeCheckAt p i = true) (slot : Fin 6) :
    compensationMinimumDerivativeCheck p slot.val (compensationMinimumValues slot i)
      (compensationMinimumValues slot (i + 2)) (compensationMinimumValues slot (i + 4)) = true := by
  simp only [compensationMinimumNodeCheckAt, compensationMinimumNodeCheck,
    Bool.and_eq_true] at h
  fin_cases slot
  · exact h.1.1.1.1.1.1
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2

/-- A passing minimum node check includes the matrix vertex check at its middle radial sample. -/
theorem compensationMinimumNodeCheckAt_vertex {p i : ℕ}
    (h : compensationMinimumNodeCheckAt p i = true) :
    compensationMinimumNodeVertexCheck p i (compensationMinimumValues 0 (i + 2))
      (compensationMinimumValues 1 (i + 2)) (compensationMinimumValues 2 (i + 2))
      (compensationMinimumValues 3 (i + 2)) (compensationMinimumValues 4 (i + 2))
      (compensationMinimumValues 5 (i + 2)) = true := by
  simp only [compensationMinimumNodeCheckAt, compensationMinimumNodeCheck,
    Bool.and_eq_true] at h
  exact h.2

/-! ### Second derivatives at the samples -/

/-- The radial sampling node has mesh `π/4096` with index offset two, interpreted in ℝ before
subtraction. -/
theorem compensationMinimumRadialNode_eq (i : ℕ) :
    compensationMinimumRadialNode i = ((i : ℝ) - 2) * (Real.pi / 4096) := by
  unfold compensationMinimumRadialNode; ring

/-- The angular sampling node has mesh `π/4096` with index offset one, interpreted in ℝ before
subtraction. -/
theorem compensationMinimumAngularNode_eq (j : ℕ) :
    compensationMinimumAngularNode j = ((j : ℝ) - 1) * (Real.pi / 4096) := by
  unfold compensationMinimumAngularNode; ring

/-- The first 300 radial compensation modes have frequencies at most 600. -/
theorem compensationRadialFrequency_le (slot : Fin 6) {m : ℕ} (hm : m < 300) :
    compensationRadialFrequency slot m ≤ 600 := by
  have : (m : ℝ) ≤ 299 := by exact_mod_cast Nat.le_of_lt_succ hm
  fin_cases slot <;> simp [compensationRadialFrequency] <;> linarith

/-- The first 150 angular compensation modes have frequencies at most 300. -/
theorem compensationAngularFrequency_le (slot : Fin 6) {l : ℕ} (hl : l < 150) :
    compensationAngularFrequency slot l ≤ 300 := by
  have : (l : ℝ) ≤ 149 := by exact_mod_cast Nat.le_of_lt_succ hl
  fin_cases slot <;> simp [compensationAngularFrequency] <;> linarith

/-- The radial frequency times the minimum-check step `π/2048` has magnitude at most one. -/
theorem compensationMinimum_radialStep (slot : Fin 6) (m : Fin 300) :
    |compensationRadialFrequency slot m * (Real.pi / 2048)| ≤ 1 := by
  have h1 := compensationRadialFrequency_le slot m.isLt
  have h0 := (compensationRadialFrequency_pos slot m).le
  rw [abs_of_nonneg (by positivity)]
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

/-- The angular frequency times the minimum-check step `π/4096` has magnitude at most one. -/
theorem compensationMinimum_angularStep (slot : Fin 6) (l : Fin 150) :
    |compensationAngularFrequency slot l * (Real.pi / 4096)| ≤ 1 := by
  have h1 := compensationAngularFrequency_le slot l.isLt
  have h0 := compensationAngularFrequency_nonneg slot l
  rw [abs_of_nonneg (by positivity)]
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

/-- The bound of the radial second derivative of an entry at a sample of band `p`. -/
theorem compensationMinimum_radial_sample {p i j : ℕ} (slot : Fin 6)
    (hnode : compensationMinimumNodeCheckAt p i = true) (hj : j < 2049) :
    |iteratedDeriv 2 (fun r ↦ publishedCompensation.normalizedEntry slot r (j * (Real.pi / 4096)))
        (i * (Real.pi / 4096))| ≤
      ((compensationMinimumField p (min (j / 32) 63) (3 + slot.val) : ℝ) / 2 ^ 24 +
          4 * (35 / 2 ^ 28) + 5 / 48 * (Real.pi / 2048) ^ 4 *
            publishedCompensation.radialDerivativeBudget slot 4) / (Real.pi / 2048) ^ 2 := by
  set H := Real.pi / 2048 with hH
  set t := (i : ℝ) * (Real.pi / 4096)
  set θ := (j : ℝ) * (Real.pi / 4096)
  have hd := compensationMinimumNodeCheckAt_derivative hnode slot
  have hspec := (compensationMinimumDerivativeCheck_spec p slot (ι := i + 2)
    (by rwa [Nat.add_sub_cancel]) hj).1
  rw [Nat.add_sub_cancel] at hspec
  have hv (ι : ℕ) := compensationMinimumValues_approx slot ι (κ := j + 1) (by omega)
  have e0 : compensationMinimumRadialNode i = t - H := by
    rw [compensationMinimumRadialNode_eq]; simp only [t, H]; ring
  have e1 : compensationMinimumRadialNode (i + 2) = t := by
    rw [compensationMinimumRadialNode_eq]; simp only [t]; push_cast; ring
  have e2 : compensationMinimumRadialNode (i + 2 + 2) = t + H := by
    rw [compensationMinimumRadialNode_eq]; simp only [t, H]; push_cast; ring
  have ea : compensationMinimumAngularNode (j + 1) = θ := by
    rw [compensationMinimumAngularNode_eq]; simp only [θ]; push_cast; ring
  have h0 := hv i
  have h1 := hv (i + 2)
  have h2 := hv (i + 2 + 2)
  rw [e0, ea] at h0
  rw [e1, ea] at h1
  rw [e2, ea] at h2
  have hfd := publishedCompensation.abs_radialSecondDifference_sub_le slot
    (H := H) (fun m ↦ compensationMinimum_radialStep slot m) t θ
  rw [publishedCompensation.radialAngularDerivative_zero] at hfd
  have hD : |((signedSlot 116 (j + 1) (compensationMinimumValues slot i) -
      2 * signedSlot 116 (j + 1) (compensationMinimumValues slot (i + 2)) +
      signedSlot 116 (j + 1) (compensationMinimumValues slot (i + 2 + 2)) : ℤ) : ℝ)| ≤
      (compensationMinimumField p (min (j / 32) 63) (3 + slot.val) : ℝ) * 2 ^ 72 := by
    exact_mod_cast hspec
  push_cast at hD
  have hH0 : 0 < H ^ 2 := by positivity
  rw [le_div_iff₀ hH0]
  set g := iteratedDeriv 2 (fun r ↦ publishedCompensation.normalizedEntry slot r θ) t
  set V0 := (signedSlot 116 (j + 1) (compensationMinimumValues slot i) : ℝ)
  set V1 := (signedSlot 116 (j + 1) (compensationMinimumValues slot (i + 2)) : ℝ)
  set V2 := (signedSlot 116 (j + 1) (compensationMinimumValues slot (i + 2 + 2)) : ℝ)
  have hD' : |V0 / 2 ^ 96 - 2 * (V1 / 2 ^ 96) + V2 / 2 ^ 96| ≤
      (compensationMinimumField p (min (j / 32) 63) (3 + slot.val) : ℝ) / 2 ^ 24 := by
    rw [show V0 / 2 ^ 96 - 2 * (V1 / 2 ^ 96) + V2 / 2 ^ 96 = (V0 - 2 * V1 + V2) / 2 ^ 96 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96), div_le_div_iff₀ (by positivity)
        (by positivity)]
    calc |V0 - 2 * V1 + V2| * 2 ^ 24 ≤
        (compensationMinimumField p (min (j / 32) 63) (3 + slot.val) : ℝ) * 2 ^ 72 * 2 ^ 24 :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring
  rw [abs_le] at h0 h1 h2 hfd hD'
  have hg : |g| * H ^ 2 = |H ^ 2 * g| := by rw [abs_mul, abs_of_pos hH0, mul_comm]
  rw [hg, abs_le]
  clear_value V0 V1 V2 g
  constructor <;> linarith

/-- The bound of the angular second derivative of an entry at a sample of band `p`. -/
theorem compensationMinimum_angular_sample {p i j : ℕ} (slot : Fin 6)
    (hnode : compensationMinimumNodeCheckAt p i = true) (hj : j < 2049) :
    |publishedCompensation.radialAngularDerivative slot 0 2 (i * (Real.pi / 4096))
        (j * (Real.pi / 4096))| ≤
      ((compensationMinimumField p (min (j / 32) 63) (9 + slot.val) : ℝ) / 2 ^ 24 +
          4 * (35 / 2 ^ 28) + 5 / 48 * (Real.pi / 4096) ^ 4 *
            publishedCompensation.angularFourthBudget slot) / (Real.pi / 4096) ^ 2 := by
  set H := Real.pi / 4096 with hH
  set t := (i : ℝ) * H
  set θ := (j : ℝ) * H
  have hd := compensationMinimumNodeCheckAt_derivative hnode slot
  have hspec := (compensationMinimumDerivativeCheck_spec p slot (ι := i + 2)
    (by rwa [Nat.add_sub_cancel]) hj).2
  have hv (κ : ℕ) (hκ : κ < 2051) := compensationMinimumValues_approx slot (i + 2) hκ
  have e1 : compensationMinimumRadialNode (i + 2) = t := by
    rw [compensationMinimumRadialNode_eq]; simp only [t, H]; push_cast; ring
  have ea0 : compensationMinimumAngularNode j = θ - H := by
    rw [compensationMinimumAngularNode_eq]; simp only [θ, H]; ring
  have ea1 : compensationMinimumAngularNode (j + 1) = θ := by
    rw [compensationMinimumAngularNode_eq]; simp only [θ, H]; push_cast; ring
  have ea2 : compensationMinimumAngularNode (j + 2) = θ + H := by
    rw [compensationMinimumAngularNode_eq]; simp only [θ, H]; push_cast; ring
  have h0 := hv j (by omega)
  have h1 := hv (j + 1) (by omega)
  have h2 := hv (j + 2) (by omega)
  rw [e1, ea0] at h0
  rw [e1, ea1] at h1
  rw [e1, ea2] at h2
  have hfd := publishedCompensation.abs_angularSecondDifference_sub_le slot
    (H := H) (fun l ↦ compensationMinimum_angularStep slot l) t θ
  have hD : |((signedSlot 116 j (compensationMinimumValues slot (i + 2)) -
      2 * signedSlot 116 (j + 1) (compensationMinimumValues slot (i + 2)) +
      signedSlot 116 (j + 2) (compensationMinimumValues slot (i + 2)) : ℤ) : ℝ)| ≤
      (compensationMinimumField p (min (j / 32) 63) (9 + slot.val) : ℝ) * 2 ^ 72 := by
    exact_mod_cast hspec
  push_cast at hD
  have hH0 : 0 < H ^ 2 := by positivity
  rw [le_div_iff₀ hH0]
  set g := publishedCompensation.radialAngularDerivative slot 0 2 t θ
  set V0 := (signedSlot 116 j (compensationMinimumValues slot (i + 2)) : ℝ)
  set V1 := (signedSlot 116 (j + 1) (compensationMinimumValues slot (i + 2)) : ℝ)
  set V2 := (signedSlot 116 (j + 2) (compensationMinimumValues slot (i + 2)) : ℝ)
  have hD' : |V0 / 2 ^ 96 - 2 * (V1 / 2 ^ 96) + V2 / 2 ^ 96| ≤
      (compensationMinimumField p (min (j / 32) 63) (9 + slot.val) : ℝ) / 2 ^ 24 := by
    rw [show V0 / 2 ^ 96 - 2 * (V1 / 2 ^ 96) + V2 / 2 ^ 96 = (V0 - 2 * V1 + V2) / 2 ^ 96 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96), div_le_div_iff₀ (by positivity)
        (by positivity)]
    calc |V0 - 2 * V1 + V2| * 2 ^ 24 ≤
        (compensationMinimumField p (min (j / 32) 63) (9 + slot.val) : ℝ) * 2 ^ 72 * 2 ^ 24 :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring
  rw [abs_le] at h0 h1 h2 hfd hD'
  have hg : |g| * H ^ 2 = |H ^ 2 * g| := by rw [abs_mul, abs_of_pos hH0, mul_comm]
  unfold CompensationCoefficients.angularFourthBudget
  rw [hg, abs_le]
  clear_value V0 V1 V2 g
  constructor <;> linarith

/-! ### Second derivatives on the blocks -/

/-- A point of `[A h, (A + n m) h]` lies in one of the `n` cells
`[(A + m k) h, (A + m (k + 1)) h]`. -/
theorem compensationMinimum_exists_cell {h A x : ℝ} {n m : ℕ} (hh : 0 < h) (hn : 0 < n)
    (hm : 0 < m) (hx : x ∈ Set.Icc (A * h) ((A + n * m) * h)) :
    ∃ k < n, x ∈ Set.Icc ((A + m * k) * h) ((A + m * (k + 1)) * h) := by
  have hnm : (0 : ℝ) < n * m * h := by positivity
  have hu : (x - A * h) / (n * m * h) ∈ Set.Icc 0 1 := by
    constructor
    · exact div_nonneg (by linarith [hx.1]) hnm.le
    · rw [div_le_one hnm]; nlinarith [hx.2]
  obtain ⟨⟨k, hk⟩, hk1, hk2⟩ := exists_uniform_unit_cell n hn hu
  set u := (x - A * h) / (n * m * h) with hu_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmh : (0 : ℝ) < m * h := by positivity
  have h1 : (k : ℝ) ≤ u * n := by
    have := hk1; simp only at this; rwa [div_le_iff₀ hn0] at this
  have h2 : u * n ≤ k + 1 := by
    have := hk2; simp only at this; rwa [le_div_iff₀ hn0] at this
  have hx' : x = A * h + (u * n) * (m * h) := by
    rw [hu_def]; field_simp; ring
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hx']
    have := mul_le_mul_of_nonneg_right h1 hmh.le
    nlinarith
  · rw [hx']
    have := mul_le_mul_of_nonneg_right h2 hmh.le
    nlinarith

/-- Within a 32-index angular block, the clamped field value is bounded by the maximum of its two
neighboring block values. -/
theorem compensationMinimum_field_le {p q j f : ℕ} (hq : q < 64) (hj1 : 32 * q ≤ j)
    (hj2 : j ≤ 32 * q + 32) :
    compensationMinimumField p (min (j / 32) 63) f ≤
      Nat.max (compensationMinimumField p q f) (compensationMinimumField p (q + 1) f) := by
  have : min (j / 32) 63 = q ∨ min (j / 32) 63 = q + 1 := by omega
  rcases this with h | h <;> rw [h]
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- The bound of the radial second derivative of entry `slot` on block `(p, q)`. -/
def compensationMinimumRadialBound (p q : ℕ) (slot : Fin 6) : ℝ :=
  ((Nat.max (compensationMinimumField p q (3 + slot.val))
      (compensationMinimumField p (q + 1) (3 + slot.val)) : ℝ) / 2 ^ 24 + 4 * (35 / 2 ^ 28) +
    5 / 48 * (Real.pi / 2048) ^ 4 * publishedCompensation.radialDerivativeBudget slot 4) /
      (Real.pi / 2048) ^ 2 +
    (publishedCompensation.radialDerivativeBudget slot 4 * (Real.pi / 2048) ^ 2 +
      publishedCompensation.angularSecondDerivativeBudget slot 2 * (Real.pi / 4096) ^ 2) / 8

/-- The bound of the angular second derivative of entry `slot` on block `(p, q)`. -/
def compensationMinimumAngularBound (p q : ℕ) (slot : Fin 6) : ℝ :=
  ((Nat.max (compensationMinimumField p q (9 + slot.val))
      (compensationMinimumField p (q + 1) (9 + slot.val)) : ℝ) / 2 ^ 24 + 4 * (35 / 2 ^ 28) +
    5 / 48 * (Real.pi / 4096) ^ 4 * publishedCompensation.angularFourthBudget slot) /
      (Real.pi / 4096) ^ 2 +
    (publishedCompensation.angularSecondDerivativeBudget slot 2 * (Real.pi / 2048) ^ 2 +
      publishedCompensation.angularFourthBudget slot * (Real.pi / 4096) ^ 2) / 8

/-- The sample cell of a point of block `(p, q)`. -/
theorem compensationMinimum_sample_cell {p q : ℕ} {t θ : ℝ}
    (ht : t ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096)) ((32 * p + 32 : ℕ) * (Real.pi / 4096)))
    (hθ : θ ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096)) ((32 * q + 32 : ℕ) * (Real.pi / 4096))) :
    ∃ k < 16, ∃ l < 32,
      t ∈ Set.Icc ((32 * p + 2 * k : ℕ) * (Real.pi / 4096))
        ((32 * p + 2 * k + 2 : ℕ) * (Real.pi / 4096)) ∧
      θ ∈ Set.Icc ((32 * q + l : ℕ) * (Real.pi / 4096))
        ((32 * q + l + 1 : ℕ) * (Real.pi / 4096)) := by
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  obtain ⟨k, hk, htk⟩ := compensationMinimum_exists_cell (x := t) (A := ((32 * p : ℕ) : ℝ))
    (n := 16) (m := 2) hh (by norm_num) (by norm_num)
    ⟨by have := ht.1; push_cast at this ⊢; linarith,
      by have := ht.2; push_cast at this ⊢; linarith⟩
  obtain ⟨l, hl, hθl⟩ := compensationMinimum_exists_cell (x := θ) (A := ((32 * q : ℕ) : ℝ))
    (n := 32) (m := 1) hh (by norm_num) (by norm_num)
    ⟨by have := hθ.1; push_cast at this ⊢; linarith,
      by have := hθ.2; push_cast at this ⊢; linarith⟩
  refine ⟨k, hk, l, hl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := htk.1; push_cast at this ⊢; linarith
  · have := htk.2; push_cast at this ⊢; linarith
  · have := hθl.1; push_cast at this ⊢; linarith
  · have := hθl.2; push_cast at this ⊢; linarith

/-- **Radial second derivatives on a block.** -/
theorem compensationMinimum_radial_block {p q : ℕ} (hp : p < 64) (hq : q < 64) (slot : Fin 6)
    {t θ : ℝ}
    (ht : t ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096)) ((32 * p + 32 : ℕ) * (Real.pi / 4096)))
    (hθ : θ ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096)) ((32 * q + 32 : ℕ) * (Real.pi / 4096))) :
    |iteratedDeriv 2 (fun r ↦ publishedCompensation.normalizedEntry slot r θ) t| ≤
      compensationMinimumRadialBound p q slot := by
  unfold compensationMinimumRadialBound
  obtain ⟨k, hk, l, hl, htk, hθl⟩ := compensationMinimum_sample_cell ht hθ
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  set a := ((32 * p + 2 * k : ℕ) : ℝ) * (Real.pi / 4096)
  set b := ((32 * p + 2 * k + 2 : ℕ) : ℝ) * (Real.pi / 4096)
  set c := ((32 * q + l : ℕ) : ℝ) * (Real.pi / 4096)
  set d := ((32 * q + l + 1 : ℕ) : ℝ) * (Real.pi / 4096)
  have hab : a < b := by simp only [a, b]; push_cast; nlinarith
  have hcd : c < d := by simp only [c, d]; push_cast; nlinarith
  have hba : b - a = Real.pi / 2048 := by simp only [a, b]; push_cast; ring
  have hdc : d - c = Real.pi / 4096 := by simp only [c, d]; push_cast; ring
  have hI := abs_publishedCompensation_radialDerivative_sub_bilinearInterpolant_le_moments 2 slot
    hab hcd htk hθl
  rw [show (⟨(2 : Fin 4).val + 2, by omega⟩ : Fin 6) = ⟨4, by omega⟩ from rfl,
    ← publishedCompensation_radialDerivativeBudget_eq_moment ⟨4, by omega⟩ slot,
    ← publishedCompensation_angularSecondDerivativeBudget_eq_moment 2 slot, hba, hdc] at hI
  replace hI : |iteratedDeriv 2 (fun r ↦ publishedCompensation.normalizedEntry slot r θ) t -
      bilinearInterpolant (publishedCompensation.radialAngularDerivative slot 2 0) a b c d t θ| ≤
      publishedCompensation.radialDerivativeBudget slot 4 * (Real.pi / 2048) ^ 2 / 8 +
        publishedCompensation.angularSecondDerivativeBudget slot 2 * (Real.pi / 4096) ^ 2 / 8 := hI
  set B := ((Nat.max (compensationMinimumField p q (3 + slot.val))
      (compensationMinimumField p (q + 1) (3 + slot.val)) : ℝ) / 2 ^ 24 + 4 * (35 / 2 ^ 28) +
    5 / 48 * (Real.pi / 2048) ^ 4 * publishedCompensation.radialDerivativeBudget slot 4) /
      (Real.pi / 2048) ^ 2
  have hcorner (i j : ℕ) (hi : i = 32 * p + 2 * k ∨ i = 32 * p + 2 * k + 2)
      (hj : j = 32 * q + l ∨ j = 32 * q + l + 1) :
      |publishedCompensation.radialAngularDerivative slot 2 0 ((i : ℝ) * (Real.pi / 4096))
        ((j : ℝ) * (Real.pi / 4096))| ≤ B := by
    rw [publishedCompensation.radialAngularDerivative_zero]
    have hnode : compensationMinimumNodeCheckAt p i = true := by
      rcases hi with rfl | rfl
      · exact compensationMinimum_node_even hp (k := k) (by omega)
      · have := compensationMinimum_node_even hp (k := k + 1) (by omega)
        rwa [show 32 * p + 2 * (k + 1) = 32 * p + 2 * k + 2 by ring] at this
    refine (compensationMinimum_radial_sample slot hnode (by omega)).trans ?_
    have hf := compensationMinimum_field_le (p := p) (f := 3 + slot.val) hq
      (j := j) (by omega) (by omega)
    have hf' : (compensationMinimumField p (min (j / 32) 63) (3 + slot.val) : ℝ) ≤
        (Nat.max (compensationMinimumField p q (3 + slot.val))
          (compensationMinimumField p (q + 1) (3 + slot.val)) : ℝ) := by exact_mod_cast hf
    simp only [B]
    gcongr
  have hIb := abs_bilinearInterpolant_le
    (f := publishedCompensation.radialAngularDerivative slot 2 0) hab hcd htk hθl
    (hcorner _ _ (Or.inl rfl) (Or.inl rfl)) (hcorner _ _ (Or.inl rfl) (Or.inr rfl))
    (hcorner _ _ (Or.inr rfl) (Or.inl rfl)) (hcorner _ _ (Or.inr rfl) (Or.inr rfl))
  have htri := abs_sub_abs_le_abs_sub
    (iteratedDeriv 2 (fun r ↦ publishedCompensation.normalizedEntry slot r θ) t)
    (bilinearInterpolant (publishedCompensation.radialAngularDerivative slot 2 0) a b c d t θ)
  linarith

/-- **Angular second derivatives on a block.** -/
theorem compensationMinimum_angular_block {p q : ℕ} (hp : p < 64) (hq : q < 64) (slot : Fin 6)
    {t θ : ℝ}
    (ht : t ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096)) ((32 * p + 32 : ℕ) * (Real.pi / 4096)))
    (hθ : θ ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096)) ((32 * q + 32 : ℕ) * (Real.pi / 4096))) :
    |publishedCompensation.radialAngularDerivative slot 0 2 t θ| ≤
      compensationMinimumAngularBound p q slot := by
  unfold compensationMinimumAngularBound
  obtain ⟨k, hk, l, hl, htk, hθl⟩ := compensationMinimum_sample_cell ht hθ
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  set a := ((32 * p + 2 * k : ℕ) : ℝ) * (Real.pi / 4096)
  set b := ((32 * p + 2 * k + 2 : ℕ) : ℝ) * (Real.pi / 4096)
  set c := ((32 * q + l : ℕ) : ℝ) * (Real.pi / 4096)
  set d := ((32 * q + l + 1 : ℕ) : ℝ) * (Real.pi / 4096)
  have hab : a < b := by simp only [a, b]; push_cast; nlinarith
  have hcd : c < d := by simp only [c, d]; push_cast; nlinarith
  have hba : b - a = Real.pi / 2048 := by simp only [a, b]; push_cast; ring
  have hdc : d - c = Real.pi / 4096 := by simp only [c, d]; push_cast; ring
  have hI := publishedCompensation.abs_angularSecondDerivative_sub_bilinearInterpolant_le slot
    hab hcd htk hθl
  rw [hba, hdc] at hI
  set B := ((Nat.max (compensationMinimumField p q (9 + slot.val))
      (compensationMinimumField p (q + 1) (9 + slot.val)) : ℝ) / 2 ^ 24 + 4 * (35 / 2 ^ 28) +
    5 / 48 * (Real.pi / 4096) ^ 4 * publishedCompensation.angularFourthBudget slot) /
      (Real.pi / 4096) ^ 2
  have hcorner (i j : ℕ) (hi : i = 32 * p + 2 * k ∨ i = 32 * p + 2 * k + 2)
      (hj : j = 32 * q + l ∨ j = 32 * q + l + 1) :
      |publishedCompensation.radialAngularDerivative slot 0 2 ((i : ℝ) * (Real.pi / 4096))
        ((j : ℝ) * (Real.pi / 4096))| ≤ B := by
    have hnode : compensationMinimumNodeCheckAt p i = true := by
      rcases hi with rfl | rfl
      · exact compensationMinimum_node_even hp (k := k) (by omega)
      · have := compensationMinimum_node_even hp (k := k + 1) (by omega)
        rwa [show 32 * p + 2 * (k + 1) = 32 * p + 2 * k + 2 by ring] at this
    refine (compensationMinimum_angular_sample slot hnode (by omega)).trans ?_
    have hf := compensationMinimum_field_le (p := p) (f := 9 + slot.val) hq
      (j := j) (by omega) (by omega)
    have hf' : (compensationMinimumField p (min (j / 32) 63) (9 + slot.val) : ℝ) ≤
        (Nat.max (compensationMinimumField p q (9 + slot.val))
          (compensationMinimumField p (q + 1) (9 + slot.val)) : ℝ) := by exact_mod_cast hf
    simp only [B]
    gcongr
  have hIb := abs_bilinearInterpolant_le
    (f := publishedCompensation.radialAngularDerivative slot 0 2) hab hcd htk hθl
    (hcorner _ _ (Or.inl rfl) (Or.inl rfl)) (hcorner _ _ (Or.inl rfl) (Or.inr rfl))
    (hcorner _ _ (Or.inr rfl) (Or.inl rfl)) (hcorner _ _ (Or.inr rfl) (Or.inr rfl))
  have htri := abs_sub_abs_le_abs_sub (publishedCompensation.radialAngularDerivative slot 0 2 t θ)
    (bilinearInterpolant (publishedCompensation.radialAngularDerivative slot 0 2) a b c d t θ)
  linarith

/-! ### Moments and the budget -/

/-- The sums `∑ l < 150, k l ^ 4` of the angular frequencies of the six entries. -/
def compensationMinimumAngularPowerSum : Fin 6 → ℕ :=
  ![238967999920, 247067999920, 242991000070, 238967999920, 247067999920, 238967999920]

/-- The stored fourth-power angular-frequency sum equals the sum over the 150 active modes. -/
theorem compensationMinimumAngularPowerSum_eq (slot : Fin 6) :
    ∑ l : Fin 150, (compensationAngularFrequencyNat slot l) ^ 4 =
      compensationMinimumAngularPowerSum slot := by
  fin_cases slot <;> decide +kernel

/-- The angular fourth moment through the grid coefficients. -/
theorem compensationMinimum_angularFourthBudget_le (slot : Fin 6) :
    publishedCompensation.angularFourthBudget slot ≤
      ((compensationMinimumAngularFourthMoment slot.val : ℝ) +
        300 * compensationMinimumAngularPowerSum slot) / 2 ^ 40 := by
  set C : Fin 300 → Fin 150 → ℝ := fun m l ↦
    (signedSlot 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val) : ℝ)
  have hc (m : Fin 300) (l : Fin 150) :
      |publishedCompensation.coefficient slot m l| ≤ (|C m l| + 1) / 2 ^ 40 := by
    have h := (compensationMinimumCoefficient_approx slot m l).1
    rw [le_div_iff₀ (by positivity)]
    have h2 := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ 40 * publishedCompensation.coefficient slot m l)
      (C m l)
    rw [abs_sub_comm] at h
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)] at h2
    simp only [C] at h2 ⊢
    linarith
  have hk (l : Fin 150) : compensationAngularFrequency slot l =
      ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) :=
    (cast_compensationAngularFrequencyNat slot l).symm
  have hgrid : (compensationMinimumGridFourthMoment slot : ℝ) =
      ∑ m : Fin 300, ∑ l : Fin 150, |C m l| *
        ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4 := by
    have ho : ∀ l : ℕ, 2 * l + (![0, 2, 1, 0, 2, 0] : Fin 6 → ℕ) slot =
        compensationAngularFrequencyNat slot l := by
      intro l; fin_cases slot <;> rfl
    unfold compensationMinimumGridFourthMoment
    simp only [Nat.mul_eq, Nat.add_eq, ho]
    rw [natSum_eq_sum, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine sum_congr rfl fun m _ ↦ ?_
    rw [natSum_eq_sum, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine sum_congr rfl fun l _ ↦ ?_
    have hs : ((slotAbs 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val) : ℕ) : ℝ) =
        |C m l| := by
      have := cast_slotAbs 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val)
      simp only [C]
      exact_mod_cast this
    rw [hs]
    ring
  have hN : (compensationMinimumGridFourthMoment slot : ℝ) =
      compensationMinimumAngularFourthMoment slot.val := by
    exact_mod_cast compensationMinimumAngularFourthMoment_eq slot
  have hS : (compensationMinimumAngularPowerSum slot : ℝ) =
      ∑ l : Fin 150, ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4 := by
    rw [← compensationMinimumAngularPowerSum_eq]
    push_cast
    rfl
  rw [← hN, hgrid, hS]
  unfold CompensationCoefficients.angularFourthBudget
  rw [le_div_iff₀ (by positivity), sum_mul]
  have hrow : ∀ m : Fin 300, (∑ l : Fin 150, |publishedCompensation.coefficient slot m l| *
      compensationAngularFrequency slot l ^ 4) * 2 ^ 40 ≤
      ∑ l : Fin 150, |C m l| * ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4 +
        ∑ l : Fin 150, ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4 := by
    intro m
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    rw [hk l]
    have h := hc m l
    rw [le_div_iff₀ (by positivity)] at h
    have hp : (0 : ℝ) ≤ ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4 := by positivity
    nlinarith
  calc _ ≤ ∑ m : Fin 300, (∑ l : Fin 150, |C m l| *
        ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4 +
        ∑ l : Fin 150, ((compensationAngularFrequencyNat slot l : ℕ) : ℝ) ^ 4) :=
        sum_le_sum fun m _ ↦ hrow m
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]; ring

/-- The stored radial interpolation constant bounds the prescribed fourth-radial and
mixed-derivative budgets. -/
theorem compensationMinimum_Kt (slot : Fin 6) :
    11 / 12 * publishedCompensation.radialDerivativeBudget slot 4 +
      publishedCompensation.angularSecondDerivativeBudget slot 2 / 8 ≤
        (compensationMinimumKt slot.val : ℝ) := by
  rw [show (4 : ℕ) = (⟨4, by omega⟩ : Fin 6).val from rfl,
    publishedCompensation_radialDerivativeBudget_eq_moment,
    show (2 : ℕ) = (2 : Fin 4).val from rfl,
    publishedCompensation_angularSecondDerivativeBudget_eq_moment]
  fin_cases slot <;>
    simp [publishedCompensationRadialMoment, publishedCompensationRadialMomentsA11,
      publishedCompensationRadialMomentsA12, publishedCompensationRadialMomentsA13,
      publishedCompensationRadialMomentsA22, publishedCompensationRadialMomentsA23,
      publishedCompensationRadialMomentsA33, publishedCompensationAngularMoment,
      publishedCompensationAngularMomentsA11, publishedCompensationAngularMomentsA12,
      publishedCompensationAngularMomentsA13, publishedCompensationAngularMomentsA22,
      publishedCompensationAngularMomentsA23, publishedCompensationAngularMomentsA33,
      compensationMinimumKt] <;> norm_num

/-- The stored angular interpolation constant bounds the fourth-angular and mixed-derivative
budgets. -/
theorem compensationMinimum_Kh (slot : Fin 6) :
    11 / 48 * publishedCompensation.angularFourthBudget slot +
      publishedCompensation.angularSecondDerivativeBudget slot 2 / 2 ≤
        (compensationMinimumKh slot.val : ℝ) := by
  have hA := compensationMinimum_angularFourthBudget_le slot
  rw [show (2 : ℕ) = (2 : Fin 4).val from rfl,
    publishedCompensation_angularSecondDerivativeBudget_eq_moment]
  have h1 := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 11 / 48 by norm_num)
  have key : 11 / 48 * (((compensationMinimumAngularFourthMoment slot.val : ℝ) +
      300 * compensationMinimumAngularPowerSum slot) / 2 ^ 40) +
      (publishedCompensationAngularMoment 2 slot : ℝ) / 2 ≤
        (compensationMinimumKh slot.val : ℝ) := by
    fin_cases slot <;>
      simp [publishedCompensationAngularMoment,
        publishedCompensationAngularMomentsA11, publishedCompensationAngularMomentsA12,
        publishedCompensationAngularMomentsA13, publishedCompensationAngularMomentsA22,
        publishedCompensationAngularMomentsA23, publishedCompensationAngularMomentsA33,
        compensationMinimumKh, compensationMinimumAngularFourthMoment,
        compensationMinimumAngularPowerSum] <;> norm_num
  linarith

/-- The cell remainder of entry `slot` on the cells of block `(p, q)`. -/
def compensationMinimumCellError (p q : ℕ) (slot : Fin 6) : ℝ :=
  compensationMinimumRadialBound p q slot *
      (((32 >>> compensationMinimumField p q 0 : ℕ) : ℝ) * (Real.pi / 4096)) ^ 2 / 8 +
    compensationMinimumAngularBound p q slot *
      (((32 >>> compensationMinimumField p q 1 : ℕ) : ℝ) * (Real.pi / 4096)) ^ 2 / 8

/-- For exponents through five, shifting 32 right by `a` gives the stride `2^(5-a)`. -/
theorem compensationMinimum_stride {a : ℕ} (ha : a ≤ 5) : (32 >>> a : ℕ) = 2 ^ (5 - a) := by
  rw [Nat.shiftRight_eq_div_pow, show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.pow_div ha (by norm_num)]

/-- The fourth power of π is at most `6235/64`. -/
theorem compensationMinimum_pi_four : Real.pi ^ 4 ≤ 6235 / 64 := by
  cega

/-- Dividing the integer entry-error program by `2^73` gives the two squared-stride error
contributions with the stated binary scales. -/
theorem compensationMinimumEntryError_cast {bt bh a c kt kh : ℕ} (ha : a ≤ 5) (hc : c ≤ 5) :
    (compensationMinimumEntryError bt bh a c kt kh : ℝ) / 2 ^ 73 =
      (2 ^ (5 - a)) ^ 2 * ((4 * bt + 35) / 2 ^ 31 + 6235 * kt / 2 ^ 57) +
      (2 ^ (5 - c)) ^ 2 * ((4 * bh + 35) / 2 ^ 29 + 6235 * kh / 2 ^ 57) := by
  have e1 : (2 : ℝ) ^ (47 - 2 * a) = 2 ^ 37 * (2 ^ (5 - a)) ^ 2 := by
    rw [show 47 - 2 * a = 37 + (5 - a) * 2 by omega, pow_add, pow_mul]
  have e2 : (2 : ℝ) ^ (47 - 2 * c) = 2 ^ 37 * (2 ^ (5 - c)) ^ 2 := by
    rw [show 47 - 2 * c = 37 + (5 - c) * 2 by omega, pow_add, pow_mul]
  have e3 : (2 : ℝ) ^ (26 - 2 * a) = 2 ^ 16 * (2 ^ (5 - a)) ^ 2 := by
    rw [show 26 - 2 * a = 16 + (5 - a) * 2 by omega, pow_add, pow_mul]
  have e4 : (2 : ℝ) ^ (26 - 2 * c) = 2 ^ 16 * (2 ^ (5 - c)) ^ 2 := by
    rw [show 26 - 2 * c = 16 + (5 - c) * 2 by omega, pow_add, pow_mul]
  have hs : ∀ x n : ℕ, Nat.shiftLeft x n = x * 2 ^ n := fun x n ↦ Nat.shiftLeft_eq x n
  simp only [compensationMinimumEntryError, Nat.add_eq, Nat.mul_eq, hs, Nat.sub_eq]
  push_cast
  rw [e1, e2, e3, e4]
  ring

/-- When both stride exponents are at most five, the cell interpolation error is nonnegative and
bounded by the stored block error at scale `2^73`. -/
theorem compensationMinimum_cellError_le {p q : ℕ} (slot : Fin 6)
    (ha : compensationMinimumField p q 0 ≤ 5) (hc : compensationMinimumField p q 1 ≤ 5) :
    0 ≤ compensationMinimumCellError p q slot ∧
      compensationMinimumCellError p q slot ≤
        (compensationMinimumBlockError p q slot : ℝ) / 2 ^ 73 := by
  set a := compensationMinimumField p q 0
  set c := compensationMinimumField p q 1
  set bt := Nat.max (compensationMinimumField p q (3 + slot.val))
    (compensationMinimumField p (q + 1) (3 + slot.val))
  set bh := Nat.max (compensationMinimumField p q (9 + slot.val))
    (compensationMinimumField p (q + 1) (9 + slot.val))
  set M4 := publishedCompensation.radialDerivativeBudget slot 4
  set M22 := publishedCompensation.angularSecondDerivativeBudget slot 2
  set A4 := publishedCompensation.angularFourthBudget slot
  have hM4 : 0 ≤ M4 := publishedCompensation.radialDerivativeBudget_nonneg slot 4
  have hM22 : 0 ≤ M22 := publishedCompensation.angularSecondDerivativeBudget_nonneg slot 2
  have hA4 : 0 ≤ A4 := publishedCompensation.angularFourthBudget_nonneg slot
  have hKt := compensationMinimum_Kt slot
  have hKh := compensationMinimum_Kh slot
  have hπ := Real.pi_pos
  have hπ4 := compensationMinimum_pi_four
  -- the radial and angular parts per unit squared stride
  have hR : compensationMinimumRadialBound p q slot * (Real.pi / 4096) ^ 2 / 8 =
      (4 * bt + 35) / 2 ^ 31 + Real.pi ^ 4 / 2 ^ 51 * (11 / 12 * M4 + M22 / 8) := by
    unfold compensationMinimumRadialBound
    field_simp
    ring
  have hA : compensationMinimumAngularBound p q slot * (Real.pi / 4096) ^ 2 / 8 =
      (4 * bh + 35) / 2 ^ 29 + Real.pi ^ 4 / 2 ^ 51 * (11 / 48 * A4 + M22 / 2) := by
    unfold compensationMinimumAngularBound
    field_simp
    ring
  have hst : ((32 >>> a : ℕ) : ℝ) = 2 ^ (5 - a) := by
    rw [compensationMinimum_stride ha, Nat.cast_pow, Nat.cast_ofNat]
  have hsθ : ((32 >>> c : ℕ) : ℝ) = 2 ^ (5 - c) := by
    rw [compensationMinimum_stride hc, Nat.cast_pow, Nat.cast_ofNat]
  have hcell : compensationMinimumCellError p q slot =
      (2 ^ (5 - a)) ^ 2 * ((4 * bt + 35) / 2 ^ 31 +
        Real.pi ^ 4 / 2 ^ 51 * (11 / 12 * M4 + M22 / 8)) +
      (2 ^ (5 - c)) ^ 2 * ((4 * bh + 35) / 2 ^ 29 +
        Real.pi ^ 4 / 2 ^ 51 * (11 / 48 * A4 + M22 / 2)) := by
    rw [← hR, ← hA]
    unfold compensationMinimumCellError
    rw [hst, hsθ]
    ring
  have hE : (compensationMinimumBlockError p q slot : ℝ) / 2 ^ 73 =
      (2 ^ (5 - a)) ^ 2 * ((4 * bt + 35) / 2 ^ 31 +
        6235 * compensationMinimumKt slot.val / 2 ^ 57) +
      (2 ^ (5 - c)) ^ 2 * ((4 * bh + 35) / 2 ^ 29 +
        6235 * compensationMinimumKh slot.val / 2 ^ 57) :=
    compensationMinimumEntryError_cast ha hc
  have hK1 : Real.pi ^ 4 / 2 ^ 51 * (11 / 12 * M4 + M22 / 8) ≤
      6235 * compensationMinimumKt slot.val / 2 ^ 57 := by
    have h0 : 0 ≤ 11 / 12 * M4 + M22 / 8 := by positivity
    calc _ ≤ (6235 / 64) / 2 ^ 51 * (11 / 12 * M4 + M22 / 8) := by gcongr
      _ ≤ (6235 / 64) / 2 ^ 51 * compensationMinimumKt slot.val := by gcongr
      _ = _ := by ring
  have hK2 : Real.pi ^ 4 / 2 ^ 51 * (11 / 48 * A4 + M22 / 2) ≤
      6235 * compensationMinimumKh slot.val / 2 ^ 57 := by
    have h0 : 0 ≤ 11 / 48 * A4 + M22 / 2 := by positivity
    calc _ ≤ (6235 / 64) / 2 ^ 51 * (11 / 48 * A4 + M22 / 2) := by gcongr
      _ ≤ (6235 / 64) / 2 ^ 51 * compensationMinimumKh slot.val := by gcongr
      _ = _ := by ring
  rw [hcell, hE]
  constructor
  · positivity
  · gcongr

/-- **The budget of a block.** -/
theorem compensationMinimum_budget {p q : ℕ} (hbud : compensationMinimumBudgetCheck p q = true) :
    compensationMinimumField p q 0 ≤ 5 ∧ compensationMinimumField p q 1 ≤ 5 ∧
    (compensationMinimumField p q 0 < 5 ∨ compensationMinimumField p 0 15 = 1) ∧
    ∃ F : ℝ, 0 ≤ F ∧
      ((compensationMinimumField p q 2 : ℝ) - 2 ^ 22) / 2 ^ 24 + 3 * (35 / 2 ^ 28) + F =
        1 / 5000 ∧
      compensationMinimumCellError p q 0 ^ 2 + compensationMinimumCellError p q 3 ^ 2 +
        compensationMinimumCellError p q 5 ^ 2 + 2 * (compensationMinimumCellError p q 1 ^ 2 +
          compensationMinimumCellError p q 2 ^ 2 + compensationMinimumCellError p q 4 ^ 2) ≤
        F ^ 2 := by
  have e : compensationMinimumBudgetCheck p q =
      (Nat.ble (compensationMinimumField p q 0) 5 && Nat.ble (compensationMinimumField p q 1) 5 &&
        (Nat.blt (compensationMinimumField p q 0) 5 ||
          Nat.beq (compensationMinimumField p 0 15) 1) &&
        Nat.blt 0 (compensationMinimumMargin (compensationMinimumField p q 2)) &&
        Nat.ble (Nat.mul 25000000 (Nat.add (Nat.add
          (Nat.mul (compensationMinimumBlockError p q 0) (compensationMinimumBlockError p q 0))
          (Nat.mul (compensationMinimumBlockError p q 3) (compensationMinimumBlockError p q 3)))
          (Nat.add
            (Nat.mul (compensationMinimumBlockError p q 5) (compensationMinimumBlockError p q 5))
            (Nat.mul 2 (Nat.add (Nat.add
              (Nat.mul (compensationMinimumBlockError p q 1) (compensationMinimumBlockError p q 1))
              (Nat.mul (compensationMinimumBlockError p q 2) (compensationMinimumBlockError p q 2)))
              (Nat.mul (compensationMinimumBlockError p q 4)
                (compensationMinimumBlockError p q 4)))))))
          (Nat.mul (compensationMinimumMargin (compensationMinimumField p q 2))
            (compensationMinimumMargin (compensationMinimumField p q 2)))) := rfl
  rw [e] at hbud
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hbud
  obtain ⟨⟨⟨⟨ha, hc⟩, hodd⟩, hR⟩, hsq⟩ := hbud
  replace ha := Nat.le_of_ble_eq_true ha
  replace hc := Nat.le_of_ble_eq_true hc
  replace hR := Nat.blt_eq.mp hR
  replace hsq := Nat.le_of_ble_eq_true hsq
  replace hodd : compensationMinimumField p q 0 < 5 ∨ compensationMinimumField p 0 15 = 1 := by
    rcases hodd with h | h
    · exact Or.inl (Nat.blt_eq.mp h)
    · exact Or.inr (Nat.eq_of_beq_eq_true h)
  refine ⟨ha, hc, hodd, ?_⟩
  have hE (s : Fin 6) := compensationMinimum_cellError_le (p := p) (q := q) s ha hc
  have hsqE (s : Fin 6) : compensationMinimumCellError p q s ^ 2 ≤
      ((compensationMinimumBlockError p q s : ℝ) / 2 ^ 73) ^ 2 :=
    pow_le_pow_left₀ (hE s).1 (hE s).2 2
  have h0 := hsqE 0
  have h1 := hsqE 1
  have h2 := hsqE 2
  have h3 := hsqE 3
  have h4 := hsqE 4
  have h5 := hsqE 5
  clear hsqE hE
  generalize compensationMinimumCellError p q 0 = C0 at h0 ⊢
  generalize compensationMinimumCellError p q 1 = C1 at h1 ⊢
  generalize compensationMinimumCellError p q 2 = C2 at h2 ⊢
  generalize compensationMinimumCellError p q 3 = C3 at h3 ⊢
  generalize compensationMinimumCellError p q 4 = C4 at h4 ⊢
  generalize compensationMinimumCellError p q 5 = C5 at h5 ⊢
  generalize compensationMinimumBlockError p q 0 = E0 at h0 hsq
  generalize compensationMinimumBlockError p q 1 = E1 at h1 hsq
  generalize compensationMinimumBlockError p q 2 = E2 at h2 hsq
  generalize compensationMinimumBlockError p q 3 = E3 at h3 hsq
  generalize compensationMinimumBlockError p q 4 = E4 at h4 hsq
  generalize compensationMinimumBlockError p q 5 = E5 at h5 hsq
  generalize compensationMinimumField p q 2 = τ at hR hsq ⊢
  have hs : ∀ x n : ℕ, Nat.shiftLeft x n = x * 2 ^ n := fun x n ↦ Nat.shiftLeft_eq x n
  set R := compensationMinimumMargin τ
  have hm : R = (2 ^ 73 + 5000 * 2 ^ 71) - (5000 * (τ * 2 ^ 49) + 525000 * 2 ^ 45) := by
    have hm0 : R = Nat.sub (Nat.add (Nat.shiftLeft 1 73) (Nat.mul 5000 (Nat.shiftLeft 1 71)))
        (Nat.add (Nat.mul 5000 (Nat.shiftLeft τ 49)) (Nat.mul 525000 (Nat.shiftLeft 1 45))) := rfl
    rw [hm0, hs 1 73, hs 1 71, hs τ 49, hs 1 45, one_mul, one_mul, one_mul]
    rfl
  have hRle : 5000 * (τ * 2 ^ 49) + 525000 * 2 ^ 45 ≤ 2 ^ 73 + 5000 * 2 ^ 71 := by
    rw [hm] at hR
    exact (Nat.lt_of_sub_pos hR).le
  have hRval : (R : ℝ) = 2 ^ 73 + 5000 * 2 ^ 71 - 5000 * τ * 2 ^ 49 - 525000 * 2 ^ 45 := by
    rw [hm, Nat.cast_sub hRle]
    push_cast
    ring
  clear_value R
  refine ⟨(R : ℝ) / (5000 * 2 ^ 73), by positivity, ?_, ?_⟩
  · rw [hRval]; ring
  · have hsq' : (25000000 : ℝ) * ((E0 : ℝ) ^ 2 + (E3 : ℝ) ^ 2 + ((E5 : ℝ) ^ 2 +
        2 * ((E1 : ℝ) ^ 2 + (E2 : ℝ) ^ 2 + (E4 : ℝ) ^ 2))) ≤ (R : ℝ) ^ 2 := by
      have h' : ((25000000 * (E0 * E0 + E3 * E3 + (E5 * E5 + 2 * (E1 * E1 + E2 * E2 + E4 * E4))) :
          ℕ) : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast hsq
      push_cast at h'
      calc _ = (25000000 : ℝ) * ((E0 : ℝ) * E0 + E3 * E3 + (E5 * E5 + 2 * (E1 * E1 + E2 * E2 +
            E4 * E4))) := by ring
        _ ≤ (R : ℝ) * R := h'
        _ = _ := by ring
    have hF : ((R : ℝ) / (5000 * 2 ^ 73)) ^ 2 = (R : ℝ) ^ 2 / (25000000 * 2 ^ 146) := by ring
    rw [hF, le_div_iff₀ (by positivity)]
    rw [div_pow] at h0 h1 h2 h3 h4 h5
    have hp : (0 : ℝ) < (2 ^ 73) ^ 2 := by positivity
    rw [le_div_iff₀ hp] at h0 h1 h2 h3 h4 h5
    have e146 : ((2 : ℝ) ^ 73) ^ 2 = 2 ^ 146 := by rw [← pow_mul]
    rw [e146] at h0 h1 h2 h3 h4 h5
    linarith

/-! ### Vertices and cells -/

/-- **Vertex bound.** At every vertex of the cover of block `(p, q)` the quadratic form of the
compensation matrix is at least `-((τ - 2 ^ 22) 2 ^ (-24) + 3 · 35 / 2 ^ 28)` times `|v| ^ 2`. -/
theorem compensationMinimum_vertex_quadForm {p q k l : ℕ} (hp : p < 64) (hq : q < 64)
    (hbud : compensationMinimumBudgetCheck p q = true)
    (hk : k ≤ 2 ^ compensationMinimumField p q 0) (hl : l ≤ 2 ^ compensationMinimumField p q 1)
    (v : Fin 3 → ℝ) :
    -(((compensationMinimumField p q 2 : ℝ) - 2 ^ 22) / 2 ^ 24 + 3 * (35 / 2 ^ 28)) *
        ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * publishedCompensation.normalizedEntry s
        (((32 * p + k * (32 >>> compensationMinimumField p q 0) : ℕ) : ℝ) * (Real.pi / 4096))
        (((32 * q + l * (32 >>> compensationMinimumField p q 1) : ℕ) : ℝ) * (Real.pi / 4096)) := by
  obtain ⟨ha, hc, hodd, -⟩ := compensationMinimum_budget hbud
  set a := compensationMinimumField p q 0 with ha_def
  set c := compensationMinimumField p q 1 with hc_def
  set τ := compensationMinimumField p q 2
  have hst := compensationMinimum_stride ha
  have hsθ := compensationMinimum_stride hc
  have hkst : k * (32 >>> a) ≤ 32 := by
    rw [hst]
    calc k * 2 ^ (5 - a) ≤ 2 ^ a * 2 ^ (5 - a) := Nat.mul_le_mul_right _ hk
      _ = 32 := by rw [← pow_add, show a + (5 - a) = 5 by omega]; norm_num
  have hlst : l * (32 >>> c) ≤ 32 := by
    rw [hsθ]
    calc l * 2 ^ (5 - c) ≤ 2 ^ c * 2 ^ (5 - c) := Nat.mul_le_mul_right _ hl
      _ = 32 := by rw [← pow_add, show c + (5 - c) = 5 by omega]; norm_num
  set i := 32 * p + k * (32 >>> a) with hi_def
  set j := 32 * q + l * (32 >>> c) with hj_def
  -- the vertex tests of the node
  have hnv : compensationMinimumNodeVertexCheck p i (compensationMinimumValues 0 (i + 2))
      (compensationMinimumValues 1 (i + 2)) (compensationMinimumValues 2 (i + 2))
      (compensationMinimumValues 3 (i + 2)) (compensationMinimumValues 4 (i + 2))
      (compensationMinimumValues 5 (i + 2)) = true := by
    rcases Nat.even_or_odd (k * (32 >>> a)) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have := compensationMinimum_node_even hp (k := r) (by omega)
      rw [show 32 * p + 2 * r = i by omega] at this
      exact compensationMinimumNodeCheckAt_vertex this
    · have hodd' : (32 >>> a) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (32 >>> a) with h | h
        · exfalso
          have : (k * (32 >>> a)) % 2 = 0 := by rw [Nat.mul_mod, h]; simp
          omega
        · exact h
      have ha5 : a = 5 := by
        by_contra hne
        rw [hst] at hodd'
        have : 2 ^ (5 - a) % 2 = 0 := by
          rw [show 5 - a = (5 - a - 1) + 1 by omega, pow_succ]; simp
        omega
      have hf : compensationMinimumField p 0 15 = 1 := by
        rcases hodd with h | h
        · omega
        · exact h
      have := compensationMinimum_node_odd hp (k := r) (by omega) hf
      rw [show 32 * p + (2 * r + 1) = i by omega] at this
      exact this
  have hb := natAll_spec hnv hq
  have hmod : Nat.beq (Nat.mod (Nat.sub i (Nat.mul 32 p)) (Nat.shiftRight 32 a)) 0 = true := by
    have e : Nat.sub i (Nat.mul 32 p) = k * (32 >>> a) := by
      change i - 32 * p = _; omega
    rw [e, Nat.beq_eq]
    exact Nat.mul_mod_left _ _
  have hb' : compensationMinimumBlockCheck p q i (compensationMinimumValues 0 (i + 2))
      (compensationMinimumValues 1 (i + 2)) (compensationMinimumValues 2 (i + 2))
      (compensationMinimumValues 3 (i + 2)) (compensationMinimumValues 4 (i + 2))
      (compensationMinimumValues 5 (i + 2)) = true := hb
  unfold compensationMinimumBlockCheck at hb'
  rw [hmod, Bool.cond_true] at hb'
  have hv := natAll_spec hb' (j := l) (by
    change l < Nat.add (Nat.shiftLeft 1 c) 1
    rw [Nat.add_eq, show Nat.shiftLeft 1 c = 1 <<< c from rfl, Nat.one_shiftLeft]; omega)
  set o := Nat.add (Nat.mul 32 q) 1
  have hko : l * (32 >>> c) + o < 2051 := by simp only [o, Nat.add_eq, Nat.mul_eq]; omega
  have hslot (s : Fin 6) : signedSlot 116 (l * (32 >>> c))
      (compensationMinimumChunk o (compensationMinimumValues s (i + 2))) =
      signedSlot 116 (j + 1) (compensationMinimumValues s (i + 2)) := by
    rw [signedSlot_compensationMinimumChunk o (by omega)]
    rw [show l * (32 >>> c) + o = j + 1 by simp only [o, j, Nat.add_eq, Nat.mul_eq]; ring]
  have hbound (s : Fin 6) : 2 ^ 94 ≤ slot 116 (l * (32 >>> c))
      (compensationMinimumChunk o (compensationMinimumValues s (i + 2))) := by
    have h1 := natAbs_signedSlot_compensationMinimumValues_le s (i + 2) (κ := j + 1) (by omega)
    have e : slot 116 (l * (32 >>> c))
        (compensationMinimumChunk o (compensationMinimumValues s (i + 2))) =
        slot 116 (j + 1) (compensationMinimumValues s (i + 2)) := by
      unfold compensationMinimumChunk
      rw [slot_window (by omega),
        show l * (32 >>> c) + o = j + 1 by simp only [o, j, Nat.add_eq, Nat.mul_eq]; ring]
    rw [e]
    have hβ : slotBias 116 = 2 ^ 115 := slotBias_succ 115
    have h3 : |(slot 116 (j + 1) (compensationMinimumValues s (i + 2)) : ℤ) - slotBias 116| ≤
        2 ^ 112 := by
      rw [← signedSlot, Int.abs_eq_natAbs]; exact_mod_cast h1
    rw [abs_le, hβ] at h3
    have : (2 : ℤ) ^ 94 ≤ (slot 116 (j + 1) (compensationMinimumValues s (i + 2)) : ℤ) := by
      push_cast at h3; linarith [h3.1]
    exact_mod_cast this
  have hq6 := compensationMinimumVertexCheck_quadForm (hbound 0) (hbound 3) (hbound 5) hv v
  have hrw : ∀ s : Fin 6, (signedSlot 116 (l * (32 >>> c))
      ((![compensationMinimumChunk o (compensationMinimumValues 0 (i + 2)),
        compensationMinimumChunk o (compensationMinimumValues 1 (i + 2)),
        compensationMinimumChunk o (compensationMinimumValues 2 (i + 2)),
        compensationMinimumChunk o (compensationMinimumValues 3 (i + 2)),
        compensationMinimumChunk o (compensationMinimumValues 4 (i + 2)),
        compensationMinimumChunk o (compensationMinimumValues 5 (i + 2))] : Fin 6 → ℕ) s) : ℝ) =
      (signedSlot 116 (j + 1) (compensationMinimumValues s (i + 2)) : ℝ) := by
    -- The vector is read through a lemma for an arbitrary function: `fin_cases s <;> rfl` on the
    -- vector itself makes the kernel evaluate the certificate data, which does not end when the
    -- bodies of Mathlib's definitions are visible.
    have h6 : ∀ f : Fin 6 → ℕ, (![f 0, f 1, f 2, f 3, f 4, f 5] : Fin 6 → ℕ) = f := fun f ↦ by
      funext t; fin_cases t <;> rfl
    intro s
    rw [h6 (fun s ↦ compensationMinimumChunk o (compensationMinimumValues s (i + 2)))]
    exact congrArg (fun n : ℤ ↦ (n : ℝ)) (hslot s)
  simp only [hrw] at hq6
  -- the values approximate the entries at the vertex
  have hnode1 : compensationMinimumRadialNode (i + 2) = (i : ℝ) * (Real.pi / 4096) := by
    rw [compensationMinimumRadialNode_eq]; push_cast; ring
  have hnode2 : compensationMinimumAngularNode (j + 1) = (j : ℝ) * (Real.pi / 4096) := by
    rw [compensationMinimumAngularNode_eq]; push_cast; ring
  set Y : Fin 6 → ℝ := fun s ↦ (signedSlot 116 (j + 1) (compensationMinimumValues s (i + 2)) : ℝ)
  have he : ∀ s : Fin 6, |publishedCompensation.normalizedEntry s ((i : ℝ) * (Real.pi / 4096))
      ((j : ℝ) * (Real.pi / 4096)) - Y s / 2 ^ 96| ≤ 35 / 2 ^ 28 := by
    intro s
    have := compensationMinimumValues_approx s (i + 2) (κ := j + 1) (by omega)
    rw [hnode1, hnode2, abs_sub_comm] at this
    exact this
  have hE := CAS.Analysis.Matrix.abs_quadForm_le_of_abs_le (ε := 35 / 2 ^ 28)
    (R := symmetricMatrixFromSix fun s ↦ publishedCompensation.normalizedEntry s
      ((i : ℝ) * (Real.pi / 4096)) ((j : ℝ) * (Real.pi / 4096)) - Y s / 2 ^ 96)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> exact he _) v
  rw [quadForm_symmetricMatrixFromSix_eq_sum, abs_le] at hE
  have hT : ((Nat.shiftLeft τ 72 : ℕ) : ℝ) = τ * 2 ^ 72 := by
    rw [show Nat.shiftLeft τ 72 = τ * 2 ^ 72 from Nat.shiftLeft_eq τ 72]; push_cast; ring
  rw [hT] at hq6
  simp only [symmetricSixWeight, Fin.isValue, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fintype.card_fin, Fin.sum_univ_three] at hq6 hE ⊢
  simp only [Y] at hE hq6
  generalize (signedSlot 116 (j + 1) (compensationMinimumValues 0 (i + 2)) : ℝ) = Y0 at hE hq6
  generalize (signedSlot 116 (j + 1) (compensationMinimumValues 1 (i + 2)) : ℝ) = Y1 at hE hq6
  generalize (signedSlot 116 (j + 1) (compensationMinimumValues 2 (i + 2)) : ℝ) = Y2 at hE hq6
  generalize (signedSlot 116 (j + 1) (compensationMinimumValues 3 (i + 2)) : ℝ) = Y3 at hE hq6
  generalize (signedSlot 116 (j + 1) (compensationMinimumValues 4 (i + 2)) : ℝ) = Y4 at hE hq6
  generalize (signedSlot 116 (j + 1) (compensationMinimumValues 5 (i + 2)) : ℝ) = Y5 at hE hq6
  linarith

/-- **Block bound.** On block `(p, q)` the quadratic form of the compensation matrix is at least
`-(1 / 5000) |v| ^ 2`. -/
theorem compensationMinimum_block_quadForm_ge {p q : ℕ} (hp : p < 64) (hq : q < 64) {t θ : ℝ}
    (ht : t ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096)) ((32 * p + 32 : ℕ) * (Real.pi / 4096)))
    (hθ : θ ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096)) ((32 * q + 32 : ℕ) * (Real.pi / 4096)))
    (v : Fin 3 → ℝ) :
    -(1 / 5000) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * publishedCompensation.normalizedEntry s t θ := by
  have hbud : compensationMinimumBudgetCheck p q = true := by
    have h := compensationMinimumBudgetCheck_all ⟨64 * p + q, by omega⟩
    simp only at h
    rwa [show (64 * p + q) / 64 = p by omega, show (64 * p + q) % 64 = q by omega] at h
  obtain ⟨ha, hc, -, F, hF0, hFsum, hFrob⟩ := compensationMinimum_budget hbud
  generalize ha_def : compensationMinimumField p q 0 = a at ha
  generalize hc_def : compensationMinimumField p q 1 = c at hc
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  have hst := compensationMinimum_stride ha
  have hsθ := compensationMinimum_stride hc
  generalize hst_def : 32 >>> a = st at hst
  generalize hsθ_def : 32 >>> c = sθ at hsθ
  have hna : 2 ^ a * st = 32 := by
    rw [hst, ← pow_add, show a + (5 - a) = 5 by omega]; norm_num
  have hnc : 2 ^ c * sθ = 32 := by
    rw [hsθ, ← pow_add, show c + (5 - c) = 5 by omega]; norm_num
  have hst0 : 0 < st := by rw [hst]; positivity
  have hsθ0 : 0 < sθ := by rw [hsθ]; positivity
  obtain ⟨k, hk, htk⟩ := compensationMinimum_exists_cell (x := t) (A := ((32 * p : ℕ) : ℝ))
    (n := 2 ^ a) (m := st) hh (by positivity) hst0
    ⟨by have := ht.1; push_cast at this ⊢; linarith,
      by have := ht.2; have e : ((2 ^ a : ℕ) : ℝ) * ((st : ℕ) : ℝ) = 32 := by
           exact_mod_cast hna
         push_cast at this e ⊢; rw [e]; linarith⟩
  obtain ⟨l, hl, hθl⟩ := compensationMinimum_exists_cell (x := θ) (A := ((32 * q : ℕ) : ℝ))
    (n := 2 ^ c) (m := sθ) hh (by positivity) hsθ0
    ⟨by have := hθ.1; push_cast at this ⊢; linarith,
      by have := hθ.2; have e : ((2 ^ c : ℕ) : ℝ) * ((sθ : ℕ) : ℝ) = 32 := by
           exact_mod_cast hnc
         push_cast at this e ⊢; rw [e]; linarith⟩
  set a₀ := ((32 * p + k * st : ℕ) : ℝ) * (Real.pi / 4096)
  set b₀ := ((32 * p + (k + 1) * st : ℕ) : ℝ) * (Real.pi / 4096)
  set c₀ := ((32 * q + l * sθ : ℕ) : ℝ) * (Real.pi / 4096)
  set d₀ := ((32 * q + (l + 1) * sθ : ℕ) : ℝ) * (Real.pi / 4096)
  have htk' : t ∈ Set.Icc a₀ b₀ := by
    simp only [a₀, b₀]; push_cast
    exact ⟨by have := htk.1; push_cast at this; linarith,
      by have := htk.2; push_cast at this; linarith⟩
  have hθl' : θ ∈ Set.Icc c₀ d₀ := by
    simp only [c₀, d₀]; push_cast
    exact ⟨by have := hθl.1; push_cast at this; linarith,
      by have := hθl.2; push_cast at this; linarith⟩
  have hst' : (0 : ℝ) < st := by exact_mod_cast hst0
  have hsθ' : (0 : ℝ) < sθ := by exact_mod_cast hsθ0
  have hba : b₀ - a₀ = (st : ℝ) * (Real.pi / 4096) := by simp only [a₀, b₀]; push_cast; ring
  have hdc : d₀ - c₀ = (sθ : ℝ) * (Real.pi / 4096) := by simp only [c₀, d₀]; push_cast; ring
  have hab : a₀ < b₀ := by have := mul_pos hst' hh; linarith
  have hcd : c₀ < d₀ := by have := mul_pos hsθ' hh; linarith
  have hk1 : (k + 1) * st ≤ 32 := by rw [← hna]; exact Nat.mul_le_mul_right _ hk
  have hl1 : (l + 1) * sθ ≤ 32 := by rw [← hnc]; exact Nat.mul_le_mul_right _ hl
  -- the cell lies in the block
  have hinT : ∀ u ∈ Set.Icc a₀ b₀, u ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096))
      ((32 * p + 32 : ℕ) * (Real.pi / 4096)) := by
    intro u hu
    have e1 : ((32 * p : ℕ) : ℝ) * (Real.pi / 4096) ≤ a₀ := by
      simp only [a₀]; gcongr; omega
    have e2 : b₀ ≤ ((32 * p + 32 : ℕ) : ℝ) * (Real.pi / 4096) := by
      simp only [b₀]; gcongr
    exact ⟨e1.trans hu.1, hu.2.trans e2⟩
  have hinΘ : ∀ w ∈ Set.Icc c₀ d₀, w ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096))
      ((32 * q + 32 : ℕ) * (Real.pi / 4096)) := by
    intro w hw
    have e1 : ((32 * q : ℕ) : ℝ) * (Real.pi / 4096) ≤ c₀ := by
      simp only [c₀]; gcongr; omega
    have e2 : d₀ ≤ ((32 * q + 32 : ℕ) : ℝ) * (Real.pi / 4096) := by
      simp only [d₀]; gcongr
    exact ⟨e1.trans hw.1, hw.2.trans e2⟩
  -- cell remainders
  set E : Fin 6 → ℝ := fun s ↦ publishedCompensation.normalizedEntry s t θ -
    bilinearInterpolant (fun u w ↦ publishedCompensation.normalizedEntry s u w) a₀ b₀ c₀ d₀ t θ
  have hE : ∀ s, |E s| ≤ compensationMinimumCellError p q s := by
    intro s
    have h := publishedCompensation.abs_sub_bilinearInterpolant_le_of_bounds s hab hcd
      (Dt := compensationMinimumRadialBound p q s) (Dh := compensationMinimumAngularBound p q s)
      (fun u hu w hw ↦ compensationMinimum_radial_block hp hq s (hinT u hu) (hinΘ w hw))
      (fun u hu w hw ↦ compensationMinimum_angular_block hp hq s (hinT u hu) (hinΘ w hw))
      htk' hθl'
    rw [hba, hdc] at h
    exact h.trans_eq (by
      unfold compensationMinimumCellError
      rw [ha_def, hc_def, hst_def, hsθ_def]
      ring)
  have hE2 : ∀ s, E s ^ 2 ≤ compensationMinimumCellError p q s ^ 2 := fun s ↦
    sq_le_sq' (abs_le.mp (hE s)).1 (abs_le.mp (hE s)).2
  have hfro : ∑ a, ∑ b, symmetricMatrixFromSix E a b ^ 2 ≤ F ^ 2 := by
    rw [sum_sq_symmetricMatrixFromSix]
    linarith [hE2 0, hE2 1, hE2 2, hE2 3, hE2 4, hE2 5]
  have hrem := CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius hF0 hfro v
  rw [quadForm_symmetricMatrixFromSix_eq_sum] at hrem
  -- the interpolated form
  set T : ℝ := ((compensationMinimumField p q 2 : ℝ) - 2 ^ 22) / 2 ^ 24 + 3 * (35 / 2 ^ 28)
  have hvertex (k' l' : ℕ) (hk' : k' ≤ 2 ^ a) (hl' : l' ≤ 2 ^ c) :
      ∑ s, -symmetricSixWeight v s * publishedCompensation.normalizedEntry s
        (((32 * p + k' * st : ℕ) : ℝ) * (Real.pi / 4096))
        (((32 * q + l' * sθ : ℕ) : ℝ) * (Real.pi / 4096)) ≤ T * ∑ a, v a ^ 2 := by
    have := compensationMinimum_vertex_quadForm hp hq hbud (k := k') (l := l')
      (by rw [ha_def]; exact hk') (by rw [hc_def]; exact hl') v
    rw [ha_def, hc_def, hst_def, hsθ_def] at this
    have this' : -T * ∑ a, v a ^ 2 ≤ ∑ s, symmetricSixWeight v s *
        publishedCompensation.normalizedEntry s (((32 * p + k' * st : ℕ) : ℝ) * (Real.pi / 4096))
        (((32 * q + l' * sθ : ℕ) : ℝ) * (Real.pi / 4096)) := this
    simp only [neg_mul, sum_neg_distrib]
    linarith
  have hbil : ∑ s, -symmetricSixWeight v s * bilinearInterpolant
      (fun u w ↦ publishedCompensation.normalizedEntry s u w) a₀ b₀ c₀ d₀ t θ ≤
        T * ∑ a, v a ^ 2 := by
    rw [bilinearInterpolant_linear_combination]
    exact bilinearInterpolant_le hab hcd htk' hθl' (hvertex k l hk.le hl.le)
      (hvertex k (l + 1) hk.le hl) (hvertex (k + 1) l hk hl.le) (hvertex (k + 1) (l + 1) hk hl)
  have hsplit : ∑ s, symmetricSixWeight v s * publishedCompensation.normalizedEntry s t θ =
      -(∑ s, -symmetricSixWeight v s * bilinearInterpolant
        (fun u w ↦ publishedCompensation.normalizedEntry s u w) a₀ b₀ c₀ d₀ t θ) +
      ∑ s, symmetricSixWeight v s * E s := by
    simp only [neg_mul, sum_neg_distrib, neg_neg, ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [E]
    ring
  rw [hsplit]
  have hrem' := (abs_le.mp hrem).1
  have hTF : T * ∑ a, v a ^ 2 + F * ∑ a, v a ^ 2 = 1 / 5000 * ∑ a, v a ^ 2 := by
    rw [← add_mul, show T + F = 1 / 5000 from hFsum]
  clear_value T
  linarith

/-- **Hemisphere bound.** On `[0, π / 2] × [0, π / 2]` the quadratic form of the compensation
matrix is at least `-(1 / 5000) |v| ^ 2`. -/
theorem publishedCompensation_hemisphere_quadForm_ge {t θ : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    -(1 / 5000) * ∑ a, v a ^ 2 ≤
      ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ publishedCompensation.normalizedEntry s t θ) a b *
        v a * v b := by
  rw [quadForm_symmetricMatrixFromSix_eq_sum]
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  obtain ⟨p, hp, htp⟩ := compensationMinimum_exists_cell (x := t) (A := 0) (n := 64) (m := 32) hh
    (by norm_num) (by norm_num) ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
  obtain ⟨q, hq, hθq⟩ := compensationMinimum_exists_cell (x := θ) (A := 0) (n := 64) (m := 32) hh
    (by norm_num) (by norm_num) ⟨by have := hθ.1; linarith, by have := hθ.2; linarith⟩
  refine compensationMinimum_block_quadForm_ge hp hq ⟨?_, ?_⟩ ⟨?_, ?_⟩ v
  · have := htp.1; push_cast; linarith
  · have := htp.2; push_cast; linarith
  · have := hθq.1; push_cast; linarith
  · have := hθq.2; push_cast; linarith

/-- **Spectral bound.** On `[0, π / 2] × [0, π]` the quadratic form of the compensation matrix
is at least `-(1 / 5000) |v| ^ 2`: equatorial reflection reduces the upper polar half to the
hemisphere bound. -/
theorem publishedCompensation_spectral_quadForm_ge {t θ : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Set.Icc 0 Real.pi) (v : Fin 3 → ℝ) :
    -(1 / 5000) * ∑ a, v a ^ 2 ≤
      ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ publishedCompensation.normalizedEntry s t θ) a b *
        v a * v b := by
  by_cases hle : θ ≤ Real.pi / 2
  · exact publishedCompensation_hemisphere_quadForm_ge ht ⟨hθ.1, hle⟩ v
  · have hθ' : Real.pi - θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ.2], by linarith⟩
    have hrefl : ∀ s, publishedCompensation.normalizedEntry s t θ =
        compensationAngularReflectionSign s *
          publishedCompensation.normalizedEntry s t (Real.pi - θ) := by
      intro s
      have h := publishedCompensation.iteratedDeriv_normalizedEntry_pi_sub s 0 t (Real.pi - θ)
      simp only [iteratedDeriv_zero, sub_sub_cancel] at h
      exact h
    let w : Fin 3 → ℝ := ![v 0, -v 1, v 2]
    have h := publishedCompensation_hemisphere_quadForm_ge ht hθ' w
    rw [quadForm_symmetricMatrixFromSix_eq_sum] at h ⊢
    simp only [hrefl, compensationAngularReflectionSign, symmetricSixWeight, Fin.isValue,
      Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h ⊢
    simp [w] at h
    norm_num
    linarith

/-- **The positivity defect of the compensation.** The published compensation matrix has
smallest eigenvalue at least `-δ_Q = -1 / 5000` at every point:
`⟪Q x v, v⟫ ≥ -δ_Q |v| ^ 2`. -/
theorem publishedCompensation_quadForm_ge (x v : ℝ^3) :
    -(Nonuniqueness.Frozen.deltaQ : ℝ) * ‖v‖ ^ 2 ≤
      ⟪publishedCompensation.cartesianOperator x v, v⟫_ℝ := by
  have hδ : (Nonuniqueness.Frozen.deltaQ : ℝ) = 1 / 5000 := by
    norm_num [Nonuniqueness.Frozen.deltaQ]
  rw [hδ]
  by_cases hx : 32 ≤ ‖x‖
  · rw [publishedCompensation.cartesianOperator_eq_zero_of_le hx]
    simp only [zero_apply, inner_zero_left]
    have : 0 ≤ ‖v‖ ^ 2 := by positivity
    linarith
  · have hr : ‖x‖ ≤ 32 := (not_le.mp hx).le
    have hentry : ∀ s, publishedCompensation.sphericalEntry s ‖x‖ (polarAngle x) =
        publishedCompensation.normalizedEntry s (Real.pi / 2 * (‖x‖ / 32)) (polarAngle x) :=
      fun s ↦ publishedCompensation.sphericalEntry_eq_unitRadialEntry s hr _
    have ht : Real.pi / 2 * (‖x‖ / 32) ∈ Set.Icc 0 (Real.pi / 2) := by
      constructor
      · positivity
      · have : ‖x‖ / 32 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hr
        nlinarith [Real.pi_pos]
    have hθ : polarAngle x ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    set w := (frameBasis (polarAngle x) (azimuthalAngle x)).repr v
    have h := publishedCompensation_spectral_quadForm_ge ht hθ w
    rw [CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec,
      CAS.Analysis.Matrix.sum_sq_eq_dotProduct] at h
    unfold CompensationCoefficients.cartesianOperator
    rw [inner_matrixInFrame, ← dotProduct_frameBasis_repr_self (polarAngle x) (azimuthalAngle x) v]
    simpa only [CompensationCoefficients.sphericalMatrix, hentry] using h

end NavierStokes.SpectralProfile
