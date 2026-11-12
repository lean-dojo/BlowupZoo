/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.LocalResidual
import PDE.FDeriv.Laplacian.Cylindrical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Cartesian differential operators in cylindrical coordinates

The Cartesian operators in the right-handed cylindrical coordinates `(r, θ, z)` of Section 4.1
of the paper, with the gradient and divergence conventions of (3.11). The chart is
`(r, θ, z) ↦ (r cos θ, r sin θ, z)`, and coordinate derivatives are Fréchet derivatives of the
pulled back fields. Pulling Cartesian fields back through the chart avoids choosing a global
inverse angular coordinate. Coordinate derivatives, their calculus rules, and the scalar
Laplacian in the chart with its pullback formula come from LeanPDE.

## Main definitions

* `chart`: the cylindrical chart.
* `vectorLaplacian`, `vectorAdvection`, `vectorDivergence`, `scalarGradient`: the cylindrical
  operators.
* `cylindricalResidual`: the Navier–Stokes residual in cylindrical components.

## Main results

* `navierStokesResidual_cylindrical`: off the axis the Cartesian residual is the cylindrical
  residual.
* `divergence_cylindrical`: off the axis the Cartesian divergence is the cylindrical one.
-/

namespace NavierStokes.CylindricalResidual

noncomputable section

open ProblemStatement Filter
open PDE (laplacian)
open PDE.CoordinateSystems (cylindricalLaplacian cylindricalLaplacian_comp_cylindricalMap)
open AxisymmetricFields (projection)
open AxisymmetricResidual (pack pack_zero pack_one pack_two packDerivative
  packDerivative_apply hasFDerivAt_pack)
open scoped BigOperators ContDiff Topology
open PDE (contDiffAt_partialDeriv partialDeriv_add partialDeriv_const_smul)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cylindrical chart `(r, θ, z) ↦ (r cos θ, r sin θ, z)`. -/
noncomputable def chart (q : ℝ^3) : ℝ^3 :=
  pack (q 0 * Real.cos (q 1)) (q 0 * Real.sin (q 1)) (q 2)

/-- The projection `(a, b, c) ↦ (a, b, 0)` onto the horizontal plane. -/
noncomputable def horizontal : ℝ^3 →L[ℝ] ℝ^3 :=
  packDerivative (projection 0) (projection 1) 0

/-- Infinitesimal rotation: `(a,b,c) ↦ (-b,a,0)`. -/
noncomputable def connection : ℝ^3 →L[ℝ] ℝ^3 :=
  packDerivative (-(projection 1)) (projection 0) 0

/-- The projection `(a, b, c) ↦ (0, 0, c)` onto the vertical axis. -/
noncomputable def vertical : ℝ^3 →L[ℝ] ℝ^3 :=
  packDerivative 0 0 (projection 2)

/-- Rotation by angle `θ` about the vertical axis. -/
noncomputable def frame (θ : ℝ) : ℝ^3 →L[ℝ] ℝ^3 :=
  Real.cos θ • horizontal + Real.sin θ • connection + vertical

/-- The rotation `frame θ` in coordinates. -/
theorem frame_apply (θ : ℝ) (v : ℝ^3) :
    frame θ v = pack (Real.cos θ * v 0 - Real.sin θ * v 1)
      (Real.sin θ * v 0 + Real.cos θ * v 1) (v 2) := by
  ext i
  fin_cases i <;> simp [frame, horizontal, connection, vertical, packDerivative,
    pack, coordinateVector] <;> ring

/-- The infinitesimal rotation in coordinates. -/
theorem connection_apply (v : ℝ^3) : connection v = pack (-v 1) (v 0) 0 := by rfl

/-- Rotating by `-θ` undoes rotation by `θ`. -/
theorem frame_inverse (θ : ℝ) (v : ℝ^3) : frame (-θ) (frame θ v) = v := by
  ext i
  fin_cases i
  · simp [frame_apply, Real.cos_neg, Real.sin_neg]
    linear_combination (v 0) * Real.cos_sq_add_sin_sq θ
  · simp [frame_apply, Real.cos_neg, Real.sin_neg]
    linear_combination (v 1) * Real.cos_sq_add_sin_sq θ
  · simp [frame_apply]

/-- Rotating by `θ` undoes rotation by `-θ`. -/
theorem frame_inverse' (θ : ℝ) (v : ℝ^3) : frame θ (frame (-θ) v) = v := by
  simpa only [neg_neg] using frame_inverse (-θ) v

/-- The derivative of the cylindrical chart at `q = (r, θ, z)`. -/
noncomputable def chartJacobian (q : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  (frame (q 1)).comp (packDerivative (projection 0) (q 0 • projection 1) (projection 2))

/-- The chart derivative rotates `(v₀, r v₁, v₂)` by the angle `θ`. -/
private theorem chartJacobian_apply (q v : ℝ^3) :
    chartJacobian q v = frame (q 1) (pack (v 0) (q 0 * v 1) (v 2)) := by rfl

/-- The chart has derivative `chartJacobian q` at `q`. -/
private theorem hasFDerivAt_chart (q : ℝ^3) : HasFDerivAt chart (chartJacobian q) q := by
  have h0 := (projection 0).hasFDerivAt (x := q)
  have h1 := (projection 1).hasFDerivAt (x := q)
  have h2 := (projection 2).hasFDerivAt (x := q)
  convert! hasFDerivAt_pack (h0.mul h1.cos) (h0.mul h1.sin) h2 using 1
  ext v i
  fin_cases i <;> simp [chartJacobian_apply, frame_apply, packDerivative_apply] <;> ring

/-- The cylindrical chart is smooth. -/
theorem contDiff_chart {n : WithTop ℕ∞} : ContDiff ℝ n chart := by
  unfold chart pack
  exact ((((projection 0).contDiff.mul (projection 1).contDiff.cos).smul contDiff_const).add
    (((projection 0).contDiff.mul (projection 1).contDiff.sin).smul contDiff_const)).add
    ((projection 2).contDiff.smul contDiff_const)

/-- The chain rule for the pullback of `f` through the chart. -/
private theorem fderiv_pullback {f : ℝ^3 → E} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) (v : ℝ^3) :
    fderiv ℝ (fun y ↦ f (chart y)) q v = fderiv ℝ f (chart q) (chartJacobian q v) := by
  change (fderiv ℝ (f ∘ chart) q) _ = _
  rw [(hf.hasFDerivAt.comp q (hasFDerivAt_chart q)).fderiv]
  rfl

/-- Resolve a Cartesian vector into chart-coordinate components. -/
noncomputable def chartVector (q v : ℝ^3) : ℝ^3 :=
  let w := frame (-(q 1)) v
  pack (w 0) (w 1 / q 0) (w 2)

/-- Off the axis, `chartVector q` inverts the chart derivative. -/
private theorem chartJacobian_chartVector (q v : ℝ^3) (hr : q 0 ≠ 0) :
    chartJacobian q (chartVector q v) = v := by
  rw [chartJacobian_apply]
  have hpack : pack ((chartVector q v) 0) (q 0 * (chartVector q v) 1)
      ((chartVector q v) 2) = frame (-(q 1)) v := by
    ext i
    fin_cases i <;> simp [chartVector, hr, mul_div_cancel₀]
  rw [hpack, frame_inverse']

/-- The radial derivative of the chart is the unit radial vector. -/
private theorem partialDeriv_chart_zero (q : ℝ^3) :
    ∂[0] chart q = pack (Real.cos (q 1)) (Real.sin (q 1)) 0 := by
  simp [partialDeriv_eq_fderiv_coordinateVector, (hasFDerivAt_chart q).fderiv, chartJacobian_apply,
    frame_apply,
    coordinateVector]

/-- The angular derivative of the chart is `r` times the unit angular vector. -/
private theorem partialDeriv_chart_one (q : ℝ^3) :
    ∂[1] chart q = pack (-(q 0) * Real.sin (q 1)) (q 0 * Real.cos (q 1)) 0 := by
  simp [partialDeriv_eq_fderiv_coordinateVector, (hasFDerivAt_chart q).fderiv, chartJacobian_apply,
    frame_apply,
    coordinateVector]
  ring_nf

/-- The axial derivative of the chart is the vertical unit vector. -/
private theorem partialDeriv_chart_two (q : ℝ^3) : ∂[2] chart q = coordinateVector 2 := by
  simp [partialDeriv_eq_fderiv_coordinateVector, (hasFDerivAt_chart q).fderiv, chartJacobian_apply,
    frame_apply,
    coordinateVector, pack]

/-- The chain rule for a coordinate derivative of a pullback. -/
private theorem partialDeriv_pullback {f : ℝ^3 → E} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) (i : Fin 3) :
    ∂[i] (f ∘ chart) q = fderiv ℝ f (chart q) (∂[i] chart q) := by
  simpa only [partialDeriv_eq_fderiv_coordinateVector, Function.comp_def,
    (hasFDerivAt_chart q).fderiv] using
    fderiv_pullback hf (coordinateVector i)

/-- The rotation depends smoothly on the angle. -/
theorem contDiff_frame {n : WithTop ℕ∞} : ContDiff ℝ n frame := by
  unfold frame
  exact ((contDiff_id.cos.smul contDiff_const).add
    (contDiff_id.sin.smul contDiff_const)).add contDiff_const

/-- The derivative of `y ↦ frame (y 1)` is the infinitesimal rotation in the angle. -/
private theorem hasFDerivAt_frameField (q : ℝ^3) :
    HasFDerivAt (fun y : ℝ^3 ↦ frame (y 1))
      ((projection 1).smulRight ((frame (q 1)).comp connection)) q := by
  have h1 : HasFDerivAt (fun y : ℝ^3 ↦ y 1) (projection 1) q :=
    (projection 1).hasFDerivAt
  convert! ((h1.cos.smul_const horizontal).add (h1.sin.smul_const connection)).add_const
    vertical using 1
  ext v w i
  fin_cases i <;> simp [ frame_apply, horizontal, connection, packDerivative,
    pack, coordinateVector] <;> ring

/-- Cartesian representation of cylindrical vector components. -/
noncomputable def encode (w : ℝ^3 → ℝ^3) (q : ℝ^3) : ℝ^3 := frame (q 1) (w q)

/-- The derivative of an encoded field by the product rule for the rotation. -/
private theorem fderiv_encode {w : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hw : DifferentiableAt ℝ w q) (v : ℝ^3) :
    fderiv ℝ (encode w) q v =
      frame (q 1) (fderiv ℝ w q v + v 1 • connection (w q)) := by
  unfold encode
  rw [((hasFDerivAt_frameField q).clm_apply hw.hasFDerivAt).fderiv]
  simp [map_add, map_smul]

/-- Coordinate derivatives of an encoded field. -/
private theorem partialDeriv_encode {w : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hw : DifferentiableAt ℝ w q) (i : Fin 3) :
    ∂[i] (encode w) q = frame (q 1) (∂[i] w q + (coordinateVector i) 1 • connection (w q)) :=
  fderiv_encode hw (coordinateVector i)

/-- Second coordinate derivatives of an encoded field. -/
private theorem secondPartialDeriv_encode {w : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hw : ContDiffAt ℝ 2 w q) (i : Fin 3) :
    ∂[i] ∂[i] (encode w) q = frame (q 1)
      (∂[i] ∂[i] w q + (2 * (coordinateVector i) 1) • connection (∂[i] w q) +
        ((coordinateVector i) 1) ^ 2 • connection (connection (w q))) := by
  have hwD := hw.differentiableAt (by norm_num)
  have hDi := (contDiffAt_partialDeriv 1 hw i).differentiableAt (by norm_num)
  have hJ : DifferentiableAt ℝ (fun y ↦ connection (w y)) q :=
    connection.differentiableAt.comp q hwD
  have hJi : ∂[i] (fun y ↦ connection (w y)) q = connection (∂[i] w q) :=
    connection.partialDeriv_comp i hwD
  have hnear : (∂[i] (encode w)) =ᶠ[𝓝 q]
      encode (fun y ↦ ∂[i] w y + (coordinateVector i) 1 • connection (w y)) := by
    filter_upwards [hw.eventually (by norm_num)] with y hy
    exact partialDeriv_encode (hy.differentiableAt (by norm_num)) i
  rw [(hnear.partialDeriv i).eq_of_nhds,
    partialDeriv_encode (hDi.fun_add (hJ.fun_const_smul _)) i,
    partialDeriv_add hDi (hJ.fun_const_smul _),
    partialDeriv_const_smul _, hJi]
  congr 1
  simp only [map_add, map_smul]
  module

/-- Vector Laplacian of physical components in the moving cylindrical basis. -/
noncomputable def vectorLaplacian (w : ℝ^3 → ℝ^3) (q : ℝ^3) : ℝ^3 :=
  cylindricalLaplacian w q + (2 / (q 0) ^ 2) • connection (∂[1] w q) +
    ((q 0) ^ 2)⁻¹ • connection (connection (w q))

/-- The cylindrical scalar Laplacian of an encoded field is the rotated vector Laplacian. -/
private theorem cylindricalLaplacian_encode {w : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hw : ContDiffAt ℝ 2 w q) :
    cylindricalLaplacian (encode w) q = frame (q 1) (vectorLaplacian w q) := by
  unfold cylindricalLaplacian vectorLaplacian
  rw [secondPartialDeriv_encode hw 0, secondPartialDeriv_encode hw 1,
    secondPartialDeriv_encode hw 2, partialDeriv_encode (hw.differentiableAt (by norm_num)) 0]
  simp only [coordinateVector, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_smul,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_one, one_pow, one_smul, map_add, map_smul]
  simp only [cylindricalLaplacian, map_add, map_smul]
  module

/-- Cylindrical components of an arbitrary Cartesian vector field. -/
noncomputable def components (f : ℝ^3 → ℝ^3) (q : ℝ^3) : ℝ^3 :=
  frame (-(q 1)) (f (chart q))

/-- Encoding the cylindrical components returns the pulled back Cartesian field. -/
private theorem encode_components (f : ℝ^3 → ℝ^3) :
    encode (components f) = fun q ↦ f (chart q) := by
  funext q
  exact frame_inverse' (q 1) (f (chart q))

/-- Cylindrical components of a field differentiable at `chart q` are differentiable at `q`. -/
private theorem differentiableAt_components {f : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) : DifferentiableAt ℝ (components f) q :=
  (((contDiff_frame (n := 1)).differentiable (by norm_num) _).comp q
    (projection 1).differentiableAt.neg).clm_apply
      (hf.comp q (hasFDerivAt_chart q).differentiableAt)

/-- Cylindrical components of a `C^n` field are `C^n`. -/
private theorem contDiffAt_components {f : ℝ^3 → ℝ^3} {q : ℝ^3} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f (chart q)) : ContDiffAt ℝ n (components f) q :=
  (contDiff_frame.contDiffAt.comp q (projection 1).contDiff.contDiffAt.neg).clm_apply
    (hf.comp q contDiff_chart.contDiffAt)

/-- Off the axis, the Cartesian Laplacian is the rotated cylindrical vector Laplacian. -/
private theorem cartesianLaplacian_components {f : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hf : ContDiffAt ℝ 2 f (chart q)) (hr : q 0 ≠ 0) :
    laplacian f (chart q) = frame (q 1) (vectorLaplacian (components f) q) := by
  rw [← cylindricalLaplacian_encode (contDiffAt_components hf), encode_components]
  exact (cylindricalLaplacian_comp_cylindricalMap hf hr).symm

/-- The derivative of `f` on `pack a b c` in terms of coordinate derivatives. -/
private theorem fderiv_pack (f : ℝ^3 → E) (q : ℝ^3) (a b c : ℝ) :
    fderiv ℝ f q (pack a b c) =
      a • ∂[0] f q + b • ∂[1] f q + c • ∂[2] f q := by
  simp [pack, partialDeriv_eq_fderiv_coordinateVector]

/-- Cartesian directional differentiation, resolved in the cylindrical frame. -/
theorem cartesianDerivative_components {f : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) (b : ℝ^3) :
    frame (-(q 1)) (fderiv ℝ f (chart q) (frame (q 1) b)) =
      b 0 • ∂[0] (components f) q +
        (b 1 / q 0) • (∂[1] (components f) q + connection (components f q)) +
        b 2 • ∂[2] (components f) q := by
  rw [← chartJacobian_chartVector q (frame (q 1) b) hr, ← fderiv_pullback hf,
    ← encode_components,
    fderiv_encode (differentiableAt_components hf), frame_inverse]
  simp only [chartVector, frame_inverse, fderiv_pack, pack_one]
  module

/-- The cylindrical advection `(w · ∇) w`, including the rotation terms from the angular derivative.
-/
noncomputable def vectorAdvection (w : ℝ^3 → ℝ^3) (q : ℝ^3) : ℝ^3 :=
  w q 0 • ∂[0] w q + (w q 1 / q 0) • (∂[1] w q + connection (w q)) + w q 2 • ∂[2] w q

/-- Off the axis, the Cartesian advection is the rotated cylindrical advection. -/
private theorem cartesianAdvection_components {f : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) :
    fderiv ℝ f (chart q) (f (chart q)) =
      frame (q 1) (vectorAdvection (components f) q) := by
  have h := cartesianDerivative_components hf hr (components f q)
  have hrec : frame (q 1) (components f q) = f (chart q) := frame_inverse' _ _
  rw [hrec] at h
  unfold vectorAdvection
  rw [← h, frame_inverse']

/-- The Cartesian divergence. -/
noncomputable def euclideanDivergence (f : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ f x (coordinateVector i)) i

/-- The cylindrical divergence `∂_r w_r + w_r / r + r⁻¹ ∂_θ w_θ + ∂_z w_z` of (3.11). -/
noncomputable def vectorDivergence (w : ℝ^3 → ℝ^3) (q : ℝ^3) : ℝ :=
  (∂[0] w q) 0 + w q 0 / q 0 + (∂[1] w q) 1 / q 0 + (∂[2] w q) 2

/-- The trace of a linear map is invariant under rotation about the vertical axis. -/
private theorem trace_rotation (A : ℝ^3 →L[ℝ] ℝ^3) (θ : ℝ) :
    (∑ i : Fin 3, (A (coordinateVector i)) i) =
      ∑ i : Fin 3, (frame (-θ) (A (frame θ (coordinateVector i)))) i := by
  simp [Fin.sum_univ_three, frame_apply, pack, coordinateVector]
  linear_combination -((A (EuclideanSpace.single 0 1)) 0 +
    (A (EuclideanSpace.single 1 1)) 1) * Real.cos_sq_add_sin_sq θ

/-- Off the axis, the Cartesian divergence is the cylindrical divergence. -/
private theorem cartesianDivergence_components {f : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) :
    euclideanDivergence f (chart q) = vectorDivergence (components f) q := by
  unfold euclideanDivergence
  rw [trace_rotation _ (q 1)]
  simp_rw [cartesianDerivative_components hf hr]
  simp [Fin.sum_univ_three, vectorDivergence, coordinateVector, connection_apply]
  ring

/-- The Cartesian gradient. -/
noncomputable def euclideanGradient (f : ℝ^3 → ℝ) (x : ℝ^3) : ℝ^3 :=
  ∑ i : Fin 3, ∂[i] f x • coordinateVector i

/-- The cylindrical gradient `(∂_r f, r⁻¹ ∂_θ f, ∂_z f)` of (3.11). -/
noncomputable def scalarGradient (f : ℝ^3 → ℝ) (q : ℝ^3) : ℝ^3 :=
  pack (∂[0] f q) (∂[1] f q / q 0) (∂[2] f q)

/-- Off the axis, the Cartesian gradient is the rotated cylindrical gradient. -/
private theorem cartesianGradient_pullback {f : ℝ^3 → ℝ} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) :
    euclideanGradient f (chart q) = frame (q 1) (scalarGradient (f ∘ chart) q) := by
  unfold scalarGradient
  rw [partialDeriv_pullback hf 0, partialDeriv_pullback hf 1, partialDeriv_pullback hf 2]
  rw [partialDeriv_chart_zero, partialDeriv_chart_one, partialDeriv_chart_two]
  ext i
  fin_cases i
  · simp [euclideanGradient, Fin.sum_univ_three, frame_apply, pack,
    partialDeriv_eq_fderiv_coordinateVector, coordinateVector]
    field_simp [hr]
    linear_combination -(fderiv ℝ f (chart q) (EuclideanSpace.single 0 1)) *
      Real.cos_sq_add_sin_sq (q 1)
  · simp [euclideanGradient, Fin.sum_univ_three, frame_apply, pack,
    partialDeriv_eq_fderiv_coordinateVector, coordinateVector]
    field_simp [hr]
    linear_combination -(fderiv ℝ f (chart q) (EuclideanSpace.single 1 1)) *
      Real.cos_sq_add_sin_sq (q 1)
  · simp [euclideanGradient, Fin.sum_univ_three, frame_apply,
      pack, partialDeriv_eq_fderiv_coordinateVector, coordinateVector]

/-- Pullback of a time-dependent velocity into the moving cylindrical frame. -/
noncomputable def velocityComponents (u : VelocityField) : VelocityField :=
  fun tq ↦ components (fun x ↦ u (tq.1, x)) tq.2

/-- The pressure pulled back through the chart. -/
noncomputable def pressurePullback (p : PressureField) : PressureField :=
  fun tq ↦ p (tq.1, chart tq.2)

/-- The Navier-Stokes residual at viscosity one written in cylindrical components. -/
noncomputable def cylindricalResidual (w : VelocityField) (p : PressureField)
    (t : ℝ) (q : ℝ^3) : ℝ^3 :=
  temporalDerivative w t q + vectorAdvection (fun y ↦ w (t, y)) q -
    vectorLaplacian (fun y ↦ w (t, y)) q + scalarGradient (fun y ↦ p (t, y)) q

/-- The time derivative commutes with taking cylindrical components. -/
private theorem temporalDerivative_components {u : VelocityField} {t : ℝ} {q : ℝ^3}
    (ht : DifferentiableAt ℝ (fun s ↦ u (s, chart q)) t) :
    temporalDerivative (velocityComponents u) t q =
      frame (-(q 1)) (temporalDerivative u t (chart q)) := by
  unfold temporalDerivative velocityComponents components
  change (fderiv ℝ ((frame (-(q 1))) ∘ (fun s ↦ u (s, chart q))) t) 1 = _
  rw [((frame (-(q 1))).hasFDerivAt.comp t ht.hasFDerivAt).fderiv]
  rfl

/-- Off the axis, the Cartesian Navier-Stokes residual of a locally `C²` velocity is the rotated
cylindrical residual. -/
theorem navierStokesResidual_cylindrical
    {u : VelocityField} {p : PressureField} {t : ℝ} {q : ℝ^3}
    (hu₂ : ContDiffAt ℝ 2 u (t, chart q))
    (hp₁ : DifferentiableAt ℝ p (t, chart q)) (hr : 0 < q 0) :
    navierStokesResidual u p t (chart q) =
      frame (q 1) (cylindricalResidual (velocityComponents u) (pressurePullback p) t q) := by
  have hu : ContDiffAt ℝ 2 (fun x ↦ u (t, x)) (chart q) :=
    hu₂.comp (chart q) (contDiffAt_const.prodMk contDiffAt_id)
  have ht : DifferentiableAt ℝ (fun s ↦ u (s, chart q)) t :=
    (hu₂.differentiableAt (by norm_num)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hp : DifferentiableAt ℝ (fun x ↦ p (t, x)) (chart q) :=
    hp₁.comp (chart q) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hr' : q 0 ≠ 0 := ne_of_gt hr
  have huD := hu.differentiableAt (by norm_num)
  have ht' : temporalDerivative u t (chart q) =
      frame (q 1) (temporalDerivative (velocityComponents u) t q) := by
    rw [temporalDerivative_components ht, frame_inverse']
  change temporalDerivative u t (chart q) +
    fderiv ℝ (fun x ↦ u (t, x)) (chart q) (u (t, chart q)) -
    laplacian (fun x ↦ u (t, x)) (chart q) +
    euclideanGradient (fun x ↦ p (t, x)) (chart q) = _
  rw [ht', cartesianAdvection_components huD hr', cartesianLaplacian_components hu hr',
    cartesianGradient_pullback hp hr']
  simp only [cylindricalResidual, velocityComponents, pressurePullback, map_add, map_sub]
  rfl

/-- Off the axis, the Cartesian divergence equals the cylindrical divergence of the components. -/
theorem divergence_cylindrical {u : VelocityField} {t : ℝ} {q : ℝ^3}
    (hu : DifferentiableAt ℝ (fun x ↦ u (t, x)) (chart q)) (hr : 0 < q 0) :
    spatialDivergence u t (chart q) =
      vectorDivergence (fun y ↦ velocityComponents u (t, y)) q :=
  cartesianDivergence_components hu (ne_of_gt hr)

/-- Functions that agree near `q` have the same cylindrical scalar Laplacian at `q`. -/
private theorem cylindricalLaplacian_congr {f g : ℝ^3 → E} {q : ℝ^3}
    (h : f =ᶠ[𝓝 q] g) : cylindricalLaplacian f q = cylindricalLaplacian g q := by
  simp only [cylindricalLaplacian, ((h.partialDeriv 0).partialDeriv 0).eq_of_nhds,
    (h.partialDeriv 0).eq_of_nhds, ((h.partialDeriv 1).partialDeriv 1).eq_of_nhds,
    ((h.partialDeriv 2).partialDeriv 2).eq_of_nhds]

/-- Every cylindrical operator depends only on the local germ of its fields. -/
private theorem cylindricalResidual_congr {u v : VelocityField} {p P : PressureField}
    {t : ℝ} {q : ℝ^3} (hu : u =ᶠ[𝓝 (t, q)] v) (hp : p =ᶠ[𝓝 (t, q)] P) :
    cylindricalResidual u p t q = cylindricalResidual v P t q := by
  have hs : (fun y ↦ u (t, y)) =ᶠ[𝓝 q] (fun y ↦ v (t, y)) :=
    hu.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have ht : (fun s ↦ u (s, q)) =ᶠ[𝓝 t] (fun s ↦ v (s, q)) :=
    hu.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hps : (fun y ↦ p (t, y)) =ᶠ[𝓝 q] (fun y ↦ P (t, y)) :=
    hp.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  unfold cylindricalResidual temporalDerivative vectorAdvection vectorLaplacian scalarGradient
  rw [ht.fderiv_eq]
  dsimp only
  rw [hs.eq_of_nhds]
  simp only [(hs.partialDeriv 0).eq_of_nhds, (hs.partialDeriv 1).eq_of_nhds,
    (hs.partialDeriv 2).eq_of_nhds, (hps.partialDeriv 0).eq_of_nhds,
    (hps.partialDeriv 1).eq_of_nhds, (hps.partialDeriv 2).eq_of_nhds, cylindricalLaplacian_congr hs]

/-- Apply the coordinate law to an arbitrary locally specified cylindrical ansatz.
The velocity premise is an equality of values on a neighborhood, not an assumed
identity between derivatives or differential operators. -/
theorem navierStokesResidual_of_representation
    {u w : VelocityField} {p P : PressureField} {t : ℝ} {q : ℝ^3}
    (hu : ContDiffAt ℝ 2 u (t, chart q))
    (hp : DifferentiableAt ℝ p (t, chart q)) (hr : 0 < q 0)
    (hw : (fun tq : SpaceTime ↦ u (tq.1, chart tq.2)) =ᶠ[𝓝 (t, q)]
      (fun tq ↦ frame (tq.2 1) (w tq)))
    (hP : pressurePullback p =ᶠ[𝓝 (t, q)] P) :
    navierStokesResidual u p t (chart q) = frame (q 1) (cylindricalResidual w P t q) := by
  have hc : velocityComponents u =ᶠ[𝓝 (t, q)] w := by
    filter_upwards [hw] with tq hq
    change frame (-(tq.2 1)) (u (tq.1, chart tq.2)) = w tq
    rw [hq, frame_inverse]
  rw [navierStokesResidual_cylindrical hu hp hr, cylindricalResidual_congr hc hP]

/-- The vector-valued scalar Laplacian has the expected scalar components. -/
theorem cylindricalLaplacian_component {w : ℝ^3 → ℝ^3} {q : ℝ^3}
    (hw : ContDiffAt ℝ 2 w q) (j : Fin 3) :
    cylindricalLaplacian (fun y ↦ w y j) q = cylindricalLaplacian w q j := by
  have h1 (i : Fin 3) : ∂[i] (fun y ↦ projection j (w y)) q = projection j (∂[i] w q) :=
    (projection j).partialDeriv_comp i (hw.differentiableAt (by norm_num))
  have h2 (i : Fin 3) :
      ∂[i] ∂[i] (fun y ↦ projection j (w y)) q = projection j (∂[i] ∂[i] w q) :=
    (projection j).secondPartialDeriv_comp i i hw
  change cylindricalLaplacian (fun y ↦ projection j (w y)) q =
    projection j (cylindricalLaplacian w q)
  simp only [cylindricalLaplacian, h1, h2, map_add, map_smul]

end

end NavierStokes.CylindricalResidual
