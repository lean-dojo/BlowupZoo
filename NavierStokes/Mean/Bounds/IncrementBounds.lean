/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Coordinates.Angular
import NavierStokes.Mean.Local.Coefficient
import NavierStokes.Mean.Pressure.Stream
import NavierStokes.Mean.Bounds.MomentBounds

/-!
# Changes of the integrated mean equations under a mean increment

The mean corrections of Section 8 add an increment `h` to the accumulated mean `m` over a base flow
`b`. The integrated angular and axial momentum residuals and the radial pressure source of
Section 8.1 are written in terms of graph derivatives on a strip, and their change when `m` becomes
`m + h` is computed. The wave covariance and the virtual flux cancel in the difference.

Under `IncrementBounds` of order `H ≥ 9/10`, every term of the change except the fast time
derivative gains the defect exponent. For the radial source the leading centrifugal term
`leadingRadial` is also excluded. The last sections estimate the reconstructed mean pressure of
Section 8.3.

## Main definitions

* `Triple`, `Operators`: mean fields and the data of the graph derivatives.
* `thetaResidual`, `axialResidual`, `gr`: the integrated residuals and the radial pressure source.
* `leadingRadial`, `radialRemainder`, `thetaRemainder`, `axialRemainder`: the parts of the changes.
* `BaseBounds`, `CumulativeBounds`, `IncrementBounds`: the classes of the base, the accumulated
  mean and the increment.

## Main results

* `thetaResidual_change`, `axialResidual_change`: the exact change identities.
* `gr_change_sub_leading_mem_of_support`, `gr_change_mem`: classes of the radial source change,
  which is the leading term `leadingRadial` plus non-leading terms that gain the defect exponent.
* `thetaResidual_change_slow_mem`, `axialResidual_change_slow_mem`: for fast-independent
  increments the residual changes have exponent `H + 1 - 2κ`.
* `meanPressure_sub`: the reconstructed mean pressure is linear in the radial source.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.8 and the proof of Proposition 9.6, Steps 3 and 4: the changes of the rows (8.3)
  under a mean increment.
-/

noncomputable section

namespace NavierStokes.MeanIncrementBounds

open Set Filter WeightedClasses
open scoped ContDiff Topology

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A band-indexed scalar field `n ↦ f n`, one function on `D` for each band `n`. -/
abbrev Field (D : Type) := ℕ → D → ℝ

/-- A mean field with radial, angular and axial components. -/
structure Triple (D : Type) where
  /-- The radial component. -/
  radial : Field D
  /-- The angular component. -/
  angular : Field D
  /-- The axial component. -/
  axial : Field D

/-- Componentwise hypotheses for a mean field. Radial estimates often carry one more
power of the scale, so the three predicates may differ. Smoothness and support
use the same predicate on each component. -/
structure Triple.Properties {D : Type} (b : Triple D)
    (Pr Pθ Pz : Field D → Prop) : Prop where
  /-- The radial component satisfies the chosen radial predicate. -/
  radial : Pr b.radial
  /-- The angular component satisfies the chosen angular predicate. -/
  angular : Pθ b.angular
  /-- The axial component satisfies the chosen axial predicate. -/
  axial : Pz b.axial

/-- The mean field after adding the increment `h` to `m`, componentwise. -/
noncomputable def updated (m h : Triple D) : Triple D :=
  ⟨m.radial + h.radial, m.angular + h.angular, m.axial + h.axial⟩

/-- The data defining the differential operators of the integrated mean equations: the
band scale `ε n`, the radial frequency and fast-time coefficient of each band, the
radius and radial profile functions, and the directions `eR, eZ, eT, vR, vT` of the
radial, axial, slow-time and fast derivatives. -/
structure Operators (D : Type) where
  /-- The band scale `ε n`. -/
  epsilon : ℕ → ℝ
  /-- The radial frequency `λ n` of each band. -/
  radialFrequency : ℕ → ℝ
  /-- The fast-time coefficient `c n` of each band. -/
  fastCoefficient : ℕ → ℝ
  /-- The radius function `r`. -/
  radius : D → ℝ
  /-- The radial profile `a` multiplying the fast radial direction. -/
  radialProfile : D → ℝ
  /-- The slow radial direction. -/
  eR : D
  /-- The axial direction. -/
  eZ : D
  /-- The slow time direction. -/
  eT : D
  /-- The fast radial direction. -/
  vR : D
  /-- The fast time direction. -/
  vT : D

namespace Operators

/-- The multiplier `1 / r`. -/
noncomputable def invRadius (o : Operators D) : Field D := fun _ x ↦ (o.radius x)⁻¹

/-- The radial graph derivative `∂_{eR} f + λ_n a ∂_{vR} f`, with `λ_n` the radial
frequency and `a` the radial profile. -/
noncomputable def dr (o : Operators D) (f : Field D) : Field D :=
  graphDerivative o.radialFrequency o.radialProfile o.eR o.vR f

/-- The scaled axial derivative `ε ∂_{eZ} f`. -/
noncomputable def dz (o : Operators D) (f : Field D) : Field D :=
  fun n x ↦ o.epsilon n * fderiv ℝ (f n) x o.eZ

/-- The slow time derivative `-ε ∂_{eT} f`. -/
noncomputable def slowTime (o : Operators D) (f : Field D) : Field D :=
  fun n x ↦ -(o.epsilon n * fderiv ℝ (f n) x o.eT)

/-- The fast time derivative `c_n ∂_{vT} f`, with the band coefficient `c_n`. -/
noncomputable def fastTime (o : Operators D) (f : Field D) : Field D :=
  fun n x ↦ o.fastCoefficient n * fderiv ℝ (f n) x o.vT

/-- The full time derivative: slow part plus fast part. -/
noncomputable def time (o : Operators D) (f : Field D) : Field D :=
  o.slowTime f + o.fastTime f

/-- The cylindrical radial divergence `∂_r f + c f / r`, with `c = 1` for a radial flux
and `c = 2` for the angular momentum flux. -/
noncomputable def radialDiv (o : Operators D) (c : ℝ) (f : Field D) : Field D :=
  o.dr f + c • (o.invRadius * f)

/-- The viscous operator `ε (dr (dr f) + dr f / r + dz (dz f) - c f / r²)`. The connection
parameter `c` is one for the radial and angular components and zero for the axial one. -/
noncomputable def viscosity (o : Operators D) (c : ℝ) (f : Field D) : Field D :=
  fun n x ↦ o.epsilon n *
    (o.dr (o.dr f) n x + o.invRadius n x * o.dr f n x +
      o.dz (o.dz f) n x - c * (o.invRadius n x * (o.invRadius n x * f n x)))

end Operators

/-- Every band of `f` is smooth on `U`. -/
def SmoothOn (U : Set D) (f : Field D) : Prop := ∀ n, ContDiffOn ℝ ∞ (f n) U
/-- `f` and `g` agree on `U` in every band. -/
def Agree (U : Set D) (f g : Field D) : Prop := ∀ n, EqOn (f n) (g n) U

namespace SmoothOn
variable {U : Set D} {f g : Field D}

/-- Sums of smooth fields are smooth. -/
theorem add (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (f + g) :=
  fun n ↦ (hf n).add (hg n)

/-- Products of smooth fields are smooth. -/
theorem mul (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (f * g) :=
  fun n ↦ (hf n).mul (hg n)

/-- Negation preserves smoothness. -/
theorem neg (hf : SmoothOn U f) : SmoothOn U (-f) := fun n ↦ (hf n).neg

/-- Differences of smooth fields are smooth. -/
theorem sub (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (f - g) :=
  hf.add hg.neg

/-- Scalar multiples of smooth fields are smooth. -/
theorem smul (hf : SmoothOn U f) (c : ℝ) : SmoothOn U (c • f) :=
  fun n ↦ (hf n).const_smul c

/-- Directional derivatives of a smooth field on an open set are smooth. -/
theorem directional (hf : SmoothOn U f) (hU : IsOpen U) (v : D) :
    SmoothOn U (fun n x ↦ fderiv ℝ (f n) x v) := by
  intro n
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hf n)).2.clm_apply contDiffOn_const

/-- A field smooth on an open set is smooth at each of its points. -/
theorem at_point (hf : SmoothOn U f) (hU : IsOpen U) (n : ℕ) {x : D} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (f n) x := (hf n).contDiffAt (hU.mem_nhds hx)

/-- The axial derivative preserves smoothness. -/
theorem dz (hf : SmoothOn U f) (hU : IsOpen U) (o : Operators D) :
    SmoothOn U (o.dz f) := fun n ↦ ((hf.directional hU o.eZ) n).const_smul (o.epsilon n)

end SmoothOn

/-- Fields agreeing on an open set have the same derivative there. -/
private theorem agree_fderiv {U : Set D} (hU : IsOpen U) {f g : Field D} (h : Agree U f g)
    (n : ℕ) {x : D} (hx : x ∈ U) : fderiv ℝ (f n) x = fderiv ℝ (g n) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact h n hy

/-- Class membership depends only on the values on the strip domain. -/
theorem class_congr {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ} {f g : Field D}
    (hf : MemClass s w α f) (h : Agree s.domain g f) : MemClass s w α g :=
  hf.congr fun n ↦ (h n).symm

namespace Operators

/-- `dr` is additive on smooth fields. -/
private theorem dr_add {U : Set D} (hU : IsOpen U) (o : Operators D)
    {f g : Field D} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.dr (f + g)) (o.dr f + o.dr g) := by
  intro n x hx
  have hd := fderiv_fun_add ((hf.at_point hU n hx).differentiableAt (by simp))
    ((hg.at_point hU n hx).differentiableAt (by simp))
  change fderiv ℝ (f n + g n) x = _ at hd
  simp only [dr, graphDerivative, Pi.add_apply, hd, _root_.add_apply,
    smul_eq_mul]
  ring

/-- `dz` is additive on smooth fields. -/
theorem dz_add {U : Set D} (hU : IsOpen U) (o : Operators D)
    {f g : Field D} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.dz (f + g)) (o.dz f + o.dz g) := by
  intro n x hx
  have hd := fderiv_fun_add ((hf.at_point hU n hx).differentiableAt (by simp))
    ((hg.at_point hU n hx).differentiableAt (by simp))
  change fderiv ℝ (f n + g n) x = _ at hd
  simp only [dz, Pi.add_apply, hd, _root_.add_apply]
  ring

/-- The time derivative is additive on smooth fields. -/
private theorem time_add {U : Set D} (hU : IsOpen U) (o : Operators D)
    {f g : Field D} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.time (f + g)) (o.time f + o.time g) := by
  intro n x hx
  have hd := fderiv_fun_add ((hf.at_point hU n hx).differentiableAt (by simp))
    ((hg.at_point hU n hx).differentiableAt (by simp))
  change fderiv ℝ (f n + g n) x = _ at hd
  simp only [time, slowTime, fastTime, Pi.add_apply, hd, _root_.add_apply]
  ring

/-- The radial divergence is additive on smooth fields. -/
theorem radialDiv_add {U : Set D} (hU : IsOpen U) (o : Operators D) (c : ℝ)
    {f g : Field D} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.radialDiv c (f + g)) (o.radialDiv c f + o.radialDiv c g) := by
  intro n x hx
  simp only [radialDiv, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    o.dr_add hU hf hg n hx]
  ring

/-- The viscous operator is additive on smooth fields. -/
private theorem viscosity_add {U : Set D} (hU : IsOpen U) (o : Operators D)
    (ha : ContDiffOn ℝ ∞ o.radialProfile U) (c : ℝ)
    {f g : Field D} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.viscosity c (f + g)) (o.viscosity c f + o.viscosity c g) := by
  have hd {f : Field D} (hf : SmoothOn U f) : SmoothOn U (o.dr f) := fun n ↦
    ((hf.directional hU o.eR) n).add
      ((ha.mul ((hf.directional hU o.vR) n)).const_smul (o.radialFrequency n))
  have hcr {F G : Field D} (h : Agree U F G) : Agree U (o.dr F) (o.dr G) := fun n x hx ↦ by
    simp only [dr, graphDerivative, agree_fderiv hU h n hx]
  have hcz {F G : Field D} (h : Agree U F G) : Agree U (o.dz F) (o.dz G) := fun n x hx ↦ by
    simp only [dz, agree_fderiv hU h n hx]
  intro n x hx
  have hrr := hcr (o.dr_add hU hf hg) n hx
  rw [o.dr_add hU (hd hf) (hd hg) n hx] at hrr
  have hzz := hcz (o.dz_add hU hf hg) n hx
  rw [o.dz_add hU (hf.dz hU o) (hg.dz hU o) n hx] at hzz
  simp only [viscosity, Pi.add_apply, hrr, hzz, o.dr_add hU hf hg n hx]
  ring

end Operators

/-- Bounds on the operator data over a strip: `ε` is the strip scale, the radial profile
and `1/r` are unweighted of exponent `0`, the radial frequency grows at most like
`ε^{-κ}`, the fast coefficient is bounded, and the strip weight `ζ` is at most one. -/
structure OperatorBounds (s : StripData D) (o : Operators D) (κ : ℝ) : Prop where
  /-- The operator band scale agrees with the strip scale. -/
  epsilon_eq : o.epsilon = s.epsilon
  /-- The radial operator profile belongs to the unweighted class of order zero. -/
  radialProfile : UnweightedClass s 0 (fun _ ↦ o.radialProfile)
  /-- The reciprocal radius belongs to the unweighted class of order zero. -/
  invRadius : UnweightedClass s 0 o.invRadius
  /-- The radial frequencies obey the band bound with exponent `-κ`. -/
  radialFrequency : BandBound s (-κ) o.radialFrequency
  /-- The fast-time coefficients obey the band bound of order zero. -/
  fastCoefficient : BandBound s 0 o.fastCoefficient
  /-- The radial derivative loss exponent is nonnegative. -/
  kappa_nonneg : 0 ≤ κ
  /-- The radial mean weight is at most one on the strip domain. -/
  weight_le_one : ∀ x ∈ s.domain, s.zeta x ≤ 1

namespace Class

/-- Negation preserves the mean class. -/
theorem neg {s : StripData D} {α : ℝ} {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (-f) := by
  have h := hf.map (-ContinuousLinearMap.id ℝ ℝ)
  simp only [_root_.neg_apply, ContinuousLinearMap.id_apply] at h
  exact h

/-- Differences stay in the mean class. -/
theorem sub {s : StripData D} {α : ℝ} {f g : Field D}
    (hf : MeanClass s α f) (hg : MeanClass s α g) : MeanClass s α (f - g) := by
  have h := hf.add (neg hg)
  simp only [sub_eq_add_neg] at h ⊢
  exact h

/-- Scalar multiples stay in the mean class. -/
theorem smul {s : StripData D} {α : ℝ} {f : Field D} (hf : MeanClass s α f) (c : ℝ) :
    MeanClass s α (c • f) := by
  have h := hf.map (c • ContinuousLinearMap.id ℝ ℝ)
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply] at h
  exact h

/-- The product of fields of classes `α` and `β` has class `α + β` (using `ζ ≤ 1`). -/
theorem product {s : StripData D} {α β : ℝ} {f g : Field D}
    (hf : MeanClass s α f) (hg : MeanClass s β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) : MeanClass s (α + β) (f * g) := by
  exact hf.bilinear hg hζ (ContinuousLinearMap.lsmul ℝ ℝ)

/-- An unweighted coefficient of exponent `α` times a field of class `β` has class `α + β`. -/
theorem coefficient_mul {s : StripData D} {α β : ℝ} {f g : Field D}
    (hf : UnweightedClass s α f) (hg : MeanClass s β g) :
    MeanClass s (α + β) (f * g) := by
  have h := hf.mul hg
  simp only [one_mul] at h
  exact h

/-- A field of class `α` times an unweighted coefficient of exponent `β` has class `α + β`. -/
theorem mul_coefficient {s : StripData D} {α β : ℝ} {f g : Field D}
    (hf : MeanClass s α f) (hg : UnweightedClass s β g) :
    MeanClass s (α + β) (f * g) := by
  have h := hf.mul hg
  simp only [mul_one] at h
  exact h

end Class

namespace OperatorBounds
variable {s : StripData D} {o : Operators D} {κ α : ℝ}

/-- The band scale `ε` is a band bound of exponent `1`. -/
theorem epsilon (ho : OperatorBounds s o κ) : BandBound s 1 o.epsilon := by
  rw [ho.epsilon_eq]
  simpa only [Real.rpow_one] using bandBound_rpow s 1

/-- The radial derivative costs `κ` in the exponent. -/
theorem dr (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s (α - κ) (o.dr f) :=
  hf.graphDerivative ho.radialProfile ho.radialFrequency ho.kappa_nonneg o.eR o.vR

/-- The scaled axial derivative gains one power of `ε`. -/
theorem dz (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s (α + 1) (o.dz f) := by
  have h := (hf.directional o.eZ).band_smul ho.epsilon
  simp only [smul_eq_mul] at h
  exact h

/-- The slow time derivative gains one power of `ε`. -/
theorem slowTime (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s (α + 1) (o.slowTime f) := by
  have h := Class.neg ((hf.directional o.eT).band_smul ho.epsilon)
  simp only [smul_eq_mul] at h
  exact h

/-- The fast time derivative keeps the exponent. -/
theorem fastTime (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (o.fastTime f) := by
  have h := (hf.directional o.vT).band_smul ho.fastCoefficient
  simp only [smul_eq_mul, add_zero] at h
  exact h

/-- The full time derivative keeps the exponent. -/
theorem time (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (o.time f) :=
  ((ho.slowTime hf).mono_exponent (by linarith)).add (ho.fastTime hf)

/-- Multiplication by `1/r` keeps the exponent. -/
theorem inv_mul (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (o.invRadius * f) := by
  simpa only [zero_add] using Class.coefficient_mul ho.invRadius hf

/-- The radial divergence costs `κ` in the exponent. -/
theorem radialDiv (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) (c : ℝ) :
    MeanClass s (α - κ) (o.radialDiv c f) :=
  (ho.dr hf).add ((Class.smul (ho.inv_mul hf) c).mono_exponent
    (sub_le_self α ho.kappa_nonneg))

/-- The viscous term `ε (dr (dr f) + dr f / r + dz (dz f) - c f / r²)` has exponent
`α + 1 - 2κ`. -/
theorem viscosity (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) (c : ℝ) :
    MeanClass s (α + 1 - 2 * κ) (o.viscosity c f) := by
  have hrr : MeanClass s (α - 2 * κ) (o.dr (o.dr f)) := by
    convert! ho.dr (ho.dr hf) using 1
    ring
  have hr : MeanClass s (α - 2 * κ) (o.invRadius * o.dr f) :=
    (ho.inv_mul (ho.dr hf)).mono_exponent (by linarith [ho.kappa_nonneg])
  have hzz : MeanClass s (α - 2 * κ) (o.dz (o.dz f)) :=
    (ho.dz (ho.dz hf)).mono_exponent (by linarith [ho.kappa_nonneg])
  have hc : MeanClass s (α - 2 * κ) (c • (o.invRadius * (o.invRadius * f))) :=
    (Class.smul (ho.inv_mul (ho.inv_mul hf)) c).mono_exponent
      (by linarith [ho.kappa_nonneg])
  have hb := (Class.sub ((hrr.add hr).add hzz) hc).band_smul ho.epsilon
  convert! hb using 1
  ring

end OperatorBounds

/-- The radial flux of angular momentum `u_r u_θ` of base plus mean, minus the base-only
product. -/
noncomputable def thetaRadial (b m : Triple D) : Field D :=
  b.radial * m.angular + m.radial * b.angular + m.radial * m.angular

/-- The axial flux of angular momentum `u_z u_θ` of base plus mean, minus the base-only
product. -/
noncomputable def thetaAxial (b m : Triple D) : Field D :=
  b.axial * m.angular + b.angular * m.axial + m.axial * m.angular

/-- The product `u_r u_z` of base plus mean, minus the base-only product. -/
noncomputable def axialRadial (b m : Triple D) : Field D :=
  b.radial * m.axial + m.radial * b.axial + m.radial * m.axial

/-- The product `u_z²` of base plus mean, minus the base-only product. -/
noncomputable def axialAxial (b m : Triple D) : Field D :=
  (2 : ℝ) • (b.axial * m.axial) + m.axial * m.axial

/-- The product `u_r²` of base plus mean, minus the base-only product. -/
noncomputable def radialRadial (b m : Triple D) : Field D :=
  (2 : ℝ) • (b.radial * m.radial) + m.radial * m.radial

/-- The centrifugal product `u_θ²` of base plus mean, minus the base-only product. -/
noncomputable def radialAngular (b m : Triple D) : Field D :=
  (2 : ℝ) • (b.angular * m.angular) + m.angular * m.angular

/-- The residual of the integrated angular momentum equation for the mean `m` over the
base `b`, with wave covariance `W` and virtual flux `T`. -/
noncomputable def thetaResidual (o : Operators D) (b m : Triple D)
    (W : Fin 3 → Fin 3 → Field D) (T : Field D) : Field D :=
  o.time m.angular + o.radialDiv 2 (thetaRadial b m + W 0 1) +
    o.dz (thetaAxial b m + W 2 1) - o.viscosity 1 m.angular - o.radialDiv 2 T

/-- The residual of the integrated axial momentum equation, with pressure `p`. -/
noncomputable def axialResidual (o : Operators D) (b m : Triple D)
    (W : Fin 3 → Fin 3 → Field D) (p T : Field D) : Field D :=
  o.time m.axial + o.radialDiv 1 (axialRadial b m + W 0 2) +
    o.dz (axialAxial b m + W 2 2 + p) - o.viscosity 0 m.axial - o.radialDiv 1 T

/-- The radial pressure source: minus the radial momentum equation without the pressure
gradient, including the centrifugal term `(u_θ² + W_{θθ}) / r`. -/
noncomputable def gr (o : Operators D) (b m : Triple D)
    (W : Fin 3 → Fin 3 → Field D) : Field D :=
  -(o.time m.radial + o.radialDiv 1 (radialRadial b m + W 0 0) +
    o.dz (axialRadial b m + W 2 0) -
    o.invRadius * (radialAngular b m + W 1 1) - o.viscosity 1 m.radial)

/-- The change of `thetaRadial` when the mean `m` is replaced by `m + h`. -/
noncomputable def deltaThetaRadial (b m h : Triple D) : Field D :=
  b.radial * h.angular + h.radial * b.angular + m.radial * h.angular +
    h.radial * m.angular + h.radial * h.angular

/-- The change of `thetaAxial` when the mean `m` is replaced by `m + h`. -/
noncomputable def deltaThetaAxial (b m h : Triple D) : Field D :=
  b.axial * h.angular + b.angular * h.axial + m.axial * h.angular +
    h.axial * m.angular + h.axial * h.angular

/-- The change of `axialRadial` when the mean `m` is replaced by `m + h`. -/
noncomputable def deltaAxialRadial (b m h : Triple D) : Field D :=
  b.radial * h.axial + h.radial * b.axial + m.radial * h.axial +
    h.radial * m.axial + h.radial * h.axial

/-- The change of `axialAxial` when the mean `m` is replaced by `m + h`. -/
noncomputable def deltaAxialAxial (b m h : Triple D) : Field D :=
  (2 : ℝ) • (b.axial * h.axial) + (2 : ℝ) • (m.axial * h.axial) + h.axial * h.axial

/-- The change of `radialRadial` when the mean `m` is replaced by `m + h`. -/
noncomputable def deltaRadialRadial (b m h : Triple D) : Field D :=
  (2 : ℝ) • (b.radial * h.radial) + (2 : ℝ) • (m.radial * h.radial) + h.radial * h.radial

/-- The leading centrifugal change `2 b_θ h_θ / r` of the radial source. -/
noncomputable def leadingRadial (o : Operators D) (b h : Triple D) : Field D :=
  o.invRadius * ((2 : ℝ) • (b.angular * h.angular))

/-- The change of the radial source `gr` minus its leading term `leadingRadial`. -/
noncomputable def radialRemainder (o : Operators D) (b m h : Triple D) : Field D :=
  -o.time h.radial - o.radialDiv 1 (deltaRadialRadial b m h) -
    o.dz (deltaAxialRadial b m h) + o.invRadius * radialAngular m h +
    o.viscosity 1 h.radial

/-- The change of `thetaResidual` minus the fast time derivative of `h_θ`. -/
noncomputable def thetaRemainder (o : Operators D) (b m h : Triple D) : Field D :=
  o.slowTime h.angular + o.radialDiv 2 (deltaThetaRadial b m h) +
    o.dz (deltaThetaAxial b m h) - o.viscosity 1 h.angular

/-- The change of `axialResidual` minus the fast time derivative of `h_z`, with pressure
change `δp`. -/
noncomputable def axialRemainder (o : Operators D) (b m h : Triple D)
    (δp : Field D) : Field D :=
  o.slowTime h.axial + o.radialDiv 1 (deltaAxialRadial b m h) +
    o.dz (deltaAxialAxial b m h + δp) - o.viscosity 0 h.axial

/-- Bounds on the base coefficients: the radial one unweighted of exponent `1`, the
angular and axial ones of exponent `0`. -/
def BaseBounds (s : StripData D) (b : Triple D) : Prop :=
  b.Properties (UnweightedClass s 1) (UnweightedClass s 0) (UnweightedClass s 0)

/-- Bounds on the accumulated mean: the radial component has class `19/10` and the
angular and axial components class `9/10`. These are the classes `β ∈ M1.9` and
`v, γ ∈ M0.9` of the total mean corrections in (9.9). -/
def CumulativeBounds (s : StripData D) (m : Triple D) : Prop :=
  m.Properties (MeanClass s (19 / 10)) (MeanClass s (9 / 10)) (MeanClass s (9 / 10))

/-- Bounds on a mean increment of order `H`: class `H + 1` radially and `H` for the angular
and axial components. -/
def IncrementBounds (s : StripData D) (H : ℝ) (h : Triple D) : Prop :=
  h.Properties (MeanClass s (H + 1)) (MeanClass s H) (MeanClass s H)

/-- Base coefficient bounds required only on band-dependent sets `A n`: the radial
coefficient has unweighted exponent `1`, the axial coefficient exponent `0`, and the
angular coefficient is only smooth. In the radial source change the angular
coefficient enters only through `leadingRadial`, which is kept separate, so no growth
bound on it is needed. -/
structure LocalBaseBounds (s : StripData D) (A : ℕ → Set D) (b : Triple D) : Prop where
  /-- Unweighted exponent-`1` bounds on the radial coefficient over `A n`. -/
  radial : MeanLocalCoefficient.LocalCoefficientBounds s A 1 b.radial
  /-- Unweighted exponent-`0` bounds on the axial coefficient over `A n`. -/
  axial : MeanLocalCoefficient.LocalCoefficientBounds s A 0 b.axial
  /-- The angular coefficient is smooth on the strip. -/
  angular_smooth : SmoothOn s.domain b.angular

/-- The radial and axial increments vanish outside `A n`. The angular increment is
unrestricted. -/
structure StreamSupport (s : StripData D) (A : ℕ → Set D) (h : Triple D) : Prop where
  /-- The radial increment is supported in `A n`. -/
  radial : ∀ n, tsupport (h.radial n) ∩ s.domain ⊆ A n
  /-- The axial increment is supported in `A n`. -/
  axial : ∀ n, tsupport (h.axial n) ∩ s.domain ⊆ A n

/-- Global base bounds are local base bounds on every family of sets. -/
theorem BaseBounds.toLocal {s : StripData D} {A : ℕ → Set D} {b : Triple D}
    (hb : BaseBounds s b) : LocalBaseBounds s A b :=
  ⟨.of_unweighted hb.radial, .of_unweighted hb.axial, hb.angular.smooth⟩

/-- Every increment is supported in the whole space. -/
theorem StreamSupport.univ {s : StripData D} {h : Triple D} :
    StreamSupport s (fun _ ↦ Set.univ) h :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

section Bounds
variable {s : StripData D} {o : Operators D} {κ H : ℝ} {b m h : Triple D} {A : ℕ → Set D}
  (ho : OperatorBounds s o κ) (hb : BaseBounds s b)
  (hbl : LocalBaseBounds s A b) (hs : StreamSupport s A h) (hm : CumulativeBounds s m)
  (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H)

include ho hb hm hh hH in
/-- The change `δ(u_r u_θ)` has exponent `H + 1`. -/
private theorem deltaThetaRadial_mem : MeanClass s (H + 1) (deltaThetaRadial b m h) := by
  have h1 := (Class.coefficient_mul hb.radial hh.angular).mono_exponent
      (show H + 1 ≤ 1 + H by linarith)
  have h2 := (Class.mul_coefficient hh.radial hb.angular).mono_exponent
      (show H + 1 ≤ (H + 1) + 0 by simp)
  have h3 := (Class.product hm.radial hh.angular ho.weight_le_one).mono_exponent
    (show H + 1 ≤ 19 / 10 + H by linarith)
  have h4 := (Class.product hh.radial hm.angular ho.weight_le_one).mono_exponent
    (show H + 1 ≤ (H + 1) + 9 / 10 by linarith)
  have h5 := (Class.product hh.radial hh.angular ho.weight_le_one).mono_exponent
    (show H + 1 ≤ (H + 1) + H by linarith)
  exact (((h1.add h2).add h3).add h4).add h5

include ho hb hm hh hH in
/-- The change `δ(u_z u_θ)` has exponent `H`. -/
theorem deltaThetaAxial_mem : MeanClass s H (deltaThetaAxial b m h) := by
  have h1 := (Class.coefficient_mul hb.axial hh.angular).mono_exponent (show H ≤ 0 + H by simp)
  have h2 := (Class.coefficient_mul hb.angular hh.axial).mono_exponent (show H ≤ 0 + H by simp)
  have h3 := (Class.product hm.axial hh.angular ho.weight_le_one).mono_exponent
    (show H ≤ 9 / 10 + H by linarith)
  have h4 := (Class.product hh.axial hm.angular ho.weight_le_one).mono_exponent
    (show H ≤ H + 9 / 10 by linarith)
  have h5 := (Class.product hh.axial hh.angular ho.weight_le_one).mono_exponent
    (show H ≤ H + H by linarith)
  exact (((h1.add h2).add h3).add h4).add h5

include ho hbl hs hm hh hH in
/-- The change `δ(u_z u_r)` of the axial-radial product has exponent `H + 1`. The
base coefficients need bounds only where the stream increments live. -/
private theorem deltaAxialRadial_mem : MeanClass s (H + 1) (deltaAxialRadial b m h) := by
  have h1 := (hbl.radial.coefficient_mul hh.axial hs.axial).mono_exponent
    (show H + 1 ≤ 1 + H by linarith)
  have h2 : MeanClass s (H + 1) (h.radial * b.axial) := by
    apply class_congr ((hbl.axial.coefficient_mul hh.radial hs.radial).mono_exponent
      (show H + 1 ≤ 0 + (H + 1) by simp))
    intro n x _
    exact mul_comm _ _
  have h3 := (Class.product hm.radial hh.axial ho.weight_le_one).mono_exponent
    (show H + 1 ≤ 19 / 10 + H by linarith)
  have h4 := (Class.product hh.radial hm.axial ho.weight_le_one).mono_exponent
    (show H + 1 ≤ (H + 1) + 9 / 10 by linarith)
  have h5 := (Class.product hh.radial hh.axial ho.weight_le_one).mono_exponent
    (show H + 1 ≤ (H + 1) + H by linarith)
  exact (((h1.add h2).add h3).add h4).add h5

include ho hb hm hh hH in
/-- The change `δ(u_z²)` has exponent `H`. -/
theorem deltaAxialAxial_mem : MeanClass s H (deltaAxialAxial b m h) := by
  have h1 := Class.smul ((Class.coefficient_mul hb.axial hh.axial).mono_exponent
    (show H ≤ 0 + H by simp)) 2
  have h2 := Class.smul ((Class.product hm.axial hh.axial ho.weight_le_one).mono_exponent
    (show H ≤ 9 / 10 + H by linarith)) 2
  have h3 := (Class.product hh.axial hh.axial ho.weight_le_one).mono_exponent
    (show H ≤ H + H by linarith)
  exact (h1.add h2).add h3

include ho hbl hs hm hh hH in
/-- The change `δ(u_r²)` of the radial-radial product has exponent `H + 2`. -/
private theorem deltaRadialRadial_mem : MeanClass s (H + 2) (deltaRadialRadial b m h) := by
  have h1 := Class.smul ((hbl.radial.coefficient_mul hh.radial hs.radial).mono_exponent
    (show H + 2 ≤ 1 + (H + 1) by linarith)) 2
  have h2 := Class.smul ((Class.product hm.radial hh.radial ho.weight_le_one).mono_exponent
    (show H + 2 ≤ 19 / 10 + (H + 1) by linarith)) 2
  have h3 := (Class.product hh.radial hh.radial ho.weight_le_one).mono_exponent
    (show H + 2 ≤ (H + 1) + (H + 1) by linarith)
  exact (h1.add h2).add h3

include ho hbl hs hm hh hH in
/-- Every non-leading term of the radial pressure-source change, including fast time
on the radial stream, has the defect exponent `H + 9/10 - 2κ`. The base coefficients
need bounds only on the support sets `A n` of the stream increments. -/
private theorem radialRemainder_mem :
    MeanClass s (H + 9 / 10 - 2 * κ) (radialRemainder o b m h) := by
  have h1 := (ho.time hh.radial).mono_exponent
    (show H + 9 / 10 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])
  have h2 := (ho.radialDiv (deltaRadialRadial_mem ho hbl hs hm hh hH) 1).mono_exponent
    (show H + 9 / 10 - 2 * κ ≤ (H + 2) - κ by linarith [ho.kappa_nonneg])
  have h3 := (ho.dz (deltaAxialRadial_mem ho hbl hs hm hh hH)).mono_exponent
    (show H + 9 / 10 - 2 * κ ≤ (H + 1) + 1 by linarith [ho.kappa_nonneg])
  have h4 := (ho.inv_mul ((Class.smul ((Class.product hm.angular hh.angular
    ho.weight_le_one).mono_exponent (show H + 9 / 10 ≤ 9 / 10 + H by linarith)) 2).add
    ((Class.product hh.angular hh.angular ho.weight_le_one).mono_exponent
      (show H + 9 / 10 ≤ H + H by linarith)))).mono_exponent
    (show H + 9 / 10 - 2 * κ ≤ H + 9 / 10 by linarith [ho.kappa_nonneg])
  have h5 := (ho.viscosity hh.radial 1).mono_exponent
    (show H + 9 / 10 - 2 * κ ≤ (H + 1) + 1 - 2 * κ by linarith)
  exact ((Class.sub (Class.sub (Class.neg h1) h2) h3).add h4).add h5

include ho hb hm hh hH in
/-- The angular remainder has exponent `H + 1 - 2κ`. -/
theorem thetaRemainder_mem : MeanClass s (H + 1 - 2 * κ) (thetaRemainder o b m h) := by
  have h1 := (ho.slowTime hh.angular).mono_exponent
    (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])
  have h2 := (ho.radialDiv (deltaThetaRadial_mem ho hb hm hh hH) 2).mono_exponent
    (show H + 1 - 2 * κ ≤ (H + 1) - κ by linarith [ho.kappa_nonneg])
  have h3 := (ho.dz (deltaThetaAxial_mem ho hb hm hh hH)).mono_exponent
    (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])
  exact Class.sub ((h1.add h2).add h3) (ho.viscosity hh.angular 1)

include ho hb hm hh hH in
/-- The axial remainder has exponent `H + 1 - 2κ` when the pressure change has class `H`. -/
theorem axialRemainder_mem {δp : Field D} (hp : MeanClass s H δp) :
    MeanClass s (H + 1 - 2 * κ) (axialRemainder o b m h δp) := by
  have h1 := (ho.slowTime hh.axial).mono_exponent
    (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])
  have h2 := (ho.radialDiv (deltaAxialRadial_mem ho hb.toLocal .univ hm hh hH) 1).mono_exponent
    (show H + 1 - 2 * κ ≤ (H + 1) - κ by linarith [ho.kappa_nonneg])
  have h3 := (ho.dz ((deltaAxialAxial_mem ho hb hm hh hH).add hp)).mono_exponent
    (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])
  exact Class.sub ((h1.add h2).add h3) (ho.viscosity hh.axial 0)

end Bounds

/-- All three components are smooth on `U`. -/
def SmoothTriple (U : Set D) (b : Triple D) : Prop :=
  b.Properties (SmoothOn U) (SmoothOn U) (SmoothOn U)

/-- Base bounds give smoothness on the strip. -/
theorem BaseBounds.smooth {s : StripData D} {b : Triple D} (h : BaseBounds s b) :
    SmoothTriple s.domain b := ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩

/-- Local base bounds give smoothness on the strip. -/
theorem LocalBaseBounds.smooth {s : StripData D} {A : ℕ → Set D} {b : Triple D}
    (hb : LocalBaseBounds s A b) : SmoothTriple s.domain b :=
  ⟨hb.radial.smooth, hb.angular_smooth, hb.axial.smooth⟩

/-- Cumulative bounds give smoothness on the strip. -/
theorem CumulativeBounds.smooth {s : StripData D} {b : Triple D}
    (h : CumulativeBounds s b) : SmoothTriple s.domain b :=
  ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩

/-- Increment bounds give smoothness on the strip. -/
theorem IncrementBounds.smooth {s : StripData D} {H : ℝ} {b : Triple D}
    (h : IncrementBounds s H b) : SmoothTriple s.domain b :=
  ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩

namespace SmoothTriple
variable {U : Set D} {b m h : Triple D}

/-- `thetaRadial` of smooth fields is smooth. -/
theorem thetaRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (thetaRadial b m) :=
  ((hb.radial.mul hm.angular).add (hm.radial.mul hb.angular)).add
    (hm.radial.mul hm.angular)

/-- `thetaAxial` of smooth fields is smooth. -/
theorem thetaAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (thetaAxial b m) :=
  ((hb.axial.mul hm.angular).add (hb.angular.mul hm.axial)).add
    (hm.axial.mul hm.angular)

/-- `axialRadial` of smooth fields is smooth. -/
theorem axialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (axialRadial b m) :=
  ((hb.radial.mul hm.axial).add (hm.radial.mul hb.axial)).add
    (hm.radial.mul hm.axial)

/-- `axialAxial` of smooth fields is smooth. -/
theorem axialAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (axialAxial b m) :=
  ((hb.axial.mul hm.axial).smul 2).add (hm.axial.mul hm.axial)

/-- `radialRadial` of smooth fields is smooth. -/
theorem radialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (radialRadial b m) :=
  ((hb.radial.mul hm.radial).smul 2).add (hm.radial.mul hm.radial)

/-- `deltaThetaAxial` of smooth fields is smooth. -/
theorem deltaThetaAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaThetaAxial b m h) :=
  ((((hb.axial.mul hh.angular).add (hb.angular.mul hh.axial)).add
    (hm.axial.mul hh.angular)).add (hh.axial.mul hm.angular)).add
      (hh.axial.mul hh.angular)

/-- `deltaAxialRadial` of smooth fields is smooth. -/
private theorem deltaAxialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaAxialRadial b m h) :=
  ((((hb.radial.mul hh.axial).add (hh.radial.mul hb.axial)).add
    (hm.radial.mul hh.axial)).add (hh.radial.mul hm.axial)).add
      (hh.radial.mul hh.axial)

/-- `deltaAxialAxial` of smooth fields is smooth. -/
theorem deltaAxialAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaAxialAxial b m h) :=
  (((hb.axial.mul hh.axial).smul 2).add ((hm.axial.mul hh.axial).smul 2)).add
    (hh.axial.mul hh.axial)

end SmoothTriple

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Adding `h` to the mean adds `deltaThetaAxial` to `thetaAxial`. -/
theorem thetaAxial_updated (b m h : Triple D) :
    thetaAxial b (updated m h) = thetaAxial b m + deltaThetaAxial b m h := by
  ext n x
  simp only [thetaAxial, updated, deltaThetaAxial, Pi.add_apply, Pi.mul_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Adding `h` to the mean adds `deltaAxialRadial` to `axialRadial`. -/
private theorem axialRadial_updated (b m h : Triple D) :
    axialRadial b (updated m h) = axialRadial b m + deltaAxialRadial b m h := by
  ext n x
  simp only [axialRadial, updated, deltaAxialRadial, Pi.add_apply, Pi.mul_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Adding `h` to the mean adds `deltaAxialAxial` to `axialAxial`. -/
theorem axialAxial_updated (b m h : Triple D) :
    axialAxial b (updated m h) = axialAxial b m + deltaAxialAxial b m h := by
  ext n x
  simp only [axialAxial, updated, deltaAxialAxial, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

section ExactChanges
variable {U : Set D} (hU : IsOpen U) (o : Operators D)
  (ha : ContDiffOn ℝ ∞ o.radialProfile U) {b m h : Triple D}
  (hb : SmoothTriple U b) (hm : SmoothTriple U m) (hh : SmoothTriple U h)
  (W : Fin 3 → Fin 3 → Field D) (hW : ∀ i j, SmoothOn U (W i j))

include hU ha hb hm hh hW in
/-- The angular momentum residual changes by the fast time derivative of `h_θ` plus
`thetaRemainder`; the covariance `W` and the flux `T` cancel. -/
theorem thetaResidual_change (T : Field D) :
    Agree U (thetaResidual o b (updated m h) W T - thetaResidual o b m W T)
      (o.fastTime h.angular + thetaRemainder o b m h) := by
  have hr : thetaRadial b (updated m h) + W 0 1 =
      (thetaRadial b m + W 0 1) + deltaThetaRadial b m h := by
    ext n x
    simp only [thetaRadial, updated, deltaThetaRadial, Pi.add_apply, Pi.mul_apply]
    ring
  have hz : thetaAxial b (updated m h) + W 2 1 =
      (thetaAxial b m + W 2 1) + deltaThetaAxial b m h := by
    rw [thetaAxial_updated]; abel
  intro n x hx
  simp only [thetaResidual, Pi.sub_apply, Pi.add_apply]
  rw [hr, hz]
  simp only [updated]
  rw [o.time_add hU hm.angular hh.angular n hx,
    o.radialDiv_add hU 2 ((hb.thetaRadial hm).add (hW 0 1)) (g := deltaThetaRadial b m h)
      (((((hb.radial.mul hh.angular).add (hh.radial.mul hb.angular)).add
        (hm.radial.mul hh.angular)).add (hh.radial.mul hm.angular)).add
          (hh.radial.mul hh.angular)) n hx,
    o.dz_add hU ((hb.thetaAxial hm).add (hW 2 1)) (hb.deltaThetaAxial hm hh) n hx,
    o.viscosity_add hU ha 1 hm.angular hh.angular n hx]
  simp only [thetaRemainder, Operators.time, Pi.add_apply, Pi.sub_apply]
  ring

include hU ha hb hm hh hW in
/-- The axial momentum residual, with the pressure updated to `p + δp`, changes by the fast
time derivative of `h_z` plus `axialRemainder`. -/
theorem axialResidual_change (p δp T : Field D) (hp : SmoothOn U p)
    (hδp : SmoothOn U δp) :
    Agree U (axialResidual o b (updated m h) W (p + δp) T - axialResidual o b m W p T)
      (o.fastTime h.axial + axialRemainder o b m h δp) := by
  have hr : axialRadial b (updated m h) + W 0 2 =
      (axialRadial b m + W 0 2) + deltaAxialRadial b m h := by
    rw [axialRadial_updated]; abel
  have hz : axialAxial b (updated m h) + W 2 2 + (p + δp) =
      (axialAxial b m + W 2 2 + p) + (deltaAxialAxial b m h + δp) := by
    rw [axialAxial_updated]; abel
  intro n x hx
  simp only [axialResidual, Pi.sub_apply, Pi.add_apply]
  rw [hr, hz]
  simp only [updated]
  rw [o.time_add hU hm.axial hh.axial n hx,
    o.radialDiv_add hU 1 ((hb.axialRadial hm).add (hW 0 2))
      (hb.deltaAxialRadial hm hh) n hx,
    o.dz_add hU (((hb.axialAxial hm).add (hW 2 2)).add hp)
      ((hb.deltaAxialAxial hm hh).add hδp) n hx,
    o.viscosity_add hU ha 0 hm.axial hh.axial n hx]
  simp only [axialRemainder, Operators.time, Pi.add_apply, Pi.sub_apply]
  ring

include hU ha hb hm hh hW in
/-- The radial source changes by `leadingRadial` plus `radialRemainder`. -/
private theorem gr_change :
    Agree U (gr o b (updated m h) W - gr o b m W)
      (leadingRadial o b h + radialRemainder o b m h) := by
  have hr : radialRadial b (updated m h) + W 0 0 =
      (radialRadial b m + W 0 0) + deltaRadialRadial b m h := by
    ext n x
    simp only [radialRadial, updated, deltaRadialRadial, Pi.add_apply, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hz : axialRadial b (updated m h) + W 2 0 =
      (axialRadial b m + W 2 0) + deltaAxialRadial b m h := by
    rw [axialRadial_updated]; abel
  have hθ : radialAngular b (updated m h) = radialAngular b m +
      (2 : ℝ) • (b.angular * h.angular) + radialAngular m h := by
    ext n x
    simp only [radialAngular, updated, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro n x hx
  simp only [gr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
  rw [hr, hz, hθ]
  simp only [updated]
  rw [o.time_add hU hm.radial hh.radial n hx,
    o.radialDiv_add hU 1 ((hb.radialRadial hm).add (hW 0 0)) (g := deltaRadialRadial b m h)
      ((((hb.radial.mul hh.radial).smul 2).add ((hm.radial.mul hh.radial).smul 2)).add
        (hh.radial.mul hh.radial)) n hx,
    o.dz_add hU ((hb.axialRadial hm).add (hW 2 0)) (hb.deltaAxialRadial hm hh) n hx,
    o.viscosity_add hU ha 1 hm.radial hh.radial n hx]
  simp only [leadingRadial, radialRemainder, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

end ExactChanges

/-- Adding an increment of order `H ≥ 9/10` keeps the cumulative bounds. -/
theorem cumulative_updated {s : StripData D} {H : ℝ} {m h : Triple D}
    (hm : CumulativeBounds s m) (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H) :
    CumulativeBounds s (updated m h) :=
  ⟨hm.radial.add (hh.radial.mono_exponent (by linarith)),
    hm.angular.add (hh.angular.mono_exponent hH),
    hm.axial.add (hh.axial.mono_exponent hH)⟩

section NormalFormBounds
variable {s : StripData D} {o : Operators D} {κ H : ℝ} {b m h : Triple D}
  (ho : OperatorBounds s o κ) (hb : BaseBounds s b) (hm : CumulativeBounds s m)
  (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H)
  (W : Fin 3 → Fin 3 → Field D) (hW : ∀ i j, SmoothOn s.domain (W i j))

include ho hm hh hH hW in
/-- The radial source change minus its leading centrifugal term `leadingRadial` has
the defect exponent `H + 9/10 - 2κ`, with base coefficient bounds required only on
the supports of the stream increments. -/
theorem gr_change_sub_leading_mem_of_support {A : ℕ → Set D}
    (hbl : LocalBaseBounds s A b) (hs : StreamSupport s A h) :
    MeanClass s (H + 9 / 10 - 2 * κ)
      (gr o b (updated m h) W - gr o b m W - leadingRadial o b h) := by
  apply class_congr (radialRemainder_mem ho hbl hs hm hh hH)
  intro n x hx
  have he := gr_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hbl.smooth hm.smooth hh.smooth W hW n hx
  simp only [Pi.sub_apply, Pi.add_apply] at he ⊢
  linarith

include ho hb hm hh hH hW in
/-- For `2κ ≤ 9/10` the whole radial source change has class `H`. -/
theorem gr_change_mem (hκ : 2 * κ ≤ 9 / 10) :
    MeanClass s H (gr o b (updated m h) W - gr o b m W) := by
  apply class_congr ((ho.inv_mul (Class.smul ((Class.coefficient_mul hb.angular
    hh.angular).mono_exponent (show H ≤ 0 + H by simp)) 2)).add
    ((radialRemainder_mem ho hb.toLocal .univ hm hh hH).mono_exponent (by linarith)))
  exact gr_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW

include ho hb hm hh hH hW in
/-- If `h_θ` does not depend on the fast variable, the angular residual change has
exponent `H + 1 - 2κ`. -/
theorem thetaResidual_change_slow_mem (T : Field D)
    (hslow : ∀ n x, x ∈ s.domain → fderiv ℝ (h.angular n) x o.vT = 0) :
    MeanClass s (H + 1 - 2 * κ)
      (thetaResidual o b (updated m h) W T - thetaResidual o b m W T) := by
  apply class_congr (thetaRemainder_mem ho hb hm hh hH)
  intro n x hx
  have he := thetaResidual_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW T n hx
  simp only [Pi.sub_apply, Pi.add_apply, Operators.fastTime, hslow n x hx, mul_zero,
    zero_add] at he ⊢
  exact he

include ho hb hm hh hH hW in
/-- If `h_z` does not depend on the fast variable, the axial residual change has exponent
`H + 1 - 2κ`, for a pressure change `δp` of class `H`. -/
theorem axialResidual_change_slow_mem (p δp T : Field D)
    (hp : SmoothOn s.domain p) (hδp : MeanClass s H δp)
    (hslow : ∀ n x, x ∈ s.domain → fderiv ℝ (h.axial n) x o.vT = 0) :
    MeanClass s (H + 1 - 2 * κ)
      (axialResidual o b (updated m h) W (p + δp) T - axialResidual o b m W p T) := by
  apply class_congr (axialRemainder_mem ho hb hm hh hH hδp)
  intro n x hx
  have he := axialResidual_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW p δp T hp hδp.smooth n hx
  simp only [Pi.sub_apply, Pi.add_apply, Operators.fastTime, hslow n x hx, mul_zero,
    zero_add] at he ⊢
  exact he

end NormalFormBounds

/-- A function constant along the line `x + t v` has zero derivative in the direction
`v` at `x`. -/
theorem directional_zero_of_line_const {f : D → ℝ} {x v : D}
    (hf : DifferentiableAt ℝ f x) (hline : ∀ t : ℝ, f (x + t • v) = f x) :
    fderiv ℝ f x v = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    apply hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    · simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    · simp
  have he : (fun t : ℝ ↦ f (x + t • v)) = fun _ ↦ f x := funext hline
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 (f x))

section PressureReconstruction

open MeasureTheory Function WeightedRadialPrimitive
open scoped Interval

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth radial cutoff supported in `[l, r] ⊂ (a, b)` lies in the mean class of
exponent `0` on the logarithmic strip. The constant comes from its jets and from the
positive lower bound of the weight on its support. -/
private theorem interior_cutoff_meanClass
    {a b cL cR l r : ℝ} (ha : 0 < a) (hal : a < l) (hrb : r < b)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1)
    (hS : ∀ n, 1 ≤ S n) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : support χ ⊆ Icc l r) :
    MeanClass (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) 0
      (fun _ (x : ℝ × P) ↦ χ x.1) := by
  have hlog : ContinuousOn (fun x : ℝ ↦ logPosition a x) (Icc l r) :=
    (continuousOn_id.div_const a).log (fun x hx ↦
      (div_pos (ha.trans (hal.trans_le hx.1)) ha).ne')
  obtain ⟨d, hd, hmargin⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc
    ((zeta_continuous hcL hcR (logLength a b)).comp_continuousOn hlog)
    (fun x (hx : x ∈ Icc l r) ↦ zeta_pos cL cR
      (logPosition_mem ha ⟨hal.trans_le hx.1, hx.2.trans_lt hrb⟩))
  have hsupport : RadialAlias.RadiallySupported l r (fun x : ℝ × P ↦ χ x.1) :=
    fun _ hx ↦ hs hx
  refine ⟨fun _ x hx ↦ (zeta_pos cL cR (logPosition_mem ha hx)).le,
    fun _ ↦ (hχ.comp contDiff_fst).contDiffOn, ?_⟩
  intro m
  obtain ⟨B, hB, hbound⟩ := cutoff_finiteJet_bound (E := P) a b χ hχ m
  refine ⟨B / d, div_nonneg hB hd.le, 0, ?_⟩
  intro n x hx j hj
  rw [logStrip_majorant_eq ha hcL hcR ε S hε hεone hS 0 (B / d) 0 n x hx]
  simp only [Real.rpow_zero, pow_zero, mul_one, logWeight, weight, div_one]
  by_cases hm : x.1 ∈ Icc l r
  · calc
      _ ≤ B := hbound j hj x ⟨hx.1.le, hx.2.le⟩
      _ = (B / d) * d := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmargin x.1 hm) (div_nonneg hB hd.le)
  · have hz : iteratedFDeriv ℝ j (fun x : ℝ × P ↦ χ x.1) x = 0 := by
      by_contra hn
      exact hm ((TransportPrimitive.iteratedFDeriv_supported hsupport j) hn)
    rw [hz, norm_zero]
    exact mul_nonneg (div_nonneg hB hd.le) (zeta_pos cL cR (logPosition_mem ha hx)).le

/-- The normalized bump `ρ` used in the pressure reconstruction of Section 8.3 lies in
the mean class of exponent `0`. -/
theorem rho_meanClass
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1)
    (hS : ∀ n, 1 ≤ S n) :
    MeanClass (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) 0
      (fun _ (x : ℝ × P) ↦ PressureStream.rho a b hab x.1) := by
  apply interior_cutoff_meanClass ha (show a < (3 * a + b) / 4 by linarith)
    (show (a + 3 * b) / 4 < b by linarith) hcL hcR ε S hε hεone hS
    _ (PressureStream.rho_contDiff a b hab)
  intro x hx
  rw [PressureStream.rho, ContDiffBump.support_normed_eq] at hx
  change dist x ((a + b) / 2) < (b - a) / 4 at hx
  rw [Real.dist_eq, abs_lt] at hx
  constructor <;> linarith [hx.1, hx.2]

/-- The reconstructed mean pressure is linear in the radial source: the pressure of a
difference is the difference of the pressures. Each stage (pressure mass, pressure source,
normalized source and compact transport integral) is linear on radially supported fields. -/
theorem meanPressure_sub {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {f g : PressureStream.Lift P → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsf : RadialAlias.RadiallySupported a b f)
    (hsg : RadialAlias.RadiallySupported a b g) (M : ℝ) (v : Plane) :
    PressureStream.meanPressure d a b M hab v (fun x ↦ f x - g x) =
      fun x ↦ PressureStream.meanPressure d a b M hab v f x -
        PressureStream.meanPressure d a b M hab v g x := by
  open PressureStream TransportPrimitive RadialPullback in
  have hsource : pressureSource a b hab (fun x ↦ f x - g x) =
      fun x ↦ pressureSource a b hab f x - pressureSource a b hab g x := by
    funext x
    simp only [pressureSource, pressureMass, torusAverage_sub hf.continuous hg.continuous,
      integral_sub (torusAverage_slice_integrable hf hsf _)
        (torusAverage_slice_integrable hg hsg _)]
    ring
  open PressureStream TransportPrimitive RadialPullback in
  have hcompact {F G : Lift P → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
      (hsF : RadialAlias.RadiallySupported a b F) (hsG : RadialAlias.RadiallySupported a b G) :
      physicalCompact d a b M ((0 : P), v) (fun x ↦ F x - G x) =
        fun x ↦ physicalCompact d a b M ((0 : P), v) F x - physicalCompact d a b M
            ((0 : P), v) G x := by
    funext x
    have hc := (normalizeSource_contDiff (a := a) d hF).continuous
    have hc' := (normalizeSource_contDiff (a := a) d hG).continuous
    have hs := normalizeSource_supported ha hab hd hsF
    have hs' := normalizeSource_supported ha hab hd hsG
    have hn : normalizeSource d a (fun x ↦ F x - G x) =
        fun x ↦ normalizeSource d a F x - normalizeSource d a G x := by
      funext x
      simp only [normalizeSource, smul_sub]
    simp only [physicalCompact, pullback, Function.comp_apply, hn, compactIntegral,
      pastIntegral, totalIntegral]
    rw [integral_sub (shifted_integrable hc hs _).integrableOn
        (shifted_integrable hc' hs' _).integrableOn,
      integral_sub (shifted_integrable hc hs _) (shifted_integrable hc' hs' _), smul_sub]
    abel
  rw [PressureStream.meanPressure, hsource]
  exact hcompact (PressureStream.pressureSource_contDiff hab hf hsf)
    (PressureStream.pressureSource_contDiff hab hg hsg)
    (PressureStream.pressureSource_supported hab hsf)
    (PressureStream.pressureSource_supported hab hsg)

end PressureReconstruction

end NavierStokes.MeanIncrementBounds
