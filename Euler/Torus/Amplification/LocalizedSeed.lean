/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LocalizedAmplitudeComparison.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedAmplitudeComparison

/-!
# The localized seed near the origin: the first assertion of Lemma 5.3

A seed `c` at the origin has an extension `𝐚` to nearby labels `a` that solves the seed equation and
keeps its size and the sign of `κ·M𝐚`.
`TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds` proves this for `|a| ≤ 2ℓ`,
`ℓ ≤ D^(-A)`, with `|c|/2 ≤ |𝐚| ≤ 2|c|` and `κ·M𝐚 > 0`, if the parent and its flow are bounded by
powers of `D ≥ 2` and `CenterWaveOn` holds at the origin. The seed and its bounds form the record
`TorusEuler.LocalizedAmplitude.SeedOn`, used in 29 other modules, and
`Euler.Torus.Induction.LaterWaveSelection` calls the theorem.

## Motivation

Section 5 of the paper adds a localized wave to a truncated parent `U`. The wave vector and the
seed are prescribed at the origin, where the amplification of Section 2 controls them. The seed
is extended to the labels of the envelope by the seed equation (3.2) with the projected initial
value (5.4). Does the extended seed keep the size and the sign that it has at the origin?
Lemma 5.3 (Section 5.4) answers with (5.19): for `t₀ ≤ t ≤ T` and `|a| ≤ 2ℓ_*`,
`|𝐚(t, a)| ≤ 2|𝐚(t, 0)|` and `(κ·M𝐚)(t, a) > 0`. The hypotheses are the two conditions (5.5) at
the origin and a radius `ℓ_*` that is a negative power of the bound `D` of the parent.

This module contains the fixed transverse coframes of (5.18), the center data of (5.5) and the
construction of the localized seed with (5.19) in a quantitative form. In the proof of
Theorem 1.1 every step of the induction (Theorem 7.1) starts its expansion from this seed. Its
size gives the bound (5.22) for the leading oscillation, and the sign of `κ·M𝐚` gives the upper
bound for the Hessian of the leading pressure.

## The idea

Let `k_*` be the constant vector of the wave, `F = D_aX(t, a)` the deformation of the flow of
the parent, `G = F⁻¹`, `M = ∇U∘X` and `κ = Gᵀk_*`. The fixed plane is `k_*^⊥`. The lift `A_⊥` is
`F` restricted to this plane; it maps into `κ^⊥`. The map back, `A_⊥†`, projects a vector onto
`κ^⊥` and applies `G`. Then `A_⊥†A_⊥ = Id` and `A_⊥A_⊥† = Id - P_κ`. Since `∂ₜA_⊥ = M A_⊥`, the
seed equation for `𝐚 = A_⊥ v` becomes `v' = -2 A_⊥† M A_⊥ v`. This is (5.18).

At each label this linear equation is solved on `[t₀, T]` from the value
`v(t₀) = A_⊥†(t₀, a) c(t₀)`, where `c` is the seed at the origin. Then `𝐚 = A_⊥ v` solves the
seed equation, starts from the projection (5.4), is perpendicular to `κ`, and equals `c` at the
origin by uniqueness. The coefficients at the label `a` and at the origin differ by a Lipschitz
constant times `|a|`. The first condition (5.5), which has the factor `D³` in the fixed
coordinates, and the comparison of two nearby linear equations bound the difference of the
coordinates `v` at the label `a` and at the origin. Hence `|𝐚(t, a) - c(t)| ≤ C |a| |c(t)|` with
a constant `C` that is a polynomial in `D`. The wave vector and the gradient change in the same
way. For `|a| ≤ 2ℓ` with `ℓ ≤ D^(-A)` the three relative changes are at most `1/(8D²)`, and the
second condition (5.5) then gives `κ·M𝐚 ≥ (2D)⁻¹|κ(t, 0)||c(t)| > 0`.

## Main results

* **definition** `TorusEuler.LocalizedAmplitude.coframeLift` and
  `TorusEuler.LocalizedAmplitude.coframePullback`: the maps `A_⊥` and `A_⊥†` of (5.18), from the
  fixed plane `k^⊥` to `ℝ³` and back.
* **lemma** `TorusEuler.LocalizedAmplitude.coframe_identities`: if `G F = F G = Id`, then
  `A_⊥†A_⊥ = Id` on `k^⊥` and `A_⊥A_⊥† = Id - P_κ` with `κ = Gᵀk`.
* **definition** `TorusEuler.LocalizedAmplitude.CenterWaveOn`: the data at the origin on
  `[t₀, T]`: `κ' = -Mᵀκ`, the seed `c` solves the seed equation, both are nonzero and
  perpendicular, and the two conditions (5.5) hold with the constant `D`.
* **definition** `TorusEuler.LocalizedAmplitude.SeedOn`: a seed `𝐚(t, a)` on `[t₀, T]` that
  equals `c` at the origin, starts from the projection (5.4), solves the seed equation (3.2) at
  every label, is perpendicular to `κ`, and satisfies for `|a| ≤ 2ℓ`:
  `|𝐚(t, a) - c(t)| ≤ C |a| |c(t)|`, `|c|/2 ≤ |𝐚| ≤ 2|c|`, `κ·M𝐚 ≥ (2D)⁻¹|κ(t, 0)||c(t)|`,
  `κ·M𝐚 > 0` and `κ·M𝐚 ≥ (8D)⁻¹|κ||𝐚|`.
* **lemma** `TorusEuler.LocalizedAmplitude.exists_seedOn_of_coframe_bounds`: let `F`, `G`, `M`
  be families of operators in time and label with `∂ₜF = M F`, `G = F⁻¹`, norms at most `D ≥ 1`
  and Lipschitz constants `LF`, `LG`, `LM`, `LP` at the origin for `F`, `G`, `M` and the
  projection onto `κ^⊥`, where `κ = Gᵀk`, `k ≠ 0`. Let `0 ≤ T - t₀ ≤ 1`, let the data at the
  origin satisfy (5.5) with `D`, and let `ℓ` satisfy two explicit smallness conditions:
  `D³ generatorLabelSlope D LF LG LM LP (2ℓ) ≤ 1` and
  `nearLabelSlope D LF LG LM LP (2ℓ) ≤ 1/(8D²)`. Then a seed with `SeedOn` exists, with the
  constant `amplitudeLabelSlope D LF LG LM LP`.
* **lemma** `TorusEuler.LocalizedAmplitude.exists_common_envelope_exponent`: for `c ≥ 0` there
  is `A ≥ 3` such that the two smallness conditions hold for `LF = LG = LM = LP = c D²⁴`,
  `D ≥ 2` and `0 ≤ ℓ ≤ D^(-A)`.
* **family** `TorusEuler.LocalizedAmplitude.firstWave_centerWaveOn` and
  `TorusEuler.LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold`: `CenterWaveOn` holds
  for every first wave over the stationary shear (6.1) with `|s| ≤ 1`, `T ‖B_s‖ ≤ 1/8` and
  frequency `> 0`, and for every `D ≥ 2`. There is `N ≥ 240` such that it holds for every
  growing wave with its crossing on a normalized interval of length at least `2`, under the
  smallness (2.5) with a natural number `C₀ ≥ N`, and for every `D` with `D ≥ 252 e S` and
  `D ≥ 2/(νε)`.
* **all** `TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds`: for every sequence
  `R_n ≥ 0` there are `C ≥ 0` and `A ≥ 3` with the following property. Let `U` be a smooth,
  periodic, odd velocity on `[0, T]`, `T ≤ 1`, with label flow `X`, `‖(D_aX)^(±1)‖ ≤ D`,
  `‖∇U‖ ≤ D`, `‖∇ᵏU‖ ≤ R_n Dᵏ` for `1 ≤ k ≤ n`, and `D ≥ 2`. Let `(κ, c)` satisfy `CenterWaveOn`
  over `∇U(t, 0)` on `[t₀, T]`, `0 ≤ t₀ ≤ T`, and let `0 < ℓ ≤ D^(-A)`. Then the wave with
  `k_* = (D_aX(t₀, 0))ᵀκ(t₀)` has a seed with `SeedOn`, for `M = ∇U∘X`, `κ(t, a) = (D_aX)⁻ᵀk_*`
  and the constant `amplitudeLabelSlope D L L L L`, `L = C D²⁴`. This contains (5.19).

## Relations

The tools are in `Euler.Torus.Amplification.LocalizedAmplitudeComparison`: the operator
`TorusEuler.fixedTransverseGenerator` of the equation in fixed coordinates, the comparison
`TorusEuler.weighted_near_label_difference_norm_le`, the perturbation of the coupling
`TorusEuler.localized_coupling_positive`, the Lipschitz bounds
`TorusEuler.exists_parent_coefficient_label_lipschitz`, and the two conditions (5.5) for the
first wave and for a later wave. The fixed plane is `TorusEuler.transversePlane`
(`Euler.Torus.Amplification.PhysicalGrowthPropagator`), and the wave vector is
`TorusEuler.labelWaveVector` (`Euler.Torus.Flow.LabelFlowGeometry`).

The record `SeedOn` is the input of the expansion. The smoothness and the parity of the seed are
in `Euler.Torus.Amplification.LocalizedSeedRegularity`. Its derivatives and the bound (5.22) are
in `Euler.Torus.Hierarchy.SeedDerivativeBudgets` and `Euler.Torus.Hierarchy.ParentSeedJetBudgets`.
The transverse estimate (5.21) is in `Euler.Torus.Hierarchy.TransverseBudgets`, which uses the
coframes and `exists_common_envelope_exponent` again. The induction calls
`exists_seedOn_of_parent_bounds` in `Euler.Torus.Induction.LaterWaveSelection` and
`firstWave_centerWaveOn` in `Euler.Torus.Induction.FirstStageAssembly`, and
`Euler.Torus.Amplification.LaterPhysicalAmplification` uses
`exists_laterWave_centerWaveOn_threshold` for the waves after the first.

## What stays open

Lemma 5.3 has three more parts, the estimates (5.20), (5.21) and (5.22) at every order. They are
not in this module. The seed is constructed at each label separately, and nothing is said here
about its regularity in the label. The bounds on the parent and the two conditions (5.5) are
hypotheses of `exists_seedOn_of_parent_bounds`; the induction supplies them. Three points differ
from the paper. The fixed plane is the subspace `k_*^⊥` of `ℝ³` with its norm, and not `ℝ²` with
a chosen basis. The weight is `|c(t)|` and not `γ(t) = λ^(3/4)|c(t)|`, which gives the same
ratios, and the normalization `max |c| = λ^(-3/4)` is not part of `CenterWaveOn`. The exponent
`A` of the radius depends on the constants of the bounds `‖∇ᵏU‖ ≤ R_n Dᵏ`. These bounds are
hypotheses here; the paper obtains them from Bernstein's inequality for the truncated parent.
-/

@[expose] public section

open ContinuousLinearMap Set MeasureTheory
open scoped ContDiff InnerProductSpace
open NormedSpace (normalize)

namespace TorusEuler.LocalizedAmplitude

/-- The positive center weight has a continuous derivative on the closed slab. -/
theorem norm_hasContinuous_derivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f df : ℝ → E} {I : Set ℝ}
    (hd : ∀ t ∈ I, HasDerivWithinAt f (df t) I t)
    (hdf : ContinuousOn df I) (hf₀ : ∀ t ∈ I, f t ≠ 0) :
    ∃ dg : ℝ → ℝ, ContinuousOn dg I ∧ ∀ t ∈ I,
      HasDerivWithinAt (fun u => ‖f u‖) (dg t) I t := by
  let g (t : ℝ) := ⟪f t, df t⟫_ℝ / ‖f t‖
  have hc := HasDerivWithinAt.continuousOn hd
  refine ⟨g, (hc.inner hdf).div hc.norm (fun t ht => norm_ne_zero_iff.mpr (hf₀ t ht)),
    fun t ht => ?_⟩
  have hn : 0 < ‖f t‖ := norm_pos_iff.mpr (hf₀ t ht)
  have h := (hd t ht).norm_sq.sqrt (show 0 < ‖f t‖ ^ 2 by positivity).ne'
  have hEq : (fun u => Real.sqrt (‖f u‖ ^ 2)) = fun u => ‖f u‖ :=
    funext fun u => Real.sqrt_sq (norm_nonneg _)
  rw [hEq, Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_deriv ?_
  dsimp [g]
  ring_nf

/-- Transfer the coordinate error to the physical seed. The last term is
the change of the moving transverse frame itself. -/
theorem physical_error_le_of_coordinates
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J J₀ : E →L[ℝ] V} {x y : E} {D L B d g : ℝ}
    (hJ : ‖J‖ ≤ D) (hΔJ : ‖J - J₀‖ ≤ L * d)
    (hy : ‖y‖ ≤ D * g) (hx : ‖x - y‖ ≤ B * d * g) :
    ‖J x - J₀ y‖ ≤ (D * B + L * D) * d * g := by
  have hD := (norm_nonneg _).trans hJ
  have hL := (norm_nonneg _).trans hΔJ
  have heq : J x - J₀ y = J (x - y) + (J - J₀) y := by
    rw [map_sub, sub_apply]
    abel
  rw [heq]
  calc
    _ ≤ ‖J (x - y)‖ + ‖(J - J₀) y‖ := norm_add_le _ _
    _ ≤ ‖J‖ * ‖x - y‖ + ‖J - J₀‖ * ‖y‖ :=
      add_le_add (J.le_opNorm _) ((J - J₀).le_opNorm _)
    _ ≤ D * (B * d * g) + (L * d) * (D * g) :=
      add_le_add (mul_le_mul hJ hx (norm_nonneg _) hD)
        (mul_le_mul hΔJ hy (norm_nonneg _) hL)
    _ = _ := by ring

/-- The transported wave vector changes at most proportionally to the inverse
coframe change and to the length of its initial covector. -/
theorem norm_relative_covector_error_le
    {G G₀ : Vec3 →L[ℝ] Vec3} {k : Vec3} {D L d : ℝ}
    (hΔ : ‖G - G₀‖ ≤ L * d) (hk : ‖k‖ ≤ D * ‖G₀.adjoint k‖) :
    ‖G.adjoint k - G₀.adjoint k‖ ≤ (L * D) * d * ‖G₀.adjoint k‖ := by
  have hL := (norm_nonneg _).trans hΔ
  have heq : G.adjoint k - G₀.adjoint k = (G - G₀).adjoint k := by
    rw [map_sub, sub_apply]
  rw [heq]
  calc
    _ ≤ ‖(G - G₀).adjoint‖ * ‖k‖ := (G - G₀).adjoint.le_opNorm _
    _ ≤ (L * d) * (D * ‖G₀.adjoint k‖) := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hΔ hk (norm_nonneg _) hL
    _ = _ := by ring


/-- Forward frame on the fixed transverse plane of the launch covector.

`coframeLift k F` is the restriction of `F` to the plane `k^⊥`. With `F` the deformation of the
flow and `k = k_*` it is the matrix `A_⊥` of Subsection 5.4 of the paper, except that the plane
`k_*^⊥` itself takes the place of `ℝ²` with a basis. If `G = F⁻¹`, it maps `k^⊥` onto the plane
perpendicular to `κ = Gᵀk`, in which the seed lies. -/
noncomputable def coframeLift (k : Vec3) (F : Vec3 →L[ℝ] Vec3) :
    transversePlane k →L[ℝ] Vec3 :=
  F.comp (transversePlane k).subtypeL

/-- Backward frame. Project onto the physical transverse plane first, then
apply the inverse deformation.

`coframePullback k G z` is the vector `G (Id - P_κ) z` of the plane `k^⊥`, where `κ = Gᵀk`. With
`G` the inverse of the deformation it is the matrix `A_⊥†` of Subsection 5.4 of the paper: by
`coframe_identities` it is a left inverse of the lift, and the lift after it is the projection
`Id - P_κ`. The outer orthogonal projection onto `k^⊥` in the definition changes nothing, since
`G (Id - P_κ) z` is already perpendicular to `k`. -/
noncomputable def coframePullback (k : Vec3) (G : Vec3 →L[ℝ] Vec3) :
    Vec3 →L[ℝ] transversePlane k :=
  (transversePlane k).orthogonalProjectionOnto.comp
    (G.comp (oscillatoryTransverseProjection (G.adjoint k)))

private theorem inverse_coframe_maps_projected (k : Vec3) (G : Vec3 →L[ℝ] Vec3) (z : Vec3) :
    G (oscillatoryTransverseProjection (G.adjoint k) z) ∈ transversePlane k := by
  change ⟪k, G (oscillatoryTransverseProjection (G.adjoint k) z)⟫_ℝ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left]
  by_cases hk : G.adjoint k = 0
  · simp [hk]
  · exact inner_oscillatoryTransverseProjection _ _ hk

private theorem coframePullback_coe (k : Vec3) (G : Vec3 →L[ℝ] Vec3) (z : Vec3) :
    (coframePullback k G z : Vec3) = G (oscillatoryTransverseProjection (G.adjoint k) z) := by
  exact congrArg Subtype.val
    ((transversePlane k).orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨_, inverse_coframe_maps_projected k G z⟩)

/-- These are the two identities for the frame and its projected inverse in
(5.18). The fixed plane carries its inherited Euclidean norm.

If `G F = Id` and `F G = Id`, then `coframePullback k G` after `coframeLift k F` is the identity
of the plane `k^⊥`, and `coframeLift k F` after `coframePullback k G` is the projection
`Id - P_κ` with `κ = Gᵀk`. In the paper these are `A_⊥†A_⊥ = Id` and `A_⊥A_⊥† = Id - P_κ`, stated
just before (5.18). Every use of the fixed coordinates rests on them. The proof evaluates both
sides on a vector; for `z` in `k^⊥` the vector `F z` is perpendicular to `κ`. -/
theorem coframe_identities (k : Vec3) {F G : Vec3 →L[ℝ] Vec3}
    (hGF : G.comp F = .id ℝ Vec3) (hFG : F.comp G = .id ℝ Vec3) :
    (coframePullback k G).comp (coframeLift k F) = .id ℝ (transversePlane k) ∧
      (coframeLift k F).comp (coframePullback k G) =
        oscillatoryTransverseProjection (G.adjoint k) := by
  have hleft (z : Vec3) : G (F z) = z :=
    congrArg (fun L : Vec3 →L[ℝ] Vec3 => L z) hGF
  have hright (z : Vec3) : F (G z) = z :=
    congrArg (fun L : Vec3 →L[ℝ] Vec3 => L z) hFG
  constructor
  · apply ContinuousLinearMap.ext
    intro z
    apply Subtype.ext
    change (coframePullback k G (F z) : Vec3) = z
    have hp : ⟪G.adjoint k, F z⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, hleft]
      exact z.property
    rw [coframePullback_coe, oscillatoryTransverseProjection_apply, hp, zero_div, zero_smul,
      sub_zero, hleft]
  · apply ContinuousLinearMap.ext
    intro z
    change F (coframePullback k G z : Vec3) = _
    rw [coframePullback_coe, hright]

/-- The lift to the fixed plane is a restriction of `F`, so its norm is at most `‖F‖`. -/
theorem norm_coframeLift_le (k : Vec3) (F : Vec3 →L[ℝ] Vec3) :
    ‖coframeLift k F‖ ≤ ‖F‖ :=
  (F.opNorm_comp_le _).trans
    ((mul_le_mul_of_nonneg_left (transversePlane k).norm_subtypeL_le (norm_nonneg F)).trans_eq
      (mul_one _))

/-- The map back to the fixed plane has norm at most `‖G‖`: it is `G` after a projection of
norm at most one. -/
theorem norm_coframePullback_le (k : Vec3) (G : Vec3 →L[ℝ] Vec3) :
    ‖coframePullback k G‖ ≤ ‖G‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖(coframePullback k G z : Vec3)‖ ≤ _
  rw [coframePullback_coe]
  refine (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg G))
  by_cases hk : G.adjoint k = 0
  · simp [hk, oscillatoryTransverseProjection_apply]
  · exact norm_oscillatoryTransverseProjection_le _ _ hk

/-- If `F` has the derivative `M F` at the time `t` within `I`, then its lift to the fixed plane
has the derivative `M` times the lift. This is `∂ₜA_⊥ = M A_⊥` in Subsection 5.4 of the paper. -/
theorem coframeLift_hasDerivWithinAt (k : Vec3) {F M : ℝ → Vec3 →L[ℝ] Vec3}
    {I : Set ℝ} {t : ℝ} (hF : HasDerivWithinAt F ((M t).comp (F t)) I t) :
    HasDerivWithinAt (fun u => coframeLift k (F u))
      ((M t).comp (coframeLift k (F t))) I t := by
  let L := (compL ℝ (transversePlane k) Vec3 Vec3).flip (transversePlane k).subtypeL
  exact L.hasFDerivAt.comp_hasDerivWithinAt (E := transversePlane k →L[ℝ] Vec3) t hF

/-- If `G` is continuous in time on `I` and `Gᵀk` does not vanish there, then the map back to
the fixed plane, `t ↦ coframePullback k (G t)`, is continuous on `I`. -/
theorem coframePullback_continuousOn (k : Vec3) {G : ℝ → Vec3 →L[ℝ] Vec3}
    {I : Set ℝ} (hG : ContinuousOn G I) (hk : ∀ t ∈ I, (G t).adjoint k ≠ 0) :
    ContinuousOn (fun t => coframePullback k (G t)) I := by
  have hAdj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3)).continuous
  have hκ : ContinuousOn (fun t => (G t).adjoint k) I :=
    (hAdj.comp_continuousOn hG).clm_apply continuousOn_const
  exact continuousOn_const.clm_comp
    (hG.clm_comp (continuousOn_oscillatoryTransverseProjection hκ hk))

/-- The lifts of two operators `F` and `F₀` to the fixed plane differ in norm by at most
`‖F - F₀‖`. -/
theorem norm_coframeLift_sub_le (k : Vec3) (F F₀ : Vec3 →L[ℝ] Vec3) :
    ‖coframeLift k F - coframeLift k F₀‖ ≤ ‖F - F₀‖ := by
  convert norm_coframeLift_le k (F - F₀) using 1
  rw [coframeLift, coframeLift, coframeLift, ContinuousLinearMap.sub_comp]

/-- The maps back to the fixed plane for two operators `G` and `G₀` differ in norm by at most
`‖G - G₀‖ + ‖G₀‖ ‖P - P₀‖`, where `P` and `P₀` are the projections onto the planes
perpendicular to `Gᵀk` and to `G₀ᵀk`. -/
theorem norm_coframePullback_sub_le (k : Vec3) (G G₀ : Vec3 →L[ℝ] Vec3) :
    ‖coframePullback k G - coframePullback k G₀‖ ≤
      ‖G - G₀‖ + ‖G₀‖ *
        ‖oscillatoryTransverseProjection (G.adjoint k) -
          oscillatoryTransverseProjection (G₀.adjoint k)‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  let P := oscillatoryTransverseProjection (G.adjoint k)
  let P₀ := oscillatoryTransverseProjection (G₀.adjoint k)
  have heq : G (P z) - G₀ (P₀ z) = (G - G₀) (P z) + G₀ ((P - P₀) z) := by
    rw [sub_apply, sub_apply, map_sub]
    abel
  have hp : ‖P z‖ ≤ ‖z‖ := by
    by_cases hk : G.adjoint k = 0
    · simp [P, hk, oscillatoryTransverseProjection_apply]
    · exact norm_oscillatoryTransverseProjection_le _ _ hk
  change ‖(coframePullback k G z : Vec3) - (coframePullback k G₀ z : Vec3)‖ ≤ _
  rw [coframePullback_coe, coframePullback_coe]
  change ‖G (P z) - G₀ (P₀ z)‖ ≤ (‖G - G₀‖ + ‖G₀‖ * ‖P - P₀‖) * ‖z‖
  rw [heq, add_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add
    (((G - G₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))
    ((G₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((P - P₀).le_opNorm _)
      (norm_nonneg _))))


private theorem norm_comp_sub_comp_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A A₀ : F →L[ℝ] G) (B B₀ : E →L[ℝ] F) :
    ‖A.comp B - A₀.comp B₀‖ ≤ ‖A - A₀‖ * ‖B‖ + ‖A₀‖ * ‖B - B₀‖ := by
  have heq : A.comp B - A₀.comp B₀ = (A - A₀).comp B + A₀.comp (B - B₀) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

/-- The fixed-coordinate generator varies at most by the sum of the frame,
matrix, and inverse-frame errors, multiplied by the two other norm bounds. -/
theorem norm_fixedTransverseGenerator_sub_le
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {M M₀ : Vec3 →L[ℝ] Vec3} {J J₀ : S →L[ℝ] Vec3} {R R₀ : Vec3 →L[ℝ] S}
    {D : ℝ} (hD : 0 ≤ D)
    (hM : ‖M‖ ≤ D) (hM₀ : ‖M₀‖ ≤ D) (hJ : ‖J‖ ≤ D) (hR₀ : ‖R₀‖ ≤ D) :
    ‖fixedTransverseGenerator M J R - fixedTransverseGenerator M₀ J₀ R₀‖ ≤
      2 * D ^ 2 * (‖J - J₀‖ + ‖R - R₀‖ + ‖M - M₀‖) := by
  have hMJ : ‖M.comp J‖ ≤ D * D :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hM hJ (norm_nonneg _) hD)
  have hΔMJ : ‖M.comp J - M₀.comp J₀‖ ≤ ‖M - M₀‖ * D + D * ‖J - J₀‖ :=
    (norm_comp_sub_comp_le M M₀ J J₀).trans (add_le_add
      (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hM₀ (norm_nonneg _)))
  have h := (norm_comp_sub_comp_le R R₀ (M.comp J) (M₀.comp J₀)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hMJ (norm_nonneg _))
      (mul_le_mul hR₀ hΔMJ (norm_nonneg _) hD))
  rw [fixedTransverseGenerator, fixedTransverseGenerator, ← smul_sub, norm_smul]
  rw [show ‖(-2 : ℝ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

/-- Label Lipschitz bound for the fixed-coordinate generator.

It is the number `2 D² (LF + LG + D LP + LM)`, where `D` bounds the norms of the deformation,
its inverse and the gradient, and `LF`, `LG`, `LM`, `LP` are their Lipschitz constants in the
label and the one of the transverse projection (`norm_coframe_fixedGenerator_sub_le`). -/
def generatorLabelSlope (D LF LG LM LP : ℝ) : ℝ :=
  2 * D ^ 2 * (LF + (LG + D * LP) + LM)

/-- The physical label error includes both Duhamel terms and the frame change.

It is the number `D (D³ (LG + D LP) + e D⁷ g) + LF D` with `g = generatorLabelSlope D LF LG LM LP`.
The seed of `SeedOn` differs from the seed at the origin by at most this number times `‖a‖`
times the size of the seed at the origin (`exists_seedOn_of_coframe_bounds`). -/
noncomputable def amplitudeLabelSlope (D LF LG LM LP : ℝ) : ℝ :=
  D * (D ^ 3 * (LG + D * LP) + Real.exp 1 * (D ^ 3) ^ 2 * D *
    generatorLabelSlope D LF LG LM LP) + LF * D

/-- The common sensitivity of the amplitude, covector and material gradient.

It is the maximum of `amplitudeLabelSlope D LF LG LM LP`, `LG D` and `LM`. Times `‖a‖` it bounds
the relative changes of the seed and of the wave vector and the change of the gradient between
the label `a` and the origin. -/
noncomputable def nearLabelSlope (D LF LG LM LP : ℝ) : ℝ :=
  max (amplitudeLabelSlope D LF LG LM LP) (max (LG * D) LM)

/-- The Lipschitz bound for the operator of the seed equation in the fixed coordinates of two
coframes. Let `‖F‖, ‖G₀‖, ‖M‖, ‖M₀‖ ≤ D`, `‖F - F₀‖ ≤ LF d`, `‖G - G₀‖ ≤ LG d`, `‖M - M₀‖ ≤ LM d`,
and let the projections onto the planes perpendicular to `Gᵀk` and to `G₀ᵀk` differ by at most
`LP d`. Then the operators `fixedTransverseGenerator` built from `(M, F, G)` and from
`(M₀, F₀, G₀)` differ in norm by at most `generatorLabelSlope D LF LG LM LP * d`. -/
theorem norm_coframe_fixedGenerator_sub_le
    (k : Vec3) {F F₀ G G₀ M M₀ : Vec3 →L[ℝ] Vec3} {D LF LG LM LP d : ℝ}
    (hD : 0 ≤ D)
    (hF : ‖F‖ ≤ D) (hG₀ : ‖G₀‖ ≤ D) (hM : ‖M‖ ≤ D) (hM₀ : ‖M₀‖ ≤ D)
    (hFdiff : ‖F - F₀‖ ≤ LF * d) (hGdiff : ‖G - G₀‖ ≤ LG * d)
    (hMdiff : ‖M - M₀‖ ≤ LM * d)
    (hPdiff : ‖oscillatoryTransverseProjection (G.adjoint k) -
      oscillatoryTransverseProjection (G₀.adjoint k)‖ ≤ LP * d) :
    ‖fixedTransverseGenerator M (coframeLift k F) (coframePullback k G) -
      fixedTransverseGenerator M₀ (coframeLift k F₀) (coframePullback k G₀)‖ ≤
        generatorLabelSlope D LF LG LM LP * d := by
  have hp : ‖coframePullback k G - coframePullback k G₀‖ ≤ (LG + D * LP) * d := by
    refine (norm_coframePullback_sub_le k G G₀).trans ((add_le_add hGdiff
      (mul_le_mul hG₀ hPdiff (norm_nonneg _) hD)).trans_eq ?_)
    ring
  have hf := (norm_coframeLift_sub_le k F F₀).trans hFdiff
  have h := norm_fixedTransverseGenerator_sub_le (J₀ := coframeLift k F₀)
    (R := coframePullback k G) hD hM hM₀
    ((norm_coframeLift_le k F).trans hF) ((norm_coframePullback_le k G₀).trans hG₀)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hp) hMdiff)
    (by positivity)).trans_eq ?_)
  dsimp only [generatorLabelSlope]
  ring

/-- The center covector has a nonzero length and controls the launch covector. -/
theorem coframe_covector_nonzero_and_norm_le (k : Vec3) (hk : k ≠ 0)
    {F G : Vec3 →L[ℝ] Vec3} {D : ℝ}
    (hGF : G.comp F = .id ℝ Vec3) (hF : ‖F‖ ≤ D) :
    G.adjoint k ≠ 0 ∧ ‖k‖ ≤ D * ‖G.adjoint k‖ := by
  have hAdj : F.adjoint (G.adjoint k) = k := by
    change (F.adjoint.comp G.adjoint) k = k
    rw [← adjoint_comp, hGF, adjoint_id, ContinuousLinearMap.id_apply]
  constructor
  · intro h
    have heq : (0 : Vec3) = k := by rwa [h, map_zero] at hAdj
    exact hk heq.symm
  · calc
      ‖k‖ = ‖F.adjoint (G.adjoint k)‖ := by rw [hAdj]
      _ ≤ ‖F.adjoint‖ * ‖G.adjoint k‖ := F.adjoint.le_opNorm _
      _ ≤ D * ‖G.adjoint k‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right hF (norm_nonneg _)


/-- The spatially localized seed with projected activation data and the
quantitative conclusions of (5.19).

`SeedOn M κ center t₀ T ell D C` is a record for a seed `amplitude t a` over the gradient
`M t a` and the wave vector `κ t a`, functions of the time and the label, with `center` the seed
at the origin. Its fields say, on `[t₀, T]`: `at_center`, the seed at the label `0` is `center`;
`activation`, at the time `t₀` the seed is the projection of `center t₀` onto the plane
perpendicular to `κ t₀ a`, which is (5.4) of the paper; `equation`, at every label the seed
solves the seed equation (3.2); `transverse`, it is perpendicular to `κ`; `near`, for
`‖a‖ ≤ 2 ell` it satisfies `‖𝐚(t, a) - c(t)‖ ≤ C ‖a‖ ‖c(t)‖`, `‖c‖ / 2 ≤ ‖𝐚‖ ≤ 2 ‖c‖`,
`(2 D)⁻¹ ‖κ(t, 0)‖ ‖c(t)‖ ≤ κ·M𝐚`, `0 < κ·M𝐚` and `(8 D)⁻¹ ≤ κ·M𝐚 / (‖κ‖ ‖𝐚‖)`. Here `𝐚` is the
seed, `c` is `center`, and `κ`, `M`, `𝐚` are taken at `(t, a)` where no argument is written.

The upper bound `‖𝐚‖ ≤ 2 ‖c‖` and the sign `0 < κ·M𝐚` are (5.19) of Lemma 5.3. The record is the
input of the expansion over a parent; `exists_seedOn_of_parent_bounds` constructs it. -/
structure SeedOn (M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3) (κ : ℝ → Vec3 → Vec3)
    (center : ℝ → Vec3) (t₀ T ell D C : ℝ) where
  amplitude : ℝ → Vec3 → Vec3
  at_center : EqOn (fun t => amplitude t 0) center (Icc t₀ T)
  activation : ∀ a, amplitude t₀ a = oscillatoryTransverseProjection (κ t₀ a) (center t₀)
  equation : ∀ a t, t ∈ Icc t₀ T → HasDerivWithinAt (fun u => amplitude u a)
    (affineWaveAmplitudeOperator (M t a) (κ t a) (amplitude t a)) (Icc t₀ T) t
  transverse : ∀ a t, t ∈ Icc t₀ T → ⟪κ t a, amplitude t a⟫_ℝ = 0
  near : ∀ a, ‖a‖ ≤ 2 * ell → ∀ t ∈ Icc t₀ T,
    ‖amplitude t a - center t‖ ≤ C * ‖a‖ * ‖center t‖ ∧
    (‖center t‖ / 2 ≤ ‖amplitude t a‖ ∧ ‖amplitude t a‖ ≤ 2 * ‖center t‖) ∧
    (2 * D)⁻¹ * (‖κ t 0‖ * ‖center t‖) ≤ ⟪κ t a, M t a (amplitude t a)⟫_ℝ ∧
    0 < ⟪κ t a, M t a (amplitude t a)⟫_ℝ ∧
    (8 * D)⁻¹ ≤ ⟪κ t a, M t a (amplitude t a)⟫_ℝ / (‖κ t a‖ * ‖amplitude t a‖)

/-- Duhamel in the fixed transverse plane constructs and controls the same
physical seed as the original moving-plane equation.

Let `F`, `G`, `M` be operators that depend on the time and the label, with `∂ₜF = M F` on
`[t₀, T]`, `G` and `M` continuous in time, `G F = F G = Id` and `‖F‖, ‖G‖, ‖M‖ ≤ D`, where
`D ≥ 1` and `0 ≤ T - t₀ ≤ 1`. Let `k ≠ 0` and `κ(t, a) = G(t, a)ᵀ k`. Suppose `F`, `G`, `M` and
the projection onto `κ^⊥` differ between a label `a` and the origin by at most `LF ‖a‖`,
`LG ‖a‖`, `LM ‖a‖` and `LP ‖a‖`. At the origin let `center` be nonzero, perpendicular to
`κ(t, 0)` and a solution of the seed equation, and let the two conditions (5.5) of the paper
hold with the constant `D` and the weight `‖center‖`. Finally let
`D³ generatorLabelSlope D LF LG LM LP (2 ell) ≤ 1` and
`nearLabelSlope D LF LG LM LP (2 ell) ≤ (8 D²)⁻¹`. Then there is a seed with the properties
`SeedOn` for `M`, `κ`, `center`, the radius `ell`, the constant `D` and the Lipschitz constant
`amplitudeLabelSlope D LF LG LM LP`.

This is the first assertion of Lemma 5.3 for abstract coefficients;
`exists_seedOn_of_parent_bounds` applies it to the flow of a parent. The proof solves
`x' = -2 R M J x` at each label from the value `R (center t₀)`, with `J` and `R` the lift and the
map back, and takes `J x` as the seed. At the origin it is `center` by uniqueness. The
difference of the coordinates at `a` and at the origin is bounded by
`weighted_near_label_difference_norm_le`, with the factor `D³` of
`weighted_fixedTransverse_forward`, and `localized_coupling_positive` gives the sign. -/
theorem exists_seedOn_of_coframe_bounds
    {F G M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {center : ℝ → Vec3}
    {k : Vec3} {t₀ T D ell LF LG LM LP : ℝ}
    (hk : k ≠ 0) (hT : t₀ ≤ T) (hT₁ : T - t₀ ≤ 1) (hD : 1 ≤ D)
    (hF : ∀ a t, t ∈ Icc t₀ T →
      HasDerivWithinAt (fun u => F u a) ((M t a).comp (F t a)) (Icc t₀ T) t)
    (hG : ∀ a, ContinuousOn (fun t => G t a) (Icc t₀ T))
    (hM : ∀ a, ContinuousOn (fun t => M t a) (Icc t₀ T))
    (hInv : ∀ a t, t ∈ Icc t₀ T →
      (G t a).comp (F t a) = .id ℝ Vec3 ∧ (F t a).comp (G t a) = .id ℝ Vec3)
    (hNorm : ∀ a t, t ∈ Icc t₀ T → ‖F t a‖ ≤ D ∧ ‖G t a‖ ≤ D ∧ ‖M t a‖ ≤ D)
    (hLip : ∀ a t, t ∈ Icc t₀ T →
      ‖F t a - F t 0‖ ≤ LF * ‖a‖ ∧ ‖G t a - G t 0‖ ≤ LG * ‖a‖ ∧
      ‖M t a - M t 0‖ ≤ LM * ‖a‖ ∧
      ‖oscillatoryTransverseProjection ((G t a).adjoint k) -
        oscillatoryTransverseProjection ((G t 0).adjoint k)‖ ≤ LP * ‖a‖)
    (hL : 0 ≤ LF ∧ 0 ≤ LG ∧ 0 ≤ LM ∧ 0 ≤ LP)
    (hCenter : ∀ t ∈ Icc t₀ T, center t ≠ 0 ∧
      ⟪(G t 0).adjoint k, center t⟫_ℝ = 0 ∧
      HasDerivWithinAt center
        (affineWaveAmplitudeOperator (M t 0) ((G t 0).adjoint k) (center t)) (Icc t₀ T) t)
    (hStable : ∀ z : ℝ → Vec3,
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt z
        (affineWaveAmplitudeOperator (M t 0) ((G t 0).adjoint k) (z t)) (Icc t₀ T) t) →
      (∀ t ∈ Icc t₀ T, ⟪(G t 0).adjoint k, z t⟫_ℝ = 0) →
      ∀ {u v : ℝ}, u ∈ Icc t₀ T → v ∈ Icc t₀ T → u ≤ v →
        ‖z v‖ / ‖center v‖ ≤ D * (‖z u‖ / ‖center u‖))
    (hCoupling : ∀ t ∈ Icc t₀ T,
      D⁻¹ * (‖(G t 0).adjoint k‖ * ‖center t‖) ≤ ⟪(G t 0).adjoint k, M t 0 (center t)⟫_ℝ)
    (hSmall : D ^ 3 * generatorLabelSlope D LF LG LM LP * (2 * ell) ≤ 1)
    (hNear : nearLabelSlope D LF LG LM LP * (2 * ell) ≤ (8 * D ^ 2)⁻¹) :
    Nonempty (SeedOn M (fun t a => (G t a).adjoint k) center t₀ T ell D
      (amplitudeLabelSlope D LF LG LM LP)) := by
  let κ (t : ℝ) (a : Vec3) := (G t a).adjoint k
  let J (t : ℝ) (a : Vec3) := coframeLift k (F t a)
  let R (t : ℝ) (a : Vec3) := coframePullback k (G t a)
  let A (t : ℝ) (a : Vec3) := fixedTransverseGenerator (M t a) (J t a) (R t a)
  let g (t : ℝ) := ‖center t‖
  let K : ℝ := D ^ 3
  let LA := generatorLabelSlope D LF LG LM LP
  let LR := LG + D * LP
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hLJ : 0 ≤ LF := hL.1
  have hLG : 0 ≤ LG := hL.2.1
  have hLM : 0 ≤ LM := hL.2.2.1
  have hLP : 0 ≤ LP := hL.2.2.2
  have hLA : 0 ≤ LA := by dsimp only [LA, generatorLabelSlope]; positivity
  have hLR : 0 ≤ LR := by dsimp only [LR]; positivity
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr hT
  -- the wave vector does not vanish, and `‖k‖ ≤ D ‖κ‖`
  have hn (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) :
      κ t a ≠ 0 ∧ ‖k‖ ≤ D * ‖κ t a‖ :=
    coframe_covector_nonzero_and_norm_le k hk (hInv a t ht).1 (hNorm a t ht).1
  have hκc (a : Vec3) : ContinuousOn (fun t => κ t a) (Icc t₀ T) := by
    have hAdj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3)).continuous
    exact (hAdj.comp_continuousOn (hG a)).clm_apply continuousOn_const
  -- the two identities of the fixed coordinates, the equation `∂ₜJ = M J` and the norms
  have hId (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) :
      (R t a).comp (J t a) = .id ℝ (transversePlane k) ∧
      (J t a).comp (R t a) = oscillatoryTransverseProjection (κ t a) :=
    coframe_identities k (hInv a t ht).1 (hInv a t ht).2
  have hJ (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) :
      HasDerivWithinAt (fun u => J u a) ((M t a).comp (J t a)) (Icc t₀ T) t :=
    coframeLift_hasDerivWithinAt k (F := fun u => F u a) (M := fun u => M u a) (hF a t ht)
  have hJnorm (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) : ‖J t a‖ ≤ D :=
    (norm_coframeLift_le k _).trans (hNorm a t ht).1
  have hRnorm (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) : ‖R t a‖ ≤ D :=
    (norm_coframePullback_le k _).trans (hNorm a t ht).2.1
  -- the operator `A` of the equation in fixed coordinates is continuous in time, and its
  -- difference between the label `a` and the origin is at most `LA ‖a‖`
  have hAc (a : Vec3) : ContinuousOn (fun t => A t a) (Icc t₀ T) :=
    continuousOn_fixedTransverseGenerator (hM a) (HasDerivWithinAt.continuousOn (hJ a))
      (coframePullback_continuousOn k (hG a) (fun t ht => (hn a t ht).1))
  have hChange (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) :
      ‖A t a - A t 0‖ ≤ LA * ‖a‖ := by
    obtain ⟨hFa, hGa, hMa, hPa⟩ := hLip a t ht
    exact norm_coframe_fixedGenerator_sub_le k hD₀
      (hNorm a t ht).1 (hNorm 0 t ht).2.1 (hNorm a t ht).2.2 (hNorm 0 t ht).2.2
      hFa hGa hMa hPa
  have hPhysical (a : Vec3) : ContinuousOn
      (fun t => affineWaveAmplitudeOperator (M t a) (κ t a)) (Icc t₀ T) :=
    continuousOn_affineWaveAmplitudeOperator (hM a) (hκc a) (fun t ht => (hn a t ht).1)
  -- the weight `g = ‖center‖` is positive and has a continuous derivative
  have hgc (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < g t := norm_pos_iff.mpr (hCenter t ht).1
  have hdCenter (t : ℝ) (ht : t ∈ Icc t₀ T) :
      HasDerivWithinAt center (affineWaveAmplitudeOperator (M t 0) (κ t 0) (center t))
        (Icc t₀ T) t := (hCenter t ht).2.2
  obtain ⟨dg, hdg, hg⟩ := norm_hasContinuous_derivative hdCenter
    ((hPhysical 0).clm_apply (HasDerivWithinAt.continuousOn hdCenter))
    (fun t ht => (hCenter t ht).1)
  -- the first condition at the origin, in fixed coordinates, with the factor `K = D³`
  have hStable' (z : ℝ → transversePlane k)
      (hz : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z (A t 0 (z t)) (Icc t₀ T) t)
      (u : ℝ) (hu : u ∈ Icc t₀ T) (v : ℝ) (hv : v ∈ Icc u T) :
      ‖z v‖ / g v ≤ K * (‖z u‖ / g u) := by
    have hv' : v ∈ Icc t₀ T := ⟨hu.1.trans hv.1, hv.2⟩
    have h := weighted_fixedTransverse_forward hD₀ hD₀ (fun t ht => (hn 0 t ht).1)
      hgc (fun t ht => (hId 0 t ht).1) (fun t ht => (hId 0 t ht).2)
      (hJ 0) (hJnorm 0) (hRnorm 0) hStable z hz hu hv' hv.1
    simpa only [K, show D ^ 3 = D * D * D by ring] using h
  -- solve the equation in fixed coordinates at each label; the seed is `V = J x`
  have hexists (a : Vec3) : ∃ z : ℝ → transversePlane k,
      z t₀ = R t₀ a (center t₀) ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt z (A t a (z t)) (Icc t₀ T) t :=
    linearODE_exists_Icc_of_mem ht₀ (hAc a) (R t₀ a (center t₀))
  choose x hx₀ hx using hexists
  let V (t : ℝ) (a : Vec3) := J t a (x a t)
  have hV (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) :
      HasDerivWithinAt (fun u => V u a) (affineWaveAmplitudeOperator (M t a) (κ t a) (V t a))
        (Icc t₀ T) t :=
    hasDerivWithinAt_fixedTransverse_lift (hId a t ht).2 (hJ a t ht) (hx a t ht)
  have hV₀ (a : Vec3) : V t₀ a = oscillatoryTransverseProjection (κ t₀ a) (center t₀) := by
    change J t₀ a (x a t₀) = _
    rw [hx₀ a]
    exact DFunLike.congr_fun (hId a t₀ ht₀).2 (center t₀)
  -- at the origin the seed is `center`, by uniqueness for the seed equation
  have hVCenter : EqOn (fun t => V t 0) center (Icc t₀ T) := by
    apply linearODE_unique_of_mem ordConnected_Icc ht₀ (hPhysical 0) (hV 0) hdCenter
    rw [hV₀, oscillatoryTransverseProjection_apply, (hCenter t₀ ht₀).2.1, zero_div,
      zero_smul, sub_zero]
  refine ⟨⟨V, hVCenter, hV₀, hV, fun a t ht => ?_, fun a ha t ht => ?_⟩⟩
  · exact inner_fixedTransverse_lift_eq_zero (hn a t ht).1 (hId a t ht).1 (hId a t ht).2 (x a t)
  · have hd : 0 ≤ LA * ‖a‖ := mul_nonneg hLA (norm_nonneg _)
    have hSmall' : K * (LA * ‖a‖) ≤ 1 := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left ha (mul_nonneg hK hLA)).trans hSmall
    -- compare the coordinates at the label `a` and at the origin
    have herr := weighted_near_label_difference_norm_le hK hd hT₁ hSmall'
      (hAc 0) (hAc a) (hChange a) hgc hg hdg hStable' (hx a) (hx 0) ht
    have hInit : ‖x a t₀‖ / g t₀ ≤ D := by
      rw [hx₀ a]
      exact (div_le_iff₀ (hgc t₀ ht₀)).mpr ((R t₀ a).le_of_opNorm_le (hRnorm a t₀ ht₀) _)
    have hΔ : ‖x a t₀ - x 0 t₀‖ / g t₀ ≤ LR * ‖a‖ := by
      rw [hx₀ a, hx₀ 0, ← sub_apply]
      apply (div_le_iff₀ (hgc t₀ ht₀)).mpr
      obtain ⟨_, hGa, _, hPa⟩ := hLip a t₀ ht₀
      have hRΔ : ‖R t₀ a - R t₀ 0‖ ≤ LR * ‖a‖ := by
        refine (norm_coframePullback_sub_le k _ _).trans
          ((add_le_add hGa (mul_le_mul (hNorm 0 t₀ ht₀).2.1 hPa (norm_nonneg _) hD₀)).trans_eq ?_)
        dsimp only [LR]
        ring
      exact (R t₀ a - R t₀ 0).le_of_opNorm_le hRΔ (center t₀)
    have hCoord : ‖x a t - x 0 t‖ ≤
        (K * LR + Real.exp 1 * K ^ 2 * D * LA) * ‖a‖ * g t := by
      apply (div_le_iff₀ (hgc t ht)).mp
      calc
        _ ≤ K * (‖x a t₀ - x 0 t₀‖ / g t₀) +
            Real.exp 1 * K ^ 2 * (‖x a t₀‖ / g t₀) * (LA * ‖a‖) := herr
        _ ≤ K * (LR * ‖a‖) + Real.exp 1 * K ^ 2 * D * (LA * ‖a‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hΔ hK) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInit (by positivity)) hd)
        _ = _ := by ring
    have hy : ‖x 0 t‖ ≤ D * g t := by
      have h := DFunLike.congr_fun (hId 0 t ht).1 (x 0 t)
      change R t 0 (V t 0) = x 0 t at h
      rw [show V t 0 = center t from hVCenter ht] at h
      rw [← h]
      exact (R t 0).le_of_opNorm_le (hRnorm 0 t ht) (center t)
    -- back from the coordinates to the seed
    have hPhysicalErr : ‖V t a - center t‖ ≤ amplitudeLabelSlope D LF LG LM LP * ‖a‖ * g t := by
      rw [← (show V t 0 = center t from hVCenter ht)]
      exact physical_error_le_of_coordinates (hJnorm a t ht)
        ((norm_coframeLift_sub_le k _ _).trans (hLip a t ht).1) hy hCoord
    let L := nearLabelSlope D LF LG LM LP
    let δ := L * ‖a‖
    have hLe₁ : amplitudeLabelSlope D LF LG LM LP ≤ L := le_max_left _ _
    have hLe₂ : LG * D ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hLe₃ : LM ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have hL₀ : 0 ≤ L := hLM.trans hLe₃
    have hδ : δ ≤ (8 * D ^ 2)⁻¹ :=
      (mul_le_mul_of_nonneg_left ha hL₀).trans hNear
    -- the relative changes of the wave vector and of the seed and the change of the gradient
    -- are at most `δ`, so the coupling keeps its sign
    have hKΔ : ‖κ t a - κ t 0‖ ≤ δ * ‖κ t 0‖ :=
      (norm_relative_covector_error_le (hLip a t ht).2.1 (hn 0 t ht).2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLe₂ (norm_nonneg _)) (norm_nonneg _))
    have hVΔ : ‖V t a - center t‖ ≤ δ * g t := hPhysicalErr.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLe₁ (norm_nonneg _)) (norm_nonneg _))
    have hMΔ : ‖M t a - M t 0‖ ≤ δ := (hLip a t ht).2.2.1.trans
      (mul_le_mul_of_nonneg_right hLe₃ (norm_nonneg _))
    obtain ⟨hSpeed, _, hRaw, hPos, hNu⟩ := localized_coupling_positive hD
      (mul_nonneg hL₀ (norm_nonneg _)) hδ (hNorm a t ht).2.2
      (norm_pos_iff.mpr (hn 0 t ht).1) (hgc t ht) hKΔ hVΔ hMΔ (hCoupling t ht)
    exact ⟨hPhysicalErr, hSpeed, hRaw, hPos, hNu⟩


/-- One absolute envelope exponent enforces both the fixed-coordinate
Duhamel perturbation budget and the physical coupling budget.

For `c ≥ 0` there is a natural number `A ≥ 3` such that, for `D ≥ 2`, `0 ≤ ell ≤ D^(-A)` and
`L = c D²⁴`: `D³ generatorLabelSlope D L L L L (2 ell) ≤ 1` and
`nearLabelSlope D L L L L (2 ell) ≤ (8 D²)⁻¹`. These are the two smallness conditions of
`exists_seedOn_of_coframe_bounds` when the four Lipschitz constants are `c D²⁴`. In the paper
this is the choice of the radius `ℓ_*` of the envelope as a negative power of `D`
(Subsection 5.1). The exponent `A` depends on `c` only. The proof bounds
`D³ generatorLabelSlope D L L L L` and `nearLabelSlope D L L L L` by `(11 + 8e) c D³⁵` and
applies `exists_envelopeExponent_for_label_error`. -/
theorem exists_common_envelope_exponent (c : ℝ) (hc : 0 ≤ c) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ {D ell : ℝ}, 2 ≤ D → 0 ≤ ell → ell ≤ (D ^ A)⁻¹ →
      let L := c * D ^ 24
      D ^ 3 * generatorLabelSlope D L L L L * (2 * ell) ≤ 1 ∧
        nearLabelSlope D L L L L * (2 * ell) ≤ (8 * D ^ 2)⁻¹ := by
  let C := (11 + 8 * Real.exp 1) * c
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨A, hA, hRadius⟩ := exists_envelopeExponent_for_label_error C (1 / 8)
    hC (by norm_num) 35 2
  refine ⟨A, hA, ?_⟩
  intro D ell hD hell hEll
  let L := c * D ^ 24
  let g := generatorLabelSlope D L L L L
  let a := amplitudeLabelSlope D L L L L
  let n := nearLabelSlope D L L L L
  change D ^ 3 * g * (2 * ell) ≤ 1 ∧ n * (2 * ell) ≤ (8 * D ^ 2)⁻¹
  have hD₀ : 0 ≤ D := by linarith
  have hD₁ : 1 ≤ D := by linarith
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLd : L ≤ D * L := le_mul_of_one_le_left hL hD₁
  -- the slope of the generator is at most `8 D³ L`
  have hG : g ≤ 8 * D ^ 3 * L := by
    dsimp only [g, generatorLabelSlope]
    have h := show L + (L + D * L) + L ≤ 4 * (D * L) by linarith
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * D ^ 2)).trans_eq (by ring)
  have hD5 : D ^ 5 ≤ D ^ 11 := pow_le_pow_right₀ hD₁ (by norm_num)
  have hD6 : D ^ 6 ≤ D ^ 11 := pow_le_pow_right₀ hD₁ (by norm_num)
  have hD11 : D ≤ D ^ 11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hD₁ (show (1 : ℕ) ≤ 11 by norm_num)
  have hDL : D * L ≤ D ^ 11 * L := mul_le_mul_of_nonneg_right hD11 hL
  have hBase : 0 ≤ D ^ 11 * L := by positivity
  -- the slope of the amplitude is at most `(3 + 8e) D¹¹ L`
  have hAmp : a ≤ (3 + 8 * Real.exp 1) * (D ^ 11 * L) := by
    have h1 : D ^ 3 * (L + D * L) ≤ D ^ 3 * (2 * (D * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hD₀ _)
    have h2 : Real.exp 1 * (D ^ 3) ^ 2 * D * g ≤
        Real.exp 1 * (D ^ 3) ^ 2 * D * (8 * D ^ 3 * L) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    calc
      a ≤ D * (D ^ 3 * (2 * (D * L)) +
          Real.exp 1 * (D ^ 3) ^ 2 * D * (8 * D ^ 3 * L)) + L * D := by
        dsimp only [a, amplitudeLabelSlope, g]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD₀) le_rfl
      _ = 2 * (D ^ 5 * L) + 8 * Real.exp 1 * (D ^ 11 * L) + D * L := by ring
      _ ≤ 2 * (D ^ 11 * L) + 8 * Real.exp 1 * (D ^ 11 * L) + D ^ 11 * L := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hD5 hL) (by norm_num)) le_rfl) hDL
      _ = (3 + 8 * Real.exp 1) * (D ^ 11 * L) := by ring
  -- the two slopes of the statement, `D³ g` and `n`, are at most `C D³⁵`
  have hCoeff : (11 + 8 * Real.exp 1) * (D ^ 11 * L) = C * D ^ 35 := by
    dsimp only [C, L]
    ring
  have hFgen : D ^ 3 * g ≤ C * D ^ 35 := by
    rw [← hCoeff]
    calc
      _ ≤ D ^ 3 * (8 * D ^ 3 * L) := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = 8 * (D ^ 6 * L) := by ring
      _ ≤ 8 * (D ^ 11 * L) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hD6 hL) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 1]) hBase
  have hFnear : n ≤ C * D ^ 35 := by
    rw [← hCoeff]
    dsimp only [n, nearLabelSlope]
    refine max_le (hAmp.trans (mul_le_mul_of_nonneg_right (by linarith) hBase)) ?_
    have hUpper : D ^ 11 * L ≤ (11 + 8 * Real.exp 1) * (D ^ 11 * L) :=
      le_mul_of_one_le_left hBase (by linarith [Real.exp_pos 1])
    have hLD : L * D ≤ D ^ 11 * L := by simpa only [mul_comm L D] using hDL
    exact max_le (hLD.trans hUpper) ((hLd.trans hDL).trans hUpper)
  -- by the choice of `A`, `C D³⁵ (2 ell) ≤ (8 D²)⁻¹`, and this is at most one
  have hr := hRadius hD hEll
  have hReq : (1 / 8 : ℝ) * (D ^ 2)⁻¹ = (8 * D ^ 2)⁻¹ := by field_simp
  rw [hReq] at hr
  have hInv : (8 * D ^ 2)⁻¹ ≤ 1 := by
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD₁
    simpa only [inv_one] using inv_anti₀ (show (0 : ℝ) < 1 by norm_num)
      (show 1 ≤ 8 * D ^ 2 by linarith)
  exact ⟨((mul_le_mul_of_nonneg_right hFgen (by positivity)).trans hr).trans hInv,
    (mul_le_mul_of_nonneg_right hFnear (by positivity)).trans hr⟩

private theorem continuousOn_inverse_coframe
    {F G : ℝ → Vec3 →L[ℝ] Vec3} {I : Set ℝ} {D : ℝ}
    (hD : 0 < D) (hF : ContinuousOn F I)
    (hGF : ∀ t ∈ I, (G t).comp (F t) = .id ℝ Vec3)
    (hFG : ∀ t ∈ I, (F t).comp (G t) = .id ℝ Vec3)
    (hG : ∀ t ∈ I, ‖G t‖ ≤ D) : ContinuousOn G I := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hDsq : 0 < D ^ 2 := sq_pos_of_pos hD
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.mp (hF t ht)
    (ε / D ^ 2) (div_pos hε hDsq)
  refine ⟨δ, hδ, fun u hu hud => ?_⟩
  have heq : G u - G t = (G u).comp ((F t - F u).comp (G t)) := by
    apply ContinuousLinearMap.ext
    intro x
    change G u x - G t x = G u ((F t - F u) (G t x))
    have htu : F t (G t x) = x := DFunLike.congr_fun (hFG t ht) x
    have hut : G u (F u (G t x)) = G t x := DFunLike.congr_fun (hGF u hu) (G t x)
    rw [sub_apply, map_sub, htu, hut]
  have hnorm : ‖G u - G t‖ ≤ D ^ 2 * ‖F u - F t‖ := by
    rw [heq]
    calc
      _ ≤ ‖G u‖ * (‖F t - F u‖ * ‖G t‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ D * (‖F t - F u‖ * D) :=
        mul_le_mul (hG u hu) (mul_le_mul_of_nonneg_left (hG t ht) (norm_nonneg _))
          (by positivity) hD.le
      _ = _ := by rw [norm_sub_rev (F u) (F t)]; ring
  have h := hFδ hu hud
  rw [dist_eq_norm] at h ⊢
  exact hnorm.trans_lt ((mul_lt_mul_of_pos_left h hDsq).trans_eq
    (by field_simp))

/-- Data at the actual parent center used by the localized seed proof.

`CenterWaveOn M κ center t₀ T D` says, for a gradient `M t` at the origin and on `[t₀, T]`:
`covector`, the wave vector solves `κ' = -Mᵀ κ`; `nonzero`, `κ` and `center` do not vanish and
are perpendicular; `amplitude`, `center` solves the seed equation; `stability`, every solution
`z` of the seed equation that is perpendicular to `κ` satisfies
`‖z v‖ / ‖center v‖ ≤ D * (‖z u‖ / ‖center u‖)` for `u ≤ v`; `coupling`,
`D⁻¹ ‖κ t‖ ‖center t‖ ≤ ⟪κ t, M t (center t)⟫`.

The last two fields are the two conditions (5.5) of the paper, which Section 5 assumes for the
central pair of a wave. The weight `γ` of the paper is a constant multiple of `‖center‖`, so the
first condition is the same. The second is `ν(t, 0) ≥ D⁻¹`, multiplied by `‖κ‖ ‖center‖`.
Lemma 6.1 gives the record for the first wave (`firstWave_centerWaveOn`) and (6.7) gives it for
a later wave (`exists_laterWave_centerWaveOn_threshold`). -/
structure CenterWaveOn (M : ℝ → Vec3 →L[ℝ] Vec3) (κ center : ℝ → Vec3)
    (t₀ T D : ℝ) : Prop where
  covector : ∀ t ∈ Icc t₀ T, HasDerivWithinAt κ (-((M t).adjoint (κ t))) (Icc t₀ T) t
  nonzero : ∀ t ∈ Icc t₀ T, κ t ≠ 0 ∧ center t ≠ 0 ∧ ⟪κ t, center t⟫_ℝ = 0
  amplitude : ∀ t ∈ Icc t₀ T, HasDerivWithinAt center
    (affineWaveAmplitudeOperator (M t) (κ t) (center t)) (Icc t₀ T) t
  stability : ∀ z : ℝ → Vec3,
    (∀ t ∈ Icc t₀ T, HasDerivWithinAt z (affineWaveAmplitudeOperator (M t) (κ t) (z t))
      (Icc t₀ T) t) →
    (∀ t ∈ Icc t₀ T, ⟪κ t, z t⟫_ℝ = 0) →
      ∀ {u v : ℝ}, u ∈ Icc t₀ T → v ∈ Icc t₀ T → u ≤ v →
        ‖z v‖ / ‖center v‖ ≤ D * (‖z u‖ / ‖center u‖)
  coupling : ∀ t ∈ Icc t₀ T, D⁻¹ * (‖κ t‖ * ‖center t‖) ≤ ⟪κ t, M t (center t)⟫_ℝ

/-- The first central wave supplies the data for the actual parent coframe
comparison.

Let `w` be a first wave at the origin over the stationary shear on `[0, T]`, with `freq > 0`,
`|s| ≤ 1` and `T * ‖B_s‖ ≤ 1 / 8`, and let `D ≥ 2`. Then the wave vector and the seed of `w`
satisfy `CenterWaveOn` over the constant gradient `B_s = stationaryShearGradient s` on `[0, T]`
with the constant `D`. This is Lemma 6.1 of the paper without the bounds for the strength. The
first stage of the construction uses it. The proof collects the equations of `w` and
`FirstWaveOrigin.localized_center_estimates`. -/
theorem firstWave_centerWaveOn {s T freq D : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) (hs : |s| ≤ 1)
    (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) (hD : 2 ≤ D) :
    CenterWaveOn (fun _ => stationaryShearGradient s) w.covector w.amplitude 0 T D := by
  obtain ⟨hforward, hcoupling⟩ := w.localized_center_estimates hf hs hsmall hD
  exact ⟨w.covector_equation, w.transverse, w.amplitude_equation,
    fun z hz _ u v hu hv huv => hforward z hz hu hv huv, hcoupling⟩

/-- Transport center data across an exact equality with the parent's
central gradient on the physical slab. -/
theorem CenterWaveOn.congr_gradient
    {M N : ℝ → Vec3 →L[ℝ] Vec3} {κ center : ℝ → Vec3} {t₀ T D : ℝ}
    (h : CenterWaveOn M κ center t₀ T D) (hEq : EqOn M N (Icc t₀ T)) :
    CenterWaveOn N κ center t₀ T D := by
  refine ⟨fun t ht => ?_, h.nonzero, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [← hEq ht]
    exact h.covector t ht
  · rw [← hEq ht]
    exact h.amplitude t ht
  · intro z hz hperp u v hu hv huv
    refine h.stability z (fun t ht => ?_) hperp hu hv huv
    rw [hEq ht]
    exact hz t ht
  · rw [← hEq ht]
    exact h.coupling t ht

/-- The first-wave center data use the actual gradient of the stationary
parent at the origin. -/
theorem firstWave_parentCenterWaveOn {s T freq D : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) (hs : |s| ≤ 1)
    (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) (hD : 2 ≤ D) :
    CenterWaveOn (fun _ => fderiv ℝ (stationaryShear s) 0)
      w.covector w.amplitude 0 T D := by
  exact (firstWave_centerWaveOn w hf hs hsmall hD).congr_gradient
    (fun _ _ => (stationaryShearGradient_origin s).symm)

/-- Every supplied growing crossing obeying the physical threshold supplies
the center data for the later-wave localization.

There is a natural number `N ≥ 240` with the following property. Let `d` be a growing wave with
its crossing over a physical amplification datum `w`, on the normalized interval `[0, T]` with
`T ≥ 2`, and with `scale ≠ 0`. Suppose the smallness (2.5) of the paper holds with a natural
number `C₀ ≥ N`: `C₀ ε ≤ 1` and `C₀ T ^ C₀ δ ≤ ε`, where `ε` is the coupling ratio and `δ` the
error size of `w`. Then for every `D` with `D ≥ 252 e S` and `D ≥ 2 / (ν ε)`, where `S` is the
shear and `ν` the first coupling of `w`, the wave vector and the amplitude of `d` satisfy
`CenterWaveOn` over the gradient of `w` on the physical time interval `[t₀, w.clock T]`, with
the constant `D`.

In the paper this is (6.7) and the sentence after it. The choice of a wave after the first,
`TorusEuler.MovingWaveVector.exists_frequencySchedule_selectLaterWave`, uses it. The proof
collects the equations of `d` and
`MovingWaveVector.PhysicalAmplification.exists_localized_center_estimates_threshold`. -/
theorem exists_laterWave_centerWaveOn_threshold :
    ∃ N : ℕ, 240 ≤ N ∧
      ∀ {I : Set ℝ} {t₀ T scale Ustar next : ℝ} {C₀ : ℕ}, N ≤ C₀ →
        ∀ (w : MovingWaveVector.PhysicalAmplification I t₀)
          (d : w.GrowingCrossing T scale Ustar next),
          2 ≤ T → scale ≠ 0 → (C₀ : ℝ) * w.ratio ≤ 1 →
          (C₀ : ℝ) * T ^ C₀ * w.errorSize ≤ w.ratio →
          ∀ D : ℝ, 252 * Real.exp 1 * w.shear ≤ D → 2 / (w.firstCoupling * w.ratio) ≤ D →
            CenterWaveOn w.gradient d.waveVector d.amplitude t₀ (w.clock T) D := by
  obtain ⟨N, hN, hd⟩ :=
    MovingWaveVector.PhysicalAmplification.exists_localized_center_estimates_threshold
  refine ⟨N, hN, ?_⟩
  intro I t₀ T scale Ustar next C₀ hC₀ w d hT hscale hε hδ D hGrow hν
  obtain ⟨hforward, hcoupling⟩ := hd hC₀ w d hT hscale hε hδ D hGrow hν
  exact ⟨d.waveVector_derivative, d.transverse, d.amplitude_derivative, hforward, hcoupling⟩

/-- The actual parent coframe, material gradient and transported covector
supply the localized seed. The launch covector is recovered from the
prescribed one at activation.

For every sequence `R n ≥ 0` there are `C ≥ 0` and a natural number `A ≥ 3` with the following
property. Let `0 < T ≤ 1`, `0 ≤ t₀ ≤ T`, `D ≥ 2`, and let `U` be smooth on `[0, T] × ℝ³`,
periodic and odd at each time, with label flow `X`. Suppose `‖D_aX(t, a)‖ ≤ D`,
`‖(D_aX(t, a))⁻¹‖ ≤ D`, `‖∇U(t, x)‖ ≤ D` and `‖∇ᵏU(t, x)‖ ≤ R n * D ^ k` for `1 ≤ k ≤ n`. Let `κ`
and `center` satisfy `CenterWaveOn` over the gradient `∇U(t, 0)` on `[t₀, T]` with the constant
`D`. Put `k = (D_aX(t₀, 0))ᵀ κ(t₀)` and `L = C D²⁴`. Then for every `0 < ell ≤ D^(-A)` there is
a seed with the properties `SeedOn` for the gradient `M(t, a) = ∇U(t, X(t, a))`, the wave vector
`κ(t, a) = (D_aX(t, a))⁻ᵀ k`, the seed `center` at the origin, the radius `ell`, the constant
`D` and the Lipschitz constant `amplitudeLabelSlope D L L L L`.

This is the first assertion of Lemma 5.3 of the paper: the seed with the start (5.4) exists on
the envelope and satisfies (5.19), under the bounds (5.1) on the parent, bounds for its higher
derivatives and the two conditions (5.5). The choice of a later wave in the induction and the
expansion over a truncated parent use it. The proof takes the Lipschitz bounds from
`exists_parent_coefficient_label_lipschitz` and the exponent from
`exists_common_envelope_exponent`, writes `κ` as the transport of `k` at the origin
(`IsLabelFlowOn.center_coframe_covector_eq`), and applies `exists_seedOn_of_coframe_bounds`. -/
theorem exists_seedOn_of_parent_bounds (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ 3 ≤ A ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D ell : ℝ} {κ center : ℝ → Vec3},
        0 < T → T ≤ 1 → t₀ ∈ Icc 0 T → 2 ≤ D →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, Function.Odd (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (U t) x‖ ≤ D) →
        (∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ k (U t) x‖ ≤ R n * D ^ k) →
        CenterWaveOn (fun t => fderiv ℝ (U t) 0) κ center t₀ T D →
        let L := C * D ^ 24
        let k := (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (κ t₀)
        0 < ell → ell ≤ (D ^ A)⁻¹ →
        Nonempty (SeedOn (fun t a => fderiv ℝ (U t) (X 0 t a))
          (fun t a => labelWaveVector X 0 a k t) center t₀ T ell D
          (amplitudeLabelSlope D L L L L)) := by
  obtain ⟨C, hC, hLip⟩ := exists_parent_coefficient_label_lipschitz R hR
  obtain ⟨A, hA, hRadius⟩ := exists_common_envelope_exponent C hC
  refine ⟨C, A, hC, hA, ?_⟩
  intro U X T t₀ D ell κ center hT hT₁ ht₀ hD hX hU hper hodd hF hG hM hUjet hCenter
  dsimp only
  intro hell hellA
  -- the radius satisfies the two smallness conditions
  obtain ⟨hSmall, hNear⟩ := hRadius hD hell.le hellA
  let k := (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (κ t₀)
  let L := C * D ^ 24
  let F (t : ℝ) (a : Vec3) := fderiv ℝ (X 0 t) a
  let G (t : ℝ) (a : Vec3) := fderiv ℝ (X t 0) (X 0 t a)
  let M (t : ℝ) (a : Vec3) := fderiv ℝ (U t) (X 0 t a)
  have hDone : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hL₀ : 0 ≤ L := by dsimp only [L]; positivity
  have hU₂ : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    hU.of_le (by simp)
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hStart : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀.2
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀.1
  obtain ⟨Lp, hLp⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU₂.of_le (by norm_num)) hper
  -- the odd flow fixes the origin, so `M t 0` is the gradient of `U` at the origin
  have hFix (t : ℝ) (ht : t ∈ Icc 0 T) : X 0 t (0 : Vec3) = 0 := by
    have he := hX.odd hLp hodd h₀ ht (0 : Vec3)
    rw [neg_zero] at he
    ext i
    have hi := congrArg (fun y : Vec3 => y i) he
    simp only [PiLp.neg_apply] at hi
    simpa only [PiLp.zero_apply] using (show (X 0 t 0) i = 0 by linarith)
  have hMzero (t : ℝ) (ht : t ∈ Icc t₀ T) : M t 0 = fderiv ℝ (U t) 0 := by
    simp only [M, hFix t (hsub ht)]
  -- the prescribed wave vector is the transport of `k` at the origin, and `k ≠ 0`
  obtain ⟨hknz, hkc⟩ := hX.center_coframe_covector_eq hT hU₂ hper hodd ht₀ hCenter.covector
  have hk : k ≠ 0 := hknz (hCenter.nonzero t₀ hStart).1
  have hkeq (t : ℝ) (ht : t ∈ Icc t₀ T) : (G t 0).adjoint k = κ t := by
    simpa only [G, hFix t (hsub ht)] using hkc t ht
  have hΛ : 0 < ‖κ t₀‖ := norm_pos_iff.mpr (hCenter.nonzero t₀ hStart).1
  have hFreq : ‖labelWaveVector X 0 0 k t₀‖ = ‖κ t₀‖ :=
    congrArg norm (hkeq t₀ hStart)
  -- the deformation solves `∂ₜF = M F`, `G` is its inverse, and `G`, `M` are continuous in time
  have hFder (a : Vec3) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => F u a) ((M t a).comp (F t a)) (Icc 0 T) t :=
    (hX.labelDerivative_evolves hT hU₂ hper h₀ a).2 t ht
  have hInv (a : Vec3) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (G t a).comp (F t a) = .id ℝ Vec3 ∧ (F t a).comp (G t a) = .id ℝ Vec3 :=
    hX.labelDerivative_inverse hT hU₂ hper h₀ ht a
  have hGtime (a : Vec3) : ContinuousOn (fun t => G t a) (Icc 0 T) :=
    continuousOn_inverse_coframe hDpos (HasDerivWithinAt.continuousOn (hFder a))
      (fun t ht => (hInv a t ht).1) (fun t ht => (hInv a t ht).2)
      (fun t ht => hG t ht a)
  have hMtime (a : Vec3) : ContinuousOn (fun t => M t a) (Icc 0 T) := by
    have hgrad : ContDiffOn ℝ 1 (fun p : ℝ × Vec3 => fderiv ℝ (U p.1) p.2)
        (Icc 0 T ×ˢ univ) :=
      contDiffOn_spatialDerivative_of_joint_contDiff (n := 1) (uniqueDiffOn_Icc hT) (by
        convert hU₂ using 1
        norm_num)
    exact hgrad.continuousOn.comp
      (continuous_id.continuousOn.prodMk (HasDerivWithinAt.continuousOn (hX.trajectory 0 h₀ a)))
      (fun t ht => ⟨ht, mem_univ _⟩)
  -- the four Lipschitz bounds at the origin, with the common constant `L = C D²⁴`
  have hLC (p : ℕ) (hp : p ≤ 24) (a : Vec3) : C * D ^ p * ‖a‖ ≤ L * ‖a‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hDone hp) hC
  have hLactual (a : Vec3) (t : ℝ) (ht : t ∈ Icc t₀ T) :
      ‖F t a - F t 0‖ ≤ L * ‖a‖ ∧ ‖G t a - G t 0‖ ≤ L * ‖a‖ ∧
      ‖M t a - M t 0‖ ≤ L * ‖a‖ ∧
      ‖oscillatoryTransverseProjection ((G t a).adjoint k) -
        oscillatoryTransverseProjection ((G t 0).adjoint k)‖ ≤ L * ‖a‖ := by
    have hc := hLip hT hT₁ hDone hX hU hper hF hG hUjet k hΛ ht₀ hFreq t (hsub ht) a 0
    simp only [sub_zero] at hc
    exact ⟨hc.1.trans (hLC 6 (by decide) a), hc.2.1.trans (hLC 8 (by decide) a),
      hc.2.2.1.trans (hLC 7 (by decide) a), hc.2.2.2.2⟩
  -- the center data, written with the transported wave vector and the gradient along the flow
  have hcBoth (t : ℝ) (ht : t ∈ Icc t₀ T) :
      center t ≠ 0 ∧ ⟪(G t 0).adjoint k, center t⟫_ℝ = 0 ∧
      HasDerivWithinAt center
        (affineWaveAmplitudeOperator (M t 0) ((G t 0).adjoint k) (center t)) (Icc t₀ T) t := by
    rw [hkeq t ht, hMzero t ht]
    exact ⟨(hCenter.nonzero t ht).2.1, (hCenter.nonzero t ht).2.2, hCenter.amplitude t ht⟩
  refine exists_seedOn_of_coframe_bounds hk ht₀.2 (by linarith [ht₀.1]) hDone
    (fun a t ht => (hFder a t (hsub ht)).mono hsub) (fun a => (hGtime a).mono hsub)
    (fun a => (hMtime a).mono hsub) (fun a t ht => hInv a t (hsub ht))
    (fun a t ht => ⟨hF t (hsub ht) a, hG t (hsub ht) a, hM t (hsub ht) (X 0 t a)⟩)
    hLactual ⟨hL₀, hL₀, hL₀, hL₀⟩ hcBoth ?_ ?_ hSmall hNear
  · intro z hz hp u v hu hv huv
    refine hCenter.stability z (fun t ht => ?_) (fun t ht => ?_) hu hv huv
    · rw [← hkeq t ht, ← hMzero t ht]
      exact hz t ht
    · rw [← hkeq t ht]
      exact hp t ht
  · intro t ht
    change D⁻¹ * (‖(G t 0).adjoint k‖ * ‖center t‖) ≤
      ⟪(G t 0).adjoint k, M t 0 (center t)⟫_ℝ
    rw [hkeq t ht, hMzero t ht]
    exact hCenter.coupling t ht

end TorusEuler.LocalizedAmplitude
