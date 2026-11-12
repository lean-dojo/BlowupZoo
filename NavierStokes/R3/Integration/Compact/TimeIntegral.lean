/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Integration.ParameterIntegral
import NavierStokes.R3.ProblemStatement
import PDE.Analysis.Calculus.ParametricIntegral.CompactSupport
import Mathlib.Analysis.Calculus.Deriv.Prod
import PDE.Common.Euclidean

/-!
# Time derivatives of integrals with uniform compact spatial support

The public statements use the ordinary volume integral over all of R³.
LeanPDE's differentiation theorem uses uniform compact support to supply integrability
and a local dominating function.

## Main results

* `continuousOn_integral`: the spatial integral is continuous in time.
* `hasDerivAt_integral_of_contDiffOn_of_hasDerivAt`: differentiation of a jointly `C¹` field.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.CompactTimeIntegral

open ProblemStatement PDE

variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℝ E]

/-- Ordinary spatial integration preserves continuity on the time set under
uniform compact support. In particular the time set may be a closed interval. -/
theorem continuousOn_integral {F : ℝ × ℝ^3 → E} {s : Set ℝ} {K : Set ℝ^3}
    (hK : IsCompact K) (hF : ContinuousOn F (s ×ˢ univ))
    (hsupp : ∀ t ∈ s, ∀ x ∉ K, F (t, x) = 0) :
    ContinuousOn (fun t ↦ ∫ x : ℝ^3, F (t, x)) s := by
  exact continuousOn_integral_of_compact_support hK hF
    (fun t x ht hx ↦ hsupp t ht x hx)

/-- The time derivative of a jointly C¹ field at an interior time is the
full derivative evaluated on the time direction. -/
private theorem hasDerivAt_time_of_contDiffOn {F : ℝ × ℝ^3 → E} {a b t : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (ht : t ∈ Ioo a b) (x : ℝ^3) :
    HasDerivAt (fun r ↦ F (r, x)) (fderiv ℝ F (t, x) (1, 0)) t := by
  have hmem : (t, x) ∈ Ioo a b ×ˢ (univ : Set ℝ^3) := ⟨ht, mem_univ _⟩
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set ℝ^3)) := isOpen_Ioo.prod isOpen_univ
  have hF' : ContDiffOn ℝ 1 F (Ioo a b ×ˢ univ) :=
    hF.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hdiff : DifferentiableAt ℝ F (t, x) :=
    (hF'.differentiableOn (by norm_num) _ hmem).differentiableAt (hopen.mem_nhds hmem)
  simpa only [Function.comp_def, id_eq] using hdiff.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The ordinary one-dimensional time derivative of a jointly C¹ field is
jointly continuous at interior times. -/
theorem continuousOn_timeDeriv_of_contDiffOn {F : ℝ × ℝ^3 → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ^3 ↦ deriv (fun r ↦ F (r, p.2)) p.1)
      (Ioo a b ×ˢ univ) := by
  have hF' : ContDiffOn ℝ 1 F (Ioo a b ×ˢ univ) :=
    hF.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hcont : ContinuousOn (fun p : ℝ × ℝ^3 ↦ fderiv ℝ F p (1, 0)) (Ioo a b ×ˢ univ) :=
    (hF'.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by norm_num)).clm_apply
      continuousOn_const
  apply hcont.congr
  intro p hp
  exact (hasDerivAt_time_of_contDiffOn hF hp.1 p.2).deriv

/-- Differentiation under the spatial integral for a jointly `C¹` field with uniform compact
support, with the pointwise time derivative `G` at the time `t`. -/
theorem hasDerivAt_integral_of_contDiffOn_of_hasDerivAt
    {F : ℝ × ℝ^3 → E} {G : ℝ^3 → E} {a b t : ℝ} {K : Set ℝ^3}
    (hK : IsCompact K) (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (hsupp : ∀ r ∈ Icc a b, ∀ x ∉ K, F (r, x) = 0)
    (ht : t ∈ Ioo a b)
    (hderiv : ∀ x : ℝ^3, HasDerivAt (fun r ↦ F (r, x)) (G x) t) :
    HasDerivAt (fun r ↦ ∫ x : ℝ^3, F (r, x)) (∫ x : ℝ^3, G x) t := by
  have h := hasDerivAt_integral_of_locally_uniform_compact_support isOpen_Ioo hK
    (μ := volume) (f := fun r x ↦ F (r, x))
    (D := fun r x ↦ deriv (fun q ↦ F (q, x)) r)
    (hF.continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)))
    (continuousOn_timeDeriv_of_contDiffOn hF)
    (fun r hr x ↦ (hasDerivAt_time_of_contDiffOn hF hr x).differentiableAt.hasDerivAt)
    (fun r hr x hx ↦ hsupp r (Ioo_subset_Icc_self hr) x hx) ht
  have heq : (∫ x : ℝ^3, deriv (fun r ↦ F (r, x)) t) = ∫ x : ℝ^3, G x :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ (hderiv x).deriv))
  rwa [heq] at h

end NavierStokesR3.CompactTimeIntegral
