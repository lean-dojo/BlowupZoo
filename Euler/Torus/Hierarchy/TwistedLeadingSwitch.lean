/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedLeadingSwitch.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedRelayBounds
public import Euler.Torus.Launch.LaterWaveHierarchyInput

/-!
# The switching term of the leading wave is perpendicular to the wave vector

A later wave `χ̃ A_1` is switched on by a cutoff `χ̃` in time, and the switching term `χ̃' A_1` that
this leaves is perpendicular to the wave vector.
`TorusEuler.LocalizedAmplitude.SeedOn.twistedLeadingSwitch_transverse`: on the slab
`[0, T] × ℝ³ × ℝ`, the profile of this term has inner product zero with any twisted profile `κ₀`
that equals the wave vector of the seed there. It is zero up to the activation time and a multiple
of the seed after it. `Euler.Torus.Induction.LaterWaveSelection` and
`Euler.Torus.Paper.HierarchyDepthGeneral` use the theorem.

## Motivation

A later wave is switched on by a cutoff `χ̃` in time, `V_1 = χ̃ A_1` (equation (3.7), Section 3.1
of the paper). The leading wave then solves the transverse equation with the source `χ̃' A_1`
instead of zero, `∂ₜV_1 + M V_1 + κ ∂ₛ𝗽_1 = χ̃' A_1` (proof of Proposition 5.4). This source is the
velocity part of the activation error `R_χ̃ = χ̃' (A_1 + C[A_1])` of (3.8). Is it perpendicular to
the wave vector, as an oscillation of the expansion must be? This module proves that it is.
The linear relay of the leading profile, that is, the estimate of Lemma 5.5 for the divergence
correction of the leading wave and for the linear term that it leaves at level two, is stated
for a source that is perpendicular to `κ` and has zero phase average, and the second part
`χ̃' C[A_1]` of the activation error is the divergence correction of this source. Both enter the
residual of the new approximate solution of a later step of the proof of Theorem 1.1.

## The idea

On the envelope and after the activation time the seed `𝐚` is perpendicular to `κ`, and the
switching term `χ̃' A_1 = χ̃' g 𝐚 F_h` is a scalar multiple of the seed. Up to the activation time
the switching term vanishes, because the cutoff is flat there. The profile is defined on the
centered label cell and extended by the twisted translations `(a, s) ↦ (a + n, s + k·n)`, under
which the wave vector is invariant as well. So a point of the slab is first moved into the
centered cell, and there the two cases apply.

## Main results

* **family** `TorusEuler.LocalizedAmplitude.SeedOn.twistedLeadingSwitch_transverse`: for a seed
  on the envelope (`TorusEuler.LocalizedAmplitude.SeedOn`) with the regularity data of a later
  wave, and a twisted profile `κ₀` whose value on the slab is the wave vector `κ(t, a)` of the
  seed: at every point `(t, a, s)` of the slab `[0, T] × ℝ³ × ℝ`, the inner product of `κ₀` with
  the profile `twistedLeadingSwitch` of `χ̃' A_1` is zero.

## Relations

The profile `TorusEuler.LocalizedAmplitude.SeedOn.twistedLeadingSwitch`, its value on the
centered cell and its vanishing up to the activation time are in
`Euler.Torus.Launch.LaterWaveHierarchyInput`. That the seed is perpendicular to the wave vector
is the field `transverse` of `SeedOn` (`Euler.Torus.Amplification.LocalizedSeed`).

The theorem is used in `Euler.Torus.Induction.LaterWaveSelection`, from where it becomes the
field `activation_transverse` of the record
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.LeadingRelayData`
(`Euler.Torus.Hierarchy.SelectedLinearEstimates`), a hypothesis of the relay estimates of the
selected expansion. It is also used in `Euler.Torus.Paper.HierarchyDepthGeneral` for Theorem 5.6
in the form of the paper.

## What stays open

Only the transversality is proved here. That the switching term has zero phase average, and
the relay estimate itself, are in the modules named above and in
`Euler.Torus.Hierarchy.TwistedRelayBounds`. The first wave has no switch, `χ̃ = 1`, and does not
use this module.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler.LocalizedAmplitude.SeedOn

variable {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
  {center : ℝ → Vec3} {t₀ T ell D C r h : ℝ}
  {w : SeedOn M κ center t₀ T ell D C} {k : Vec3}

/-- The flat activation force is itself transverse to the transported
covector at every point of the twisted profile slab. In detail: let `w` be a seed on the envelope
with the regularity data `d` of a later wave, and let `κ₀` be a twisted profile whose value at
each point `(t, a, s)` of the slab is the wave vector `κ t a` of the seed. Then at every point of
the slab the inner product of `κ₀` with `twistedLeadingSwitch d k`, the profile of `χ̃' A_1`, is
zero. The relay estimates for the leading wave are stated for a source that is perpendicular to
the wave vector, and this theorem supplies that hypothesis for every later wave. The proof moves
the point into the centered label cell by a twisted translation; there the switching term is
zero up to the activation time and a multiple of the seed, which is perpendicular to `κ`,
after it. -/
theorem twistedLeadingSwitch_transverse (d : w.HierarchyRegularity r h)
    (κ₀ : HierarchyTwistedProfile T k Vec3)
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ₀.val.val.val x = κ x.1 x.2.1) :
    ∀ x ∈ hierarchyProfileSlab T,
      ⟪κ₀.val.val.val x, (twistedLeadingSwitch d k).val.val.val x⟫_ℝ = 0 := by
  have hCell (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      ⟪κ₀.val.val.val (t, a, s), (twistedLeadingSwitch d k).val.val.val (t, a, s)⟫_ℝ = 0 := by
    by_cases hpre : t ≤ t₀
    · rw [twistedLeadingSwitch_before_activation d k ht hpre a s, inner_zero_right]
    · rw [hκ _ ⟨ht, mem_univ _⟩, twistedLeadingSwitch_cell_eval d k ht ha]
      simp only [leadingSwitchProfile, SeedOn.leading, real_inner_smul_right,
        w.transverse a t ⟨le_of_not_ge hpre, ht.2⟩, mul_zero]
  rintro ⟨t, a, s⟩ ht
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell a
  have hshift (V : HierarchyTwistedProfile T k Vec3) :
      V.val.val.val (t, a, s) =
        V.val.val.val (t, a - latticeVector n, s - ⟪k, latticeVector n⟫_ℝ) := by
    simpa only [sub_add_cancel] using
      HierarchyTwistedProfile.twistedSlice V t (a - latticeVector n)
        (s - ⟪k, latticeVector n⟫_ℝ) n
  rw [hshift κ₀, hshift (twistedLeadingSwitch d k)]
  exact hCell t ht.1 _ hn _

open HierarchyTwistedProfile

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

end TorusEuler.LocalizedAmplitude.SeedOn
