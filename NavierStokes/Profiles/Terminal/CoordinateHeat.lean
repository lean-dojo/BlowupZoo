/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Heat.Tail.PhysicalEdit
import NavierStokes.Profiles.Terminal.Stress

/-!
# The heat edit in the implicit physical coordinates

The heat edit of the outgoing tail is written in the parameter `eta = z / q^(1/2-h)`, where `q` is
the positive implicit branch of `1 - t = q - z^2 q^(2h)`. In these coordinates, the edited angular
velocity far past the start of the edit is the terminal heat carrier `TerminalStress.physicalHeat`
with amplitude `normalization`.

## Main definitions

* `normalization`: the outgoing amplitude times `K` to the heat exponent.
* `editedAngular`: the edited angular velocity in physical coordinates.
* `normalizedSection`: the section `(e^2, (x, e))` of physical points, on which `q = 1`.

## Main results

* `editedAngular_eq_pure_heat`: late in the edit, the edited angular velocity is the terminal
  physical heat carrier.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.6: beyond the edit, the angular velocity is the heat flow `K` of Lemma A.6.
-/

noncomputable section

namespace NavierStokes.PhysicalHeatCoordinates

open SimilarityProfile
open scoped ContDiff

/-- The heat-tail diffusion parameter at `eta` is `(1 - t) / q`. -/
private theorem diffusion_eq_ratio {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) :
    ParametricHeatTail.diffusion (eta h p) = (1 - p.1) / q h p := by
  have hq := q_pos hh hh1 ht
  have he : 1 - p.1 = q h p * (1 - eta h p ^ 2) :=
    SimilarityCoordinates.tau_coordinate_identity (by linarith) (by linarith)
      (p := (1 - p.1, p.2.2)) (sub_pos.mpr ht)
  apply (eq_div_iff hq.ne').2
  change (1 - eta h p ^ 2) * q h p = 1 - p.1
  rw [mul_comm]
  exact he.symm

/-- The heat argument `2 diffusion / X` equals `2 (1 - t) / s`. -/
theorem heat_argument {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    2 * ParametricHeatTail.diffusion (eta h p) / X h p =
      2 * (1 - p.1) / p.2.1 := by
  rw [diffusion_eq_ratio hh hh1 ht]
  exact ParametricHeatTail.heat_ratio_physical (q_pos hh hh1 ht) hs

/-- The amplitude of the edited tail: the outgoing amplitude times `K` to the heat exponent. -/
noncomputable def normalization (d : OutgoingTail.TailData) (K : ℝ) : ℝ :=
  HeatTailEdit.outgoingAmplitude d * K ^ HeatTailEdit.exponent d.h

/-- The edited angular velocity in physical coordinates: `q^(-exponent)` times the physical
heat edit at `(eta, X)`. -/
noncomputable def editedAngular (d : OutgoingTail.TailData) (K : ℝ)
    (p : PhysicalPoint) : ℝ :=
  q d.h p ^ (-HeatTailEdit.exponent d.h) *
    ParametricHeatTail.physicalEdit d K (eta d.h p) (X d.h p)

/-- Far past the start of the edit, the edited angular velocity is the terminal physical heat
carrier. -/
theorem editedAngular_eq_pure_heat (d : OutgoingTail.TailData) {K : ℝ}
    (hK : 0 < K) (hh1 : d.h < 1 / 2) {p : PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hlate : 3 ≤ Real.log (X d.h p / K) + 1 / 5) :
    editedAngular d K p =
      TerminalStress.physicalHeat (normalization d K) (1 + d.h) p := by
  exact ParametricHeatTail.physicalEdit_eventual_heat_carrier d hK
    (q_pos d.h_pos hh1 ht) hs (diffusion_eq_ratio d.h_pos hh1 ht) hlate

/-- The section `(e^2, (x, e))` of physical points with `q = 1`. It gives a direct
profile-parameter comparison without `log(1 - eta^2)` and is used only inside the
physical time domain. -/
noncomputable def normalizedSection (x e : ℝ) : PhysicalPoint := (e ^ 2, (x, e))

/-- On the normalized section, `q = 1`. -/
theorem q_normalizedSection {h e : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : e ^ 2 < 1) (x : ℝ) : q h (normalizedSection x e) = 1 := by
  apply (SimilarityCoordinates.eq_coordinateQ (by linarith) (by linarith)
    (p := (1 - e ^ 2, e)) (sub_pos.mpr he) (q := 1) (by norm_num) ?_).symm
  simp [SimilarityCoordinates.forwardScalar]

/-- On the normalized section, `eta = e`. -/
theorem eta_normalizedSection {h e : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : e ^ 2 < 1) (x : ℝ) : eta h (normalizedSection x e) = e := by
  change e / q h (normalizedSection x e) ^ ((1 - 2 * h) / 2) = e
  rw [q_normalizedSection hh hh1 he x]
  simp

/-- On the normalized section, `X = x`. -/
theorem X_normalizedSection {h e : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : e ^ 2 < 1) (x : ℝ) : X h (normalizedSection x e) = x := by
  change x / q h (normalizedSection x e) = x
  rw [q_normalizedSection hh hh1 he x, div_one]

end NavierStokes.PhysicalHeatCoordinates
