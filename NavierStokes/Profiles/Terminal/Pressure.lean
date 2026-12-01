/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Terminal.Stress
import NavierStokes.Profiles.Heat.Tail.PhysicalEdit
import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
import NavierStokes.Profiles.Outgoing.Tail.Cone
import CAS.ExactTactic
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The pressure of the terminal heat tail

The terminal swirl `r F` with `F = K f_o/√(2s)` has the canonical pressure `-∫ₛ^∞ F²`, an
improper radial integral in the physical coordinate `s = r²/2`, with heat parameter `1 - t`. It
splits into a pure heat integral, smooth down to zero diffusion, and a compact deficit coming
from the taper plateau; this gives joint smoothness and an exact formula for `∂_z P`. The
backward angular stress has a positive lower bound by the remaining mass, the axial stress is
bounded by `1 - f_o`, and on a fixed annulus the tilt `|T_z|/T_θ` is `O(h⁴)` uniformly, as used
for Proposition A.10.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.10: the pressure (A.53) of the terminal heat tail and the tilt bound
  of (A.55).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.TerminalPressure


/-- The exponent of the physical angular heat amplitude. -/
noncomputable def amplitudeExponent (h : ℝ) : ℝ := 1 / 2 + h

/-- The `n`-th derivative in the scaled heat parameter `ν` of `H(2ν/v)`, namely `(2/v)ⁿ H⁽ⁿ⁾(2ν/v)`.
-/
noncomputable def heatJet (h : ℝ) (n : ℕ) (ν v : ℝ) : ℝ :=
  (2 / v) ^ n * RadialHeatProfile.profileJet (1 + h) n (2 * ν / v)

/-- A uniform bound for the `n`-th heat jet on `v ≥ 1`. -/
private noncomputable def heatJetBound (h : ℝ) (n : ℕ) : ℝ :=
  2 ^ n * ParametricHeatTail.heatJetBound h n

/-- The power weight `v^{-2A-1}` of the pressure integrand, with `A = 1/2 + h`. -/
noncomputable def pressureWeight (h v : ℝ) : ℝ :=
  v ^ (-2 * amplitudeExponent h - 1)

/-- The `n`-th `ν`-derivative of the pure heat pressure integrand, by the Leibniz rule. -/
noncomputable def heatPressureJet (h : ℝ) (n : ℕ) (ν v : ℝ) : ℝ :=
  pressureWeight h v * ParametricHeatTail.jetProduct (fun i ↦ heatJet h i ν v)
    (fun i ↦ heatJet h i ν v) n

/-- Dimensionless pure-heat pressure integral, including the zero-diffusion endpoint. -/
noncomputable def heatPressureFactor (h ν : ℝ) : ℝ :=
  ∫ v in Ioi (1 : ℝ), pressureWeight h v * RadialHeatProfile.profile (1 + h) (2 * ν / v) ^ 2

/-- The zeroth heat jet is `H(2ν/v)`. -/
private theorem heatJet_zero (h ν v : ℝ) : heatJet h 0 ν v =
    RadialHeatProfile.profile (1 + h) (2 * ν / v) := by
  simp [heatJet, RadialHeatProfile.profileJet, RadialHeatProfile.derivativeCoeff,
      RadialHeatProfile.profile]

/-- The heat jets are continuous in `v > 0`. -/
private theorem heatJet_continuousOn {h ν : ℝ} (hh : 0 < h) (hν : 0 ≤ ν) (n : ℕ) :
    ContinuousOn (heatJet h n ν) (Ioi 0) := by
  have hi : ContinuousOn (fun v : ℝ ↦ 2 * ν / v) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun v hv ↦ (show 0 < v from hv).ne')
  have hj : ContinuousOn (RadialHeatProfile.profileJet (1 + h) n) (Ici 0) :=
    continuousOn_const.mul (RadialHeatProfile.moment_continuousOn (by linarith) n)
  have hk : ContinuousOn (fun v : ℝ ↦ (2 : ℝ) / v) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun v hv ↦ (show 0 < v from hv).ne')
  exact (hk.pow n).mul
      (hj.comp hi (fun v hv ↦ div_nonneg (mul_nonneg (by norm_num) hν) hv.le))

/-- The pressure jets are continuous on `(0, ∞)`. -/
private theorem heatPressureJet_continuousOn {h ν : ℝ} (hh : 0 < h) (hν : 0 ≤ ν) (n : ℕ) :
    ContinuousOn (heatPressureJet h n ν) (Ioi 0) :=
  (continuousOn_id.rpow_const fun _ hv ↦ Or.inl (ne_of_gt hv)).mul
    (ParametricHeatTail.jetProduct_continuousOn (fun i ↦ heatJet_continuousOn hh hν i)
      (fun i ↦ heatJet_continuousOn hh hν i) n)

/-- The zeroth pressure jet is the pure heat pressure integrand. -/
private theorem heatPressureJet_zero (h ν v : ℝ) :
    heatPressureJet h 0 ν v =
        pressureWeight h v * RadialHeatProfile.profile (1 + h) (2 * ν / v) ^ 2 := by
  simp only [heatPressureJet, ParametricHeatTail.jetProduct, heatJet_zero, pow_two]

/-- The pure heat pressure integral is smooth on `ν ≥ 0`: each heat jet differentiates to the next
one, one-sided at `ν = 0`, and on `v > 1` the Leibniz jets are dominated by integrable powers,
uniformly down to zero diffusion. -/
theorem heatPressureFactor_contDiffOn {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatPressureFactor h) (Ici 0) := by
  have hjd : ∀ {ν v : ℝ}, 0 < v → 0 ≤ ν → ∀ n, HasDerivWithinAt (fun u ↦ heatJet h n u v)
      (heatJet h (n + 1) ν v) (Ici 0) ν := fun {ν v} hv hν n ↦ by
    have hi : HasDerivWithinAt (fun u : ℝ ↦ 2 * u / v) (2 / v) (Ici 0) ν := by cas
    have hd := ((RadialHeatProfile.profileJet_hasDerivWithinAt (a := 1 + h)
      (by linarith) n (by positivity)).comp ν hi fun u hu ↦
        div_nonneg (mul_nonneg (by norm_num) hu) hv.le).const_mul ((2 / v) ^ n)
    convert! hd using 1
    simp only [heatJet, pow_succ]
    ring
  have hj : ∀ᵐ v ∂volume.restrict (Ioi (1 : ℝ)), ∀ n ν, 0 ≤ ν →
      HasDerivWithinAt (fun u ↦ heatPressureJet h n u v)
        (heatPressureJet h (n + 1) ν v) (Ici 0) ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact fun n ν hν ↦ (ParametricHeatTail.jetProduct_hasDerivWithinAt
      (fun i ↦ hjd (zero_lt_one.trans hv) hν i) (fun i ↦ hjd (zero_lt_one.trans hv) hν i)
        n).const_mul (pressureWeight h v)
  have hB : ∀ n, 0 ≤ heatJetBound h n := fun n ↦
    mul_nonneg (by positivity) (ParametricHeatTail.heatJetBound_nonneg hh n)
  have hbd : ∀ {ν v : ℝ}, 0 ≤ ν → 1 ≤ v → ∀ n, |heatJet h n ν v| ≤ heatJetBound h n / 1 :=
      fun {ν v} hν hv n ↦ by
    have hj : |RadialHeatProfile.profileJet (1 + h) n (2 * ν / v)| ≤
        ParametricHeatTail.heatJetBound h n := by
      rw [← RadialHeatProfile.iteratedDerivWithin_profile (by linarith) n (by positivity)]
      exact RadialHeatProfile.profile_derivative_bound (by linarith) n (by positivity)
    have hp : (2 / v) ^ n ≤ (2 : ℝ) ^ n := by
      gcongr
      exact div_le_self (by norm_num) hv
    rw [div_one, heatJet, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) n)]
    exact mul_le_mul hp hj (abs_nonneg _) (by positivity)
  have h := ParametricHeatTail.contDiffOn_integral_chain hj
    (fun n ν hν ↦ ((heatPressureJet_continuousOn hh hν n).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) (by
    intro n L _
    let B := ParametricHeatTail.jetProduct (heatJetBound h) (heatJetBound h) n
    refine ⟨fun v ↦ pressureWeight h v * B, (integrableOn_Ioi_rpow_of_lt
      (by dsimp [amplitudeExponent]; linarith : -2 * amplitudeExponent h - 1 < -1)
      zero_lt_one).mul_const B, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv ν hν
    have hb : |ParametricHeatTail.jetProduct (fun i ↦ heatJet h i ν v)
        (fun i ↦ heatJet h i ν v) n| ≤ B := by
      simpa only [div_one] using ParametricHeatTail.jetProduct_bound (X := 1) le_rfl hB hB
        (hbd hν.1 hv.le) (hbd hν.1 hv.le) n
    rw [Real.norm_eq_abs, heatPressureJet, abs_mul, pressureWeight,
      abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hv).le _)]
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (zero_lt_one.trans hv).le _))
  simp only [heatPressureJet_zero] at h ⊢
  exact h

/-! ## The compact taper correction -/

/-- The pure heat pressure integrand `v^{-2A-1} H(2ν/v)²`. -/
noncomputable def heatDensity (h ν v : ℝ) : ℝ :=
  pressureWeight h v * RadialHeatProfile.profile (1 + h) (2 * ν / v) ^ 2

/-- The pressure integrand with the taper, `heatDensity × f(y + log v)²`. -/
noncomputable def taperedDensity (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  heatDensity h p.1 v * f (p.2 + Real.log v) ^ 2

/-- The deficit integrand `heatDensity × (1 - f(y + log v)²)` removed by the taper. -/
noncomputable def deficitDensity (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  heatDensity h p.1 v * (1 - f (p.2 + Real.log v) ^ 2)

/-- The dimensionless tapered pressure integral over `v > 1`. -/
noncomputable def taperedPressureFactor (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ v in Ioi (1 : ℝ), taperedDensity h f p v

/-- The deficit integral over `[1, B]`, written on `[0, 1]` so that its parameter dependence is
explicit. -/
noncomputable def compactDeficit (h : ℝ) (f : ℝ → ℝ) (B : ℝ) (p : ℝ × ℝ) : ℝ :=
  (B - 1) * ∫ u in (0 : ℝ)..1, deficitDensity h f p (1 + (B - 1) * u)

/-- The heat density is continuous on `(0, ∞)`. -/
private theorem heatDensity_continuousOn {h ν : ℝ} (hh : 0 < h) (hν : 0 ≤ ν) :
    ContinuousOn (heatDensity h ν) (Ioi 0) :=
  (heatPressureJet_continuousOn hh hν 0).congr fun v _ ↦ (heatPressureJet_zero h ν v).symm

/-- `0 ≤ heatDensity ≤ pressureWeight`. -/
private theorem heatDensity_bounds {h ν v : ℝ} (hh : 0 < h) (hν : 0 ≤ ν) (hv : 0 < v) :
    0 ≤ heatDensity h ν v ∧ heatDensity h ν v ≤ pressureWeight h v := by
  have hw : 0 ≤ pressureWeight h v := Real.rpow_nonneg hv.le _
  have hH := RadialHeatProfile.profile_pos (a := 1 + h) (by linarith)
    (show 0 ≤ 2 * ν / v by positivity)
  have hH1 := RadialHeatProfile.profile_le_one (a := 1 + h) (by linarith)
    (show 0 ≤ 2 * ν / v by positivity)
  exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_of_le_one_right hw (pow_le_one₀ hH.le hH1)⟩

/-- The heat density is integrable on `v > 1`. -/
private theorem heatDensity_integrable {h ν : ℝ} (hh : 0 < h) (hν : 0 ≤ ν) :
    IntegrableOn (heatDensity h ν) (Ioi (1 : ℝ)) := by
  apply (integrableOn_Ioi_rpow_of_lt
    (by dsimp [amplitudeExponent]; linarith : -2 * amplitudeExponent h - 1 < -1)
    zero_lt_one).mono'
  · exact ((heatDensity_continuousOn hh hν).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (heatDensity_bounds hh hν (zero_lt_one.trans hv)).1]
    exact (heatDensity_bounds hh hν (zero_lt_one.trans hv)).2

/-- The tapered density is integrable on `v > 1` when `0 ≤ f ≤ 1`. -/
private theorem taperedDensity_integrable {h ν y : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hν : 0 ≤ ν) (hf : Continuous f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    IntegrableOn (taperedDensity h f (ν, y)) (Ioi (1 : ℝ)) := by
  apply (heatDensity_integrable hh hν).mono'
  · exact (((heatDensity_continuousOn hh hν).mul ((hf.comp_continuousOn (continuousOn_const.add
      (Real.continuousOn_log.mono (fun v hv ↦ ne_of_gt hv)))).pow 2)).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hd := (heatDensity_bounds hh hν (zero_lt_one.trans hv)).1
    rw [Real.norm_eq_abs, taperedDensity, abs_of_nonneg (mul_nonneg hd (sq_nonneg _))]
    exact mul_le_of_le_one_right hd (pow_le_one₀ (hb _).1 (hb _).2)

/-- A function vanishing beyond `B` has the same integral over `(a, ∞)` and `[a, B]`. -/
private theorem integral_tail_eq_interval {g : ℝ → ℝ} {a B : ℝ} (hB : a ≤ B)
    (hg : ∀ v, B < v → g v = 0) : (∫ v in Ioi a, g v) = ∫ v in a..B, g v := by
  rw [intervalIntegral.integral_of_le hB, ← Ioc_union_Ioi_eq_Ioi hB]
  exact integral_union_eq_left_of_forall measurableSet_Ioi hg

/-- The tapered pressure integral is the pure heat integral minus the compact deficit. -/
private theorem taperedPressureFactor_eq {h B Y : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hh : 0 < h) (hν : 0 ≤ p.1) (hf : Continuous f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hB : 1 ≤ B)
    (hy : Y ≤ p.2 + Real.log B) (hplateau : ∀ y, Y ≤ y → f y = 1) :
    taperedPressureFactor h f p = heatPressureFactor h p.1 - compactDeficit h f B p := by
  have he : taperedDensity h f p = heatDensity h p.1 - deficitDensity h f p := by
    funext v
    simp only [taperedDensity, deficitDensity, Pi.sub_apply]
    ring
  have hd : IntegrableOn (deficitDensity h f p) (Ioi (1 : ℝ)) := by
    rw [show deficitDensity h f p = heatDensity h p.1 - taperedDensity h f p by rw [he]; abel]
    exact (heatDensity_integrable hh hν).sub (taperedDensity_integrable hh hν hf hb)
  rw [taperedPressureFactor, he]
  simp only [Pi.sub_apply]
  rw [integral_sub (heatDensity_integrable hh hν) hd,
    integral_tail_eq_interval (g := deficitDensity h f p) hB fun v hv ↦ by
      simp [deficitDensity, hplateau _ (hy.trans (add_le_add_right
        (Real.log_le_log (zero_lt_one.trans_le hB) hv.le) _))]]
  simp [compactDeficit, add_comm]
  rfl

/-- The rescaled deficit integrand is jointly smooth. -/
private theorem compactDeficit_integrand_smooth {h B : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (hB : 1 ≤ B)
    (p : ℝ × ℝ) (hν : 0 < p.1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ ↦ deficitDensity h f z.1 (1 + (B - 1) * z.2)) (p, u) := by
  have hv : 0 < 1 + (B - 1) * u := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) hu.1]
  set v := 1 + (B - 1) * u
  have ha : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ 2 * z.1.1 / z.2) (p, v) :=
    (contDiffAt_const.mul contDiffAt_fst.fst).div contDiffAt_snd hv.ne'
  have hH : ContDiffAt ℝ ∞ (RadialHeatProfile.profile (1 + h)) (2 * p.1 / v) :=
    (RadialHeatProfile.profile_contDiffOn (by linarith)).contDiffAt
      (Ici_mem_nhds (by positivity : 0 < 2 * p.1 / v))
  have hw : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ pressureWeight h z.2) (p, v) :=
    contDiffAt_snd.rpow_const_of_ne hv.ne'
  have hy : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2 + Real.log z.2) (p, v) :=
    contDiffAt_fst.snd.add (contDiffAt_snd.log hv.ne')
  exact ((hw.mul ((hH.comp (p, v) ha).pow 2)).mul
    (contDiffAt_const.sub ((hf.contDiffAt.comp (p, v) hy).pow 2)) :
      ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ deficitDensity h f z.1 z.2) (p, v)).comp (p, u)
    (contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)))

/-- Some `B ≥ 1` puts `y + log B` beyond any given plateau start `Y`. -/
private theorem exists_plateau_radius (Y y : ℝ) : ∃ B, 1 ≤ B ∧ Y < y + Real.log B :=
  ⟨Real.exp (max 0 (Y - y) + 1), Real.one_le_exp (by positivity), by
    rw [Real.log_exp]; linarith [le_max_right 0 (Y - y)]⟩

/-- The tapered pressure integral is jointly smooth for `ν > 0`. Only the compact deficit depends on
the logarithmic radial coordinate. -/
private theorem taperedPressureFactor_contDiffAt {h Y : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hplateau : ∀ y, Y ≤ y → f y = 1) (hν : 0 < p.1) :
    ContDiffAt ℝ ∞ (taperedPressureFactor h f) p := by
  obtain ⟨B, hB, hy⟩ := exists_plateau_radius Y p.2
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 ∧ Y < q.2 + Real.log B :=
    (continuousAt_fst.eventually (Ioi_mem_nhds hν)).and
      ((continuousAt_snd.add_const _).eventually (Ioi_mem_nhds hy))
  have he : taperedPressureFactor h f =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ ↦ heatPressureFactor h q.1 - compactDeficit h f B q) := by
    filter_upwards [hnear] with q hq
    exact taperedPressureFactor_eq hh hq.1.le hf.continuous hb hB hq.2.le hplateau
  have hheat : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ heatPressureFactor h q.1) p :=
    ((heatPressureFactor_contDiffOn hh).contDiffAt (Ici_mem_nhds hν)).comp p contDiffAt_fst
  have hdef : ContDiffAt ℝ ∞ (compactDeficit h f B) p :=
    (contDiffOn_const.mul (ProfileHistories.compact_parameter_integral_smooth
      (G := fun p u ↦ deficitDensity h f p (1 + (B - 1) * u))
      (isOpen_lt continuous_const continuous_fst)
          (compactDeficit_integrand_smooth hh hf hB))).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hν)
  exact (hheat.sub hdef).congr_of_eventuallyEq he

/-! ## Differentiation in the logarithmic radial parameter -/

/-- The integrand `heatDensity × f f'` of the logarithmic radial derivative. -/
noncomputable def taperDerivativeDensity (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  heatDensity h p.1 v * f (p.2 + Real.log v) * deriv f (p.2 + Real.log v)

/-- The integral over `v > 1` of the taper derivative density. -/
noncomputable def taperDerivativeIntegral (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ v in Ioi (1 : ℝ), taperDerivativeDensity h f p v

/-- A function equal to `1` beyond `Y` has zero derivative beyond `Y`. -/
private theorem deriv_zero_after_plateau {f : ℝ → ℝ} {Y y : ℝ}
    (hplateau : ∀ x, Y ≤ x → f x = 1) (hy : Y < y) : deriv f y = 0 := by
  have he : f =ᶠ[𝓝 y] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact hplateau x (show Y < x from hx).le
  simpa only [deriv_const] using he.deriv_eq

/-- The `y`-derivative of the tapered pressure integral is `2 × taperDerivativeIntegral`, obtained
from the defining improper integral. The derivative integrand has compact support thanks to the
taper plateau, so the compact deficit is differentiated under the integral sign. -/
private theorem taperedPressureFactor_hasDerivAt_y {h Y : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hplateau : ∀ y, Y ≤ y → f y = 1) (hν : 0 < p.1) :
    HasDerivAt (fun y ↦ taperedPressureFactor h f (p.1, y))
      (2 * taperDerivativeIntegral h f p) p.2 := by
  obtain ⟨B, hB, hy⟩ := exists_plateau_radius Y p.2
  have he : (fun y ↦ taperedPressureFactor h f (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y ↦ heatPressureFactor h p.1 - compactDeficit h f B (p.1, y)) := by
    filter_upwards [(continuousAt_id.add_const (Real.log B)).eventually (Ioi_mem_nhds hy)] with y
        hy'
    exact taperedPressureFactor_eq hh hν.le hf.continuous hb hB
        (show Y < y + Real.log B from hy').le hplateau
  have hi : taperDerivativeIntegral h f p =
      (B - 1) * ∫ u in (0 : ℝ)..1, taperDerivativeDensity h f p (1 + (B - 1) * u) := by
    rw [taperDerivativeIntegral, integral_tail_eq_interval hB fun v hv ↦ by
      simp only [taperDerivativeDensity, deriv_zero_after_plateau hplateau (hy.le.trans_lt
        (add_lt_add_right (Real.log_lt_log (zero_lt_one.trans_le hB) hv) _)), mul_zero]]
    simp [add_comm]
  have hpart : ∀ {G : (ℝ × ℝ) → ℝ}, DifferentiableAt ℝ G p →
      HasDerivAt (fun y ↦ G (p.1, y)) (ProfileHistories.parameterPartial G p) p.2 := fun hG ↦ by
    simpa only [ProfileHistories.parameterPartial, Function.comp_def, id_eq, Prod.eta] using
      hG.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦ deficitDensity h f p (1 + (B - 1) * u)
  have hs : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hG : ∀ q ∈ {p : ℝ × ℝ | 0 < p.1}, ∀ u ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ G z.1 z.2) (q, u) :=
    fun q hq u hu ↦ compactDeficit_integrand_smooth hh hf hB q hq u hu
  have hd := (hpart (((ProfileHistories.compact_parameter_integral_smooth hs hG).contDiffAt
    (hs.mem_nhds hν)).differentiableAt (by simp))).const_mul (B - 1)
  have hint : (∫ u in (0 : ℝ)..1, ProfileHistories.parameterPartial (fun q ↦ G q u) p) =
      -2 * ∫ u in (0 : ℝ)..1, taperDerivativeDensity h f p (1 + (B - 1) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hdiff : DifferentiableAt ℝ (fun q ↦ G q u) p :=
      ((hG p hν u hu).comp p (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    refine (hpart hdiff).unique ?_
    have hd := ((((hf.differentiable (by simp) _).hasDerivAt.comp p.2 ((hasDerivAt_id p.2).add_const
      (Real.log (1 + (B - 1) * u)))).pow 2).const_sub 1).const_mul
          (heatDensity h p.1 (1 + (B - 1) * u))
    convert! hd using 1
    simp only [taperDerivativeDensity, Function.comp_apply, id_eq, mul_one, pow_one,
      Nat.cast_ofNat, Nat.reduceSub]
    ring
  rw [ProfileHistories.compact_parameter_integral_parameterPartial hs hG hν, hint] at hd
  rw [hi]
  convert! (hd.const_sub (heatPressureFactor h p.1)).congr_of_eventuallyEq he using 1
  · ring

/-! ## Identification with the physical canonical pressure -/

/-- The coordinates `((1 - t)/s, log X)` of the tapered pressure integral. -/
noncomputable def pressureCoordinates (h : ℝ) (p : SimilarityProfile.PhysicalPoint) : ℝ × ℝ :=
  ((1 - p.1) / p.2.1, Real.log (SimilarityProfile.X h p))

/-- The square of the swirl coefficient in terms of the heat profile and the taper. -/
theorem swirlCoefficient_sq (C h : ℝ) (f : ℝ → ℝ) {p : SimilarityProfile.PhysicalPoint}
    (hs : 0 < p.2.1) :
    TerminalStress.swirlCoefficient C h f p ^ 2 =
      (C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h - 1) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - p.1) / p.2.1) ^ 2 *
        f (Real.log (SimilarityProfile.X h p)) ^ 2 := by
  unfold TerminalStress.swirlCoefficient TerminalStress.physicalHeat
    RadialHeatProfile.spatialProfile RadialHeatProfile.spatialExponent
    TerminalStress.flattening amplitudeExponent
  cas

/-- After the scaling `s ↦ s v`, the squared swirl coefficient is a power of `s` times the tapered
density. -/
private theorem swirlCoefficient_sq_scaled (C : ℝ) {h : ℝ} (f : ℝ → ℝ)
    {p : SimilarityProfile.PhysicalPoint} (hq : 0 < SimilarityProfile.q h p)
    (hs : 0 < p.2.1) {v : ℝ} (hv : 0 < v) :
    TerminalStress.swirlCoefficient C h f (p.1, (p.2.1 * v, p.2.2)) ^ 2 =
      (C ^ 2 / 2 * p.2.1 ^ (-2 * amplitudeExponent h - 1)) *
        taperedDensity h f (pressureCoordinates h p) v := by
  rw [swirlCoefficient_sq C h f (mul_pos hs hv), Real.mul_rpow hs.le hv.le]
  have harg : 2 * (1 - p.1) / (p.2.1 * v) = 2 * ((1 - p.1) / p.2.1) / v := by ring
  have hlog : Real.log (SimilarityProfile.X h (p.1, (p.2.1 * v, p.2.2))) =
      Real.log (SimilarityProfile.X h p) + Real.log v := by
    change Real.log (p.2.1 * v / SimilarityProfile.q h p) =
      Real.log (p.2.1 / SimilarityProfile.q h p) + Real.log v
    rw [show p.2.1 * v / SimilarityProfile.q h p = (p.2.1 / SimilarityProfile.q h p) * v by ring,
      Real.log_mul (div_pos hs hq).ne' hv.ne']
  rw [harg, hlog]
  unfold taperedDensity heatDensity pressureWeight pressureCoordinates
  ring

/-- The squared swirl coefficient is integrable on `(s, ∞)`. -/
theorem swirlCoefficient_sq_integrable (C : ℝ) {h : ℝ} {f : ℝ → ℝ}
    {p : SimilarityProfile.PhysicalPoint} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : p.1 < 1) (hs : 0 < p.2.1) (hf : Continuous f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    IntegrableOn (fun s ↦ TerminalStress.swirlCoefficient C h f (p.1, (s, p.2.2)) ^ 2)
      (Ioi p.2.1) := by
  have hν : 0 ≤ (pressureCoordinates h p).1 := (div_pos (sub_pos.mpr ht) hs).le
  have hi := (taperedDensity_integrable hh hν hf hb (y := (pressureCoordinates h p).2)).const_mul
    (C ^ 2 / 2 * p.2.1 ^ (-2 * amplitudeExponent h - 1))
  have hscl : IntegrableOn
      (fun v ↦ TerminalStress.swirlCoefficient C h f (p.1, (p.2.1 * v, p.2.2)) ^ 2)
      (Ioi (1 : ℝ)) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (swirlCoefficient_sq_scaled C f (SimilarityProfile.q_pos hh hh1 ht) hs
      (zero_lt_one.trans hv)).symm
  simpa only [mul_one] using (integrableOn_Ioi_comp_mul_left_iff
    (fun s ↦ TerminalStress.swirlCoefficient C h f (p.1, (s, p.2.2)) ^ 2) 1 hs).mp hscl

/-- The canonical pressure is `-(C²/2) s^{-2A}` times the tapered pressure integral. The scaling is
done in the physical integral, so the heat argument is `2(1 - t)/s`. -/
private theorem canonicalPressure_eq (C : ℝ) {h : ℝ} (f : ℝ → ℝ)
    {p : SimilarityProfile.PhysicalPoint} (hq : 0 < SimilarityProfile.q h p) (hs : 0 < p.2.1) :
    TerminalStress.canonicalPressure (TerminalStress.swirlCoefficient C h f) p =
      -(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h) *
        taperedPressureFactor h f (pressureCoordinates h p) := by
  have hscl := integral_comp_mul_left_Ioi
    (fun s ↦ TerminalStress.swirlCoefficient C h f (p.1, (s, p.2.2)) ^ 2) 1 hs
  have he : (∫ s in Ioi p.2.1,
      TerminalStress.swirlCoefficient C h f (p.1, (s, p.2.2)) ^ 2) =
      p.2.1 * (∫ v in Ioi (1 : ℝ),
        TerminalStress.swirlCoefficient C h f (p.1, (p.2.1 * v, p.2.2)) ^ 2) := by cas
  have hd : (∫ v in Ioi (1 : ℝ),
      TerminalStress.swirlCoefficient C h f (p.1, (p.2.1 * v, p.2.2)) ^ 2) =
      (C ^ 2 / 2 * p.2.1 ^ (-2 * amplitudeExponent h - 1)) *
        taperedPressureFactor h f (pressureCoordinates h p) := by
    rw [taperedPressureFactor, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact swirlCoefficient_sq_scaled C f hq hs (zero_lt_one.trans hv)
  rw [TerminalStress.canonicalPressure, he, hd, Real.rpow_sub hs, Real.rpow_one]
  cas

/-- The canonical pressure is jointly smooth on the presingular domain `s > 0`; its
differentiability is proved, not assumed. -/
theorem canonicalPressure_contDiffAt (C : ℝ) {h Y : ℝ} {f : ℝ → ℝ}
    {p : SimilarityProfile.PhysicalPoint} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : p.1 < 1) (hs : 0 < p.2.1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hplateau : ∀ y, Y ≤ y → f y = 1) :
    ContDiffAt ℝ ∞ (TerminalStress.canonicalPressure (TerminalStress.swirlCoefficient C h f))
        p := by
  have harg : 0 < (pressureCoordinates h p).1 := div_pos (sub_pos.mpr ht) hs
  have hfac := (taperedPressureFactor_contDiffAt hh hf hb hplateau harg).comp p
    (((contDiffAt_const.sub contDiffAt_fst).div contDiffAt_snd.fst hs.ne').prodMk
      (((SimilarityProfile.inner_smoothAt hh hh1 ht).fst).log
        (div_pos hs (SimilarityProfile.q_pos hh hh1 ht)).ne'))
  have hm : ContDiffAt ℝ ∞ (fun p : SimilarityProfile.PhysicalPoint ↦
      -(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h)) p :=
    contDiffAt_const.mul (contDiffAt_snd.fst.rpow_const_of_ne hs.ne')
  have he : TerminalStress.canonicalPressure (TerminalStress.swirlCoefficient C h f) =ᶠ[𝓝 p]
      (fun p ↦ -(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h) *
        taperedPressureFactor h f (pressureCoordinates h p)) := by
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds ht),
      continuousAt_snd.fst.eventually (Ioi_mem_nhds hs)] with q hqt hqs
    exact canonicalPressure_eq C f (SimilarityProfile.q_pos hh hh1 hqt) hqs
  exact (hm.mul hfac).congr_of_eventuallyEq he

/-! ## The axial derivative of the physical pressure -/

/-- The derivative `∂_z q / q` that converts `z`-derivatives into derivatives in `log X`. -/
noncomputable def logScaleDerivative (h : ℝ) (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p) /
    SimilarityProfile.q h p

/-- `∂_z log X = -∂_z q / q`. -/
theorem logX_hasDerivAt_z {h : ℝ} {p : SimilarityProfile.PhysicalPoint}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ht : p.1 < 1) (hs : 0 < p.2.1) :
    HasDerivAt (fun z ↦ Real.log (SimilarityProfile.X h (p.1, (p.2.1, z))))
      (-logScaleDerivative h p) p.2.2 := by
  have hq := SimilarityProfile.q_pos hh hh1 ht
  have hX : 0 < SimilarityProfile.X h p := div_pos hs hq
  have hd := (((hasDerivAt_const p.2.2 p.2.1).fun_div
    (SimilarityProfile.q_hasDerivAt_z hh hh1 ht) hq.ne').log hX.ne')
  change HasDerivAt (fun z ↦ Real.log (p.2.1 / SimilarityProfile.q h (p.1, (p.2.1, z))))
    (-logScaleDerivative h p) p.2.2
  apply hd.congr_deriv
  unfold logScaleDerivative
  field_simp [hq.ne', hs.ne']; ring

/-- `K²/s = C² s^{-2A-1} H(2(1 - t)/s)²`. -/
private theorem physicalHeat_sq_div (C h : ℝ) {p : SimilarityProfile.PhysicalPoint}
    (hs : 0 < p.2.1) :
    TerminalStress.physicalHeat C (1 + h) p ^ 2 / p.2.1 =
      C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h - 1) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - p.1) / p.2.1) ^ 2 := by
  have he := swirlCoefficient_sq C h (fun _ ↦ 1) hs
  simp only [TerminalStress.swirlCoefficient, TerminalStress.flattening, mul_one,
    one_pow, div_pow, Real.sq_sqrt (show 0 ≤ 2 * p.2.1 by positivity)] at he
  have he' := congrArg (fun a : ℝ ↦ 2 * a) he
  convert! he' using 1 <;> ring

/-- The integral `∫ₛ^∞ K² f f'(log(s/q)) ds/s` in the axial pressure derivative. -/
noncomputable def axialPressureIntegral (C h : ℝ) (f : ℝ → ℝ)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  ∫ s in Ioi p.2.1, TerminalStress.physicalHeat C (1 + h) (p.1, (s, p.2.2)) ^ 2 *
    f (Real.log (s / SimilarityProfile.q h p)) *
    deriv f (Real.log (s / SimilarityProfile.q h p)) / s

/-- The axial pressure integral in terms of the taper derivative integral. -/
private theorem axialPressureIntegral_eq (C : ℝ) {h : ℝ} (f : ℝ → ℝ)
    {p : SimilarityProfile.PhysicalPoint} (hq : 0 < SimilarityProfile.q h p) (hs : 0 < p.2.1) :
    axialPressureIntegral C h f p = C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h) *
      taperDerivativeIntegral h f (pressureCoordinates h p) := by
  let G : ℝ → ℝ := fun s ↦ TerminalStress.physicalHeat C (1 + h) (p.1, (s, p.2.2)) ^ 2 *
    f (Real.log (s / SimilarityProfile.q h p)) * deriv f (Real.log (s / SimilarityProfile.q h p)) /
        s
  have he : (∫ s in Ioi p.2.1, G s) = p.2.1 * ∫ v in Ioi (1 : ℝ), G (p.2.1 * v) := by
    rw [integral_comp_mul_left_Ioi G 1 hs, mul_one, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
  have hscale {v : ℝ} (hv : 0 < v) : G (p.2.1 * v) =
      (C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h - 1)) *
        taperDerivativeDensity h f (pressureCoordinates h p) v := by
    have hlog : Real.log (p.2.1 * v / SimilarityProfile.q h p) =
        Real.log (SimilarityProfile.X h p) + Real.log v := by
      rw [show p.2.1 * v / SimilarityProfile.q h p = (p.2.1 / SimilarityProfile.q h p) * v by ring,
        Real.log_mul (div_pos hs hq).ne' hv.ne']
      rfl
    have harg : 2 * (1 - p.1) / (p.2.1 * v) = 2 * ((1 - p.1) / p.2.1) / v := by ring
    change _ = _
    dsimp only [G]
    rw [show TerminalStress.physicalHeat C (1 + h) (p.1, (p.2.1 * v, p.2.2)) ^ 2 *
        f (Real.log (p.2.1 * v / SimilarityProfile.q h p)) *
        deriv f (Real.log (p.2.1 * v / SimilarityProfile.q h p)) / (p.2.1 * v) =
      (TerminalStress.physicalHeat C (1 + h) (p.1, (p.2.1 * v, p.2.2)) ^ 2 / (p.2.1 * v)) *
        f (Real.log (p.2.1 * v / SimilarityProfile.q h p)) *
        deriv f (Real.log (p.2.1 * v / SimilarityProfile.q h p)) by ring,
      physicalHeat_sq_div C h (mul_pos hs hv), Real.mul_rpow hs.le hv.le, harg, hlog]
    unfold taperDerivativeDensity pressureCoordinates heatDensity pressureWeight
    ring
  unfold axialPressureIntegral
  change (∫ s in Ioi p.2.1, G s) = _
  rw [he]
  have hi : (∫ v in Ioi (1 : ℝ), G (p.2.1 * v)) =
      (C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h - 1)) *
        taperDerivativeIntegral h f (pressureCoordinates h p) := by
    rw [taperDerivativeIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact hscale (zero_lt_one.trans hv)
  rw [hi, Real.rpow_sub hs, Real.rpow_one]
  field_simp [hs.ne']

/-- `∂_z P = (∂_z q/q) × axialPressureIntegral`, including the dependence of the heat profile on the
physical time and of the taper on `q(t, z)`. -/
private theorem canonicalPressure_partialZ (C : ℝ) {h Y : ℝ} {f : ℝ → ℝ}
    {p : SimilarityProfile.PhysicalPoint} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : p.1 < 1) (hs : 0 < p.2.1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hplateau : ∀ y, Y ≤ y → f y = 1) :
    SimilarityProfile.partialZ (TerminalStress.canonicalPressure
      (TerminalStress.swirlCoefficient C h f)) p =
      logScaleDerivative h p * axialPressureIntegral C h f p := by
  have hP := (canonicalPressure_contDiffAt C hh hh1 ht hs hf hb hplateau).differentiableAt (by simp)
  have hd := hP.hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))
  have hd' : HasDerivAt (fun z ↦ TerminalStress.canonicalPressure
      (TerminalStress.swirlCoefficient C h f) (p.1, (p.2.1, z)))
      (SimilarityProfile.partialZ (TerminalStress.canonicalPressure
        (TerminalStress.swirlCoefficient C h f)) p) p.2.2 := by
    simpa only [Function.comp_def, id_eq, Prod.eta, SimilarityProfile.partialZ] using hd
  refine hd'.unique ?_
  have hz := ((taperedPressureFactor_hasDerivAt_y (p := pressureCoordinates h p) hh hf hb hplateau
    (div_pos (sub_pos.mpr ht) hs)).comp p.2.2 (logX_hasDerivAt_z hh hh1 ht hs)).const_mul
      (-(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h))
  have he : (fun z ↦ TerminalStress.canonicalPressure (TerminalStress.swirlCoefficient C h f)
      (p.1, (p.2.1, z))) = fun z ↦
      (-(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h)) *
        taperedPressureFactor h f ((1 - p.1) / p.2.1,
          Real.log (SimilarityProfile.X h (p.1, (p.2.1, z)))) := by
    funext z
    exact canonicalPressure_eq C f (SimilarityProfile.q_pos hh hh1 ht) hs
  rw [he, axialPressureIntegral_eq C f (SimilarityProfile.q_pos hh hh1 ht) hs]
  convert! hz using 1
  ring

/-! ## Quantitative pressure estimates from monotonicity of the heat carrier -/

/-- The spatial heat profile is antitone in `s`. -/
private theorem spatialHeat_antitoneOn {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
    AntitoneOn (RadialHeatProfile.spatialProfile (1 + h) ν) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro v hv
    exact (RadialHeatProfile.spatialProfile_hasDerivAt_s (by linarith) hν
        hv).continuousAt.continuousWithinAt
  · intro v hv
    have hv' : 0 < v := by simpa only [interior_Ioi, Set.mem_Ioi] using hv
    exact (RadialHeatProfile.spatialProfile_hasDerivAt_s (by linarith) hν
        hv').differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' : 0 < v := by simpa only [interior_Ioi, Set.mem_Ioi] using hv
    rw [(RadialHeatProfile.spatialProfile_hasDerivAt_s (by linarith) hν hv').deriv]
    exact (RadialHeatProfile.spatialFirst_neg (by linarith) hν hv').le

/-- For an increasing taper, `0 ≤ taperDerivativeIntegral ≤ H(2ν)² (1 - f(y))`. -/
private theorem taperDerivativeIntegral_bound {h Y : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hmono : ∀ y, 0 ≤ deriv f y) (hplateau : ∀ y, Y ≤ y → f y = 1)
    (hν : 0 < p.1) :
    0 ≤ taperDerivativeIntegral h f p ∧
      taperDerivativeIntegral h f p ≤
        RadialHeatProfile.profile (1 + h) (2 * p.1) ^ 2 * (1 - f p.2) := by
  let g : ℝ → ℝ := fun v ↦ f (p.2 + Real.log v)
  let dg : ℝ → ℝ := fun v ↦ deriv f (p.2 + Real.log v) / v
  let K : ℝ → ℝ := RadialHeatProfile.spatialProfile (1 + h) p.1
  have hd (v : ℝ) (hv : v ∈ Ici (1 : ℝ)) : HasDerivAt g (dg v) v := by
    have hvp : 0 < v := zero_lt_one.trans_le hv
    have he := (hf.differentiable (by simp) (p.2 + Real.log v)).hasDerivAt.comp v
      ((Real.hasDerivAt_log hvp.ne').const_add p.2)
    convert! he using 1
  have hdpos (v : ℝ) (hv : v ∈ Ioi (1 : ℝ)) : 0 ≤ dg v :=
    div_nonneg (hmono _) (zero_lt_one.trans hv).le
  have hg : Tendsto g atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Real.exp (Y - p.2))] with v hv
    have hl : Y - p.2 ≤ Real.log v := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Y - p.2)) hv
    exact (hplateau (p.2 + Real.log v) (by linarith)).symm
  have hdi : IntegrableOn dg (Ioi (1 : ℝ)) := integrableOn_Ioi_deriv_of_nonneg' hd hdpos hg
  have hdi_eq : (∫ v in Ioi (1 : ℝ), dg v) = 1 - f p.2 := by
    simpa only [g, Real.log_one, add_zero] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hdpos hg
  have hK1 : K 1 = RadialHeatProfile.profile (1 + h) (2 * p.1) := by
    simp only [K, RadialHeatProfile.spatialProfile, Real.one_rpow, div_one, one_mul]
  have hpoint (v : ℝ) (hv : v ∈ Ioi (1 : ℝ)) :
      0 ≤ taperDerivativeDensity h f p v ∧
      taperDerivativeDensity h f p v ≤ K 1 ^ 2 * dg v := by
    have hvp : 0 < v := zero_lt_one.trans hv
    have hKpos : 0 ≤ K v :=
      mul_nonneg (Real.rpow_nonneg hvp.le _)
        (RadialHeatProfile.profile_pos (a := 1 + h) (by linarith) (by positivity)).le
    have hKle : K v ≤ K 1 := spatialHeat_antitoneOn hh hν
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) hvp hv.le
    have he : taperDerivativeDensity h f p v = (K v ^ 2 * f (p.2 + Real.log v)) * dg v := by
      rw [taperDerivativeDensity, show heatDensity h p.1 v =
          RadialHeatProfile.spatialProfile (1 + h) p.1 v ^ 2 / v by
        simpa only [TerminalStress.physicalHeat, one_mul, one_pow, sub_sub_cancel, heatDensity,
          pressureWeight] using (physicalHeat_sq_div 1 h (p := (1 - p.1, (v, 0))) hvp).symm]
      dsimp only [K, dg]
      ring
    rw [he]
    exact ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (hb _).1) (hdpos v hv),
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg _) (hb _).2).trans
        (pow_le_pow_left₀ hKpos hKle 2)) (hdpos v hv)⟩
  have hi : IntegrableOn (taperDerivativeDensity h f p) (Ioi (1 : ℝ)) := by
    apply (hdi.const_mul (K 1 ^ 2)).mono'
    · have hy : ContinuousOn (fun v : ℝ ↦ p.2 + Real.log v) (Ioi 0) :=
        continuousOn_const.add (Real.continuousOn_log.mono (fun v hv ↦ ne_of_gt hv))
      exact ((((heatDensity_continuousOn hh hν.le).mul (hf.continuous.comp_continuousOn hy)).mul
        ((hf.continuous_deriv (by simp)).comp_continuousOn hy)).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint v hv).1]
      exact (hpoint v hv).2
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun v hv ↦ (hpoint v hv).1, ?_⟩
  have hle := setIntegral_mono_on hi (hdi.const_mul (K 1 ^ 2)) measurableSet_Ioi
    fun v hv ↦ (hpoint v hv).2
  simpa only [taperDerivativeIntegral, integral_const_mul, hdi_eq, hK1] using hle

/-- `|∂_z P| ≤ |∂_z q/q| K² (1 - f(log X))`. -/
private theorem canonicalPressure_partialZ_bound (C : ℝ) {h Y : ℝ} {f : ℝ → ℝ}
    {p : SimilarityProfile.PhysicalPoint} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : p.1 < 1) (hs : 0 < p.2.1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hmono : ∀ y, 0 ≤ deriv f y)
    (hplateau : ∀ y, Y ≤ y → f y = 1) :
    |SimilarityProfile.partialZ (TerminalStress.canonicalPressure
      (TerminalStress.swirlCoefficient C h f)) p| ≤
      |logScaleDerivative h p| * TerminalStress.physicalHeat C (1 + h) p ^ 2 *
        (1 - f (Real.log (SimilarityProfile.X h p))) := by
  have hbnd := taperDerivativeIntegral_bound (p := pressureCoordinates h p) hh hf hb hmono hplateau
    (div_pos (sub_pos.mpr ht) hs)
  have hc : 0 ≤ C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.le _)
  have hK : TerminalStress.physicalHeat C (1 + h) p ^ 2 =
      C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h) *
      RadialHeatProfile.profile (1 + h) (2 * (1 - p.1) / p.2.1) ^ 2 := by
    have he := physicalHeat_sq_div C h hs
    rw [Real.rpow_sub hs, Real.rpow_one] at he
    apply (div_left_inj₀ hs.ne').mp
    convert! he using 1
    ring
  have he : 2 * (pressureCoordinates h p).1 = 2 * (1 - p.1) / p.2.1 := by
    dsimp [pressureCoordinates]
    ring
  have hle := mul_le_mul_of_nonneg_left hbnd.2 hc
  rw [canonicalPressure_partialZ C hh hh1 ht hs hf hb hplateau, abs_mul, mul_assoc,
    axialPressureIntegral_eq C f (SimilarityProfile.q_pos hh hh1 ht) hs,
    abs_of_nonneg (mul_nonneg hc hbnd.1), hK]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [he, mul_assoc] at hle ⊢
  exact hle

/-- `∂_z q/q = 2η/(q^D L)`. -/
theorem logScaleDerivative_eq {h : ℝ} {p : SimilarityProfile.PhysicalPoint}
    (hq : 0 < SimilarityProfile.q h p) :
    logScaleDerivative h p = 2 * SimilarityProfile.eta h p /
      (SimilarityProfile.q h p ^ CoordinateAlgebra.D h *
          CoordinateAlgebra.L h (SimilarityProfile.eta h p)) := by
  unfold logScaleDerivative CoordinateAlgebra.qAxial
  rw [div_right_comm, mul_div_cancel_right₀ _ hq.ne']

/-! ## The outgoing taper and its terminal edge estimate -/

/-- The outgoing tail shape shifted to start at `y₀`. -/
noncomputable def outgoingTaper (d : OutgoingTail.TailData) (y0 y : ℝ) : ℝ :=
  OutgoingTail.tailShape d (y - y0)

/-- The outgoing taper is smooth. -/
theorem outgoingTaper_contDiff (d : OutgoingTail.TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (outgoingTaper d y0) :=
  (OutgoingTail.tailShape_contDiff d).comp (contDiff_id.sub contDiff_const)

/-- Its derivative is the shifted tail shape derivative. -/
private theorem outgoingTaper_deriv (d : OutgoingTail.TailData) (y0 y : ℝ) :
    deriv (outgoingTaper d y0) y = OutgoingTail.tailShapeDeriv d (y - y0) := by
  have h := ((OutgoingTail.tailShape_hasDerivAt d (y - y0)).comp y
    ((hasDerivAt_id y).sub_const y0)).deriv
  simp only [mul_one] at h
  exact h

/-- `0 ≤ taper ≤ 1`. -/
theorem outgoingTaper_bounds (d : OutgoingTail.TailData) (y0 y : ℝ) :
    0 ≤ outgoingTaper d y0 y ∧ outgoingTaper d y0 y ≤ 1 :=
  ⟨(OutgoingTail.tailShape_pos d _).le, (OutgoingTail.tailShape_bounds d _).2⟩

/-- The taper is increasing. -/
theorem outgoingTaper_deriv_nonneg (d : OutgoingTail.TailData) (y0 y : ℝ) :
    0 ≤ deriv (outgoingTaper d y0) y := by
  rw [outgoingTaper_deriv]
  exact OutgoingTail.tailShapeDeriv_nonneg d _

/-- The taper equals `1` from `y₀ + 3` on. -/
theorem outgoingTaper_plateau (d : OutgoingTail.TailData) (y0 y : ℝ) (hy : y0 + 3 ≤ y) :
    outgoingTaper d y0 y = 1 := OutgoingTail.tailShape_late d (by linarith)

/-- The canonical pressure of the outgoing terminal profile. -/
noncomputable def outgoingPressure (C : ℝ) (d : OutgoingTail.TailData) (y0 : ℝ) :
    SimilarityProfile.PhysicalProfile :=
  TerminalStress.canonicalPressure (TerminalStress.swirlCoefficient C d.h (outgoingTaper d y0))

/-- The expanded formula for `∂_z` of the outgoing pressure used in the terminal edge chart, with
integration in the physical `s = r²/2`. -/
theorem outgoingPressure_partialZ (C : ℝ) (d : OutgoingTail.TailData) (y0 : ℝ)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    SimilarityProfile.partialZ (outgoingPressure C d y0) p =
      logScaleDerivative d.h p * ∫ s in Ioi p.2.1,
        TerminalStress.physicalHeat C (1 + d.h) (p.1, (s, p.2.2)) ^ 2 *
          OutgoingTail.tailShape d (Real.log (s / SimilarityProfile.q d.h p) - y0) *
          OutgoingTail.tailShapeDeriv d (Real.log (s / SimilarityProfile.q d.h p) - y0) / s := by
  have he := canonicalPressure_partialZ C d.h_pos d.h_lt_half ht hs (outgoingTaper_contDiff d y0)
    (outgoingTaper_bounds d y0) (outgoingTaper_plateau d y0)
  simpa only [outgoingPressure, axialPressureIntegral, outgoingTaper_deriv, outgoingTaper] using he

/-! ## Compact support of the terminal forcing and its positive mass -/

/-- A continuous function that vanishes eventually is integrable on `(r, ∞)`. -/
theorem integrableOn_Ioi_of_eventually_zero {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Ioi 0)) (hz : g =ᶠ[atTop] fun _ ↦ 0) :
    IntegrableOn g (Ioi r) := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 hz
  have hi : IntegrableOn g (Icc r (max r b)) :=
    (hg.mono (fun u hu ↦ hr.trans_le (And.left hu))).integrableOn_Icc
  apply (hi.integrable_indicator measurableSet_Icc).integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  by_cases hm : u ≤ max r b
  · simp only [indicator_of_mem (show u ∈ Icc r (max r b) from ⟨hu.le, hm⟩)]
  · rw [indicator_of_notMem (show u ∉ Icc r (max r b) from fun h ↦ hm h.2),
      hb u ((le_max_right r b).trans (le_of_not_ge hm))]

/-- With a taper plateau, the three integrands of the backward stress formula are integrable on
`(r, ∞)`. -/
theorem terminal_forcing_integrable (C : ℝ) {h t z r Y : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hplateau : ∀ y, Y ≤ y → f y = 1) :
    IntegrableOn (fun u ↦ u ^ 2 * TerminalStress.viscousResidual
      (TerminalStress.heatAmplitude C (1 + h) t)
      (TerminalStress.radialSlice (TerminalStress.flattening h f) t z) u) (Ioi r) ∧
    IntegrableOn (TerminalStress.correction (TerminalStress.heatAmplitude C (1 + h) t)
      (TerminalStress.radialSlice (TerminalStress.flattening h f) t z)) (Ioi r) ∧
    IntegrableOn (fun u ↦ u ^ 2 * TerminalStress.timeResidual C h f t z u) (Ioi r) := by
  let K := TerminalStress.heatAmplitude C (1 + h) t
  let g := TerminalStress.radialSlice (TerminalStress.flattening h f) t z
  have hK (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ K u :=
    TerminalStress.heatAmplitude_contDiffAt C (by linarith) ht hu
  have hlx (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞
      (fun u ↦ Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t u z))) u := by
    have hX :=
        (SimilarityProfile.inner_smoothAt hh hh1 (p := TerminalStress.radiusPoint t u z) ht).fst
    exact (hX.log (div_pos (by dsimp [TerminalStress.radiusPoint]; positivity)
        (SimilarityProfile.q_pos hh hh1 ht)).ne').comp u
            (TerminalStress.radiusPoint_contDiff t z).contDiffAt
  have hg (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ g u := hf.contDiffAt.comp u (hlx u hu)
  have hgd (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ (deriv g) u :=
    (hg u hu).derivWithin (by simp)
  have hgdd (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ (deriv (deriv g)) u :=
    (hgd u hu).derivWithin (by simp)
  have hKd (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ (deriv K) u :=
    (hK u hu).derivWithin (by simp)
  have hfp : f =ᶠ[atTop] fun _ ↦ 1 := eventually_atTop.2 ⟨Y, hplateau⟩
  have hgp : g =ᶠ[atTop] fun _ ↦ 1 := TerminalStress.radial_flattening_plateau hh hh1 ht hfp
  have hgp' := TerminalStress.deriv_eventually_zero_of_eventually_const hgp
  have hgp'' := TerminalStress.deriv_eventually_zero_of_eventually_const hgp'
  have hfp' := (TerminalStress.logX_radial_tendsto (z := z) hh hh1 ht).eventually
    (TerminalStress.deriv_eventually_zero_of_eventually_const hfp)
  refine ⟨integrableOn_Ioi_of_eventually_zero hr ?_ ?_,
    integrableOn_Ioi_of_eventually_zero hr ?_ ?_, integrableOn_Ioi_of_eventually_zero hr ?_ ?_⟩
  · exact fun u hu ↦ ((continuousAt_id.pow 2).mul
      (((hK u hu).continuousAt.neg.mul ((hgdd u hu).continuousAt.add
        ((hgd u hu).continuousAt.div continuousAt_id hu.ne'))).sub
          ((continuousAt_const.mul (hKd u hu).continuousAt).mul
              (hgd u hu).continuousAt))).continuousWithinAt
  · filter_upwards [hgp', hgp''] with u hu hu'
    change u ^ 2 * TerminalStress.viscousResidual K g u = 0
    simp only [TerminalStress.viscousResidual, hu, hu', zero_div, add_zero, mul_zero, sub_zero]
  · exact fun u hu ↦ (((continuousAt_id.mul (hK u hu).continuousAt).sub
      ((continuousAt_id.pow 2).mul (hKd u hu).continuousAt)).mul
          (hgd u hu).continuousAt).continuousWithinAt
  · filter_upwards [hgp'] with u hu
    change TerminalStress.correction K g u = 0
    simp only [TerminalStress.correction, hu, mul_zero]
  · exact fun u hu ↦ ((continuousAt_id.pow 2).mul
      (((hK u hu).continuousAt.mul ((hf.continuous_deriv (by simp)).continuousAt.comp
        (hlx u hu).continuousAt)).div_const _)).continuousWithinAt
  · filter_upwards [hfp'] with u hu
    simp only [TerminalStress.timeResidual, hu, mul_zero, zero_div]

/-- A positive lower bound for the backward angular stress by the remaining mass `1 - f(log X)`, as
in Proposition A.10; the plateau of the taper discharges every integrability hypothesis. -/
theorem terminalStress_ge_mass {C h t z r R Y : ℝ} {f : ℝ → ℝ}
    (hC : 0 < C) (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    (hr : 0 < r) (hrR : r ≤ R) (hf : ContDiff ℝ ∞ f) (hmono : ∀ y, 0 ≤ deriv f y)
    (hplateau : ∀ y, Y ≤ y → f y = 1)
    (hR : Y ≤ Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t R z))) :
    (r * TerminalStress.heatAmplitude C (1 + h) t R / (2 * TerminalStress.timeDenominator h t z)) *
      (1 - f (Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t r z)))) ≤
        TerminalStress.terminalStress C h f t z r := by
  let K := TerminalStress.heatAmplitude C (1 + h) t
  let g := TerminalStress.radialSlice (TerminalStress.flattening h f) t z
  have hK : ∀ u ∈ Ici r, DifferentiableAt ℝ K u := fun u hu ↦
    (TerminalStress.heatAmplitude_contDiffAt C (by linarith) ht (hr.trans_le hu)).differentiableAt
        (by simp)
  have hF : ∀ u ∈ Ici r, ContDiffAt ℝ 2 g u := fun u hu ↦
    TerminalStress.flattening_radial_contDiffAt hh hh1 ht (hr.trans_le hu)
      (hf.of_le (WithTop.coe_le_coe.mpr le_top))
  have hgp : g =ᶠ[atTop] fun _ ↦ 1 :=
    TerminalStress.radial_flattening_plateau hh hh1 ht (eventually_atTop.2 ⟨Y, hplateau⟩)
  have hlim : Tendsto g atTop (𝓝 1) := tendsto_const_nhds.congr' hgp.symm
  have hinc : ∀ u ∈ Ici r, 0 ≤ deriv g u := fun u hu ↦ by
    rw [(TerminalStress.flattening_radial_hasDerivAt hh hh1 ht (hr.trans_le hu)
      (hf.differentiable (by simp) _)).deriv]
    exact div_nonneg (mul_nonneg (by norm_num) (hmono _)) (hr.trans_le hu).le
  have hi := terminal_forcing_integrable C (z := z) hh hh1 ht hr hf hplateau
  have hfi : IntegrableOn (deriv g) (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun u hu ↦ ((hF u hu).differentiableAt (by norm_num)).hasDerivAt)
      (fun u hu ↦ hinc u (show r ≤ u from le_of_lt hu)) hlim
  have hcompare : ∀ u ∈ Ioi r,
      (r ^ 3 * K R / (2 * TerminalStress.timeDenominator h t z)) * deriv g u ≤
        u ^ 2 * TerminalStress.timeResidual C h f t z u := by
    intro u hu
    by_cases huR : u ≤ R
    · exact TerminalStress.timeResidual_lower_comparison hC hh hh1 ht hr hu.le huR
        (hf.differentiable (by simp) _) (hmono _)
    · have hRu : R < u := lt_of_not_ge huR
      have hR0 := hr.trans_le hrR
      have hq := SimilarityProfile.q_pos hh hh1 (p := (t, (0, z))) ht
      have hy : Y < Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t u z)) := by
        refine hR.trans_lt (Real.log_lt_log
          (div_pos (by dsimp [TerminalStress.radiusPoint]; positivity) hq) ?_)
        change (R ^ 2 / 2) / SimilarityProfile.q h (t, (0, z)) <
          (u ^ 2 / 2) / SimilarityProfile.q h (t, (0, z))
        exact (div_lt_div_iff_of_pos_right hq).mpr
            (by linarith [pow_lt_pow_left₀ hRu hR0.le two_ne_zero])
      have hdf := deriv_zero_after_plateau hplateau hy
      rw [(TerminalStress.flattening_radial_hasDerivAt hh hh1 ht (hr.trans hu)
        (hf.differentiable (by simp) _)).deriv, hdf]
      simp only [TerminalStress.timeResidual, hdf, mul_zero, zero_div, le_refl]
  have hm := TerminalStress.backwardStress_ge_mass hr hK hF hi.1 hi.2.1 hi.2.2
    (TerminalStress.boundary_tendsto_zero_of_plateau K hgp) hfi hlim
    (fun u hu ↦ (TerminalStress.heatAmplitude_pos hC (by linarith) ht (hr.trans_le hu)).le)
    (fun u hu ↦ (TerminalStress.heatAmplitude_deriv_neg hC (by linarith) ht (hr.trans hu)).le)
    hinc hcompare
  have he : (fun u ↦ TerminalStress.leadingResidual C h f t u z) =
      (fun u ↦ TerminalStress.timeResidual C h f t z u + TerminalStress.viscousResidual K g u) :=
    funext fun u ↦ TerminalStress.leadingResidual_eq_time_add C h f t u z
  rw [TerminalStress.terminalStress, he]
  convert! hm using 1
  dsimp [K, g, TerminalStress.radialSlice, TerminalStress.flattening]
  field_simp [hr.ne', (TerminalStress.timeDenominator_pos hh hh1 (z := z) ht).ne']

/-! ## The backward axial pressure stress -/

/-- The backward axial stress `r⁻¹ ∫_{r²/2}^∞ ∂_z P ds`; since `ds = r dr` this is the cylindrical
backward primitive with weight `r`. -/
noncomputable def axialBackwardStress (C h : ℝ) (f : ℝ → ℝ) (t z r : ℝ) : ℝ :=
  (∫ s in Ioi (r ^ 2 / 2), SimilarityProfile.partialZ (TerminalStress.canonicalPressure
    (TerminalStress.swirlCoefficient C h f)) (t, (s, z))) / r

/-- If the taper reaches its plateau by radius `R`, then
`|T_z| ≤ ((R² - r²)/(2r)) |∂_z q/q| K² (1 - f)`. -/
theorem axialBackwardStress_bound {C h t z r R Y : ℝ} {f : ℝ → ℝ}
    (hC : 0 < C) (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    (hr : 0 < r) (hrR : r ≤ R) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hmono : ∀ y, 0 ≤ deriv f y)
    (hplateau : ∀ y, Y ≤ y → f y = 1)
    (hR : Y ≤ Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t R z))) :
    IntegrableOn (fun s ↦ SimilarityProfile.partialZ (TerminalStress.canonicalPressure
      (TerminalStress.swirlCoefficient C h f)) (t, (s, z))) (Ioi (r ^ 2 / 2)) ∧
    |axialBackwardStress C h f t z r| ≤ ((R ^ 2 - r ^ 2) / (2 * r)) *
      |logScaleDerivative h (TerminalStress.radiusPoint t r z)| *
      TerminalStress.heatAmplitude C (1 + h) t r ^ 2 *
      (1 - f (Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t r z)))) := by
  let p := TerminalStress.radiusPoint t r z
  let P := TerminalStress.canonicalPressure (TerminalStress.swirlCoefficient C h f)
  let g : ℝ → ℝ := fun s ↦ SimilarityProfile.partialZ P (t, (s, z))
  let B := |logScaleDerivative h p| * TerminalStress.physicalHeat C (1 + h) p ^ 2 *
    (1 - f (Real.log (SimilarityProfile.X h p)))
  have ha : 0 < r ^ 2 / 2 := by positivity
  have hRpos : 0 < R := hr.trans_le hrR
  have hS : r ^ 2 / 2 ≤ R ^ 2 / 2 := by nlinarith
  have hq : 0 < SimilarityProfile.q h p := SimilarityProfile.q_pos hh hh1 ht
  have hmonof : Monotone f := monotone_of_deriv_nonneg (hf.differentiable (by simp)) hmono
  have hpoint (s : ℝ) (hs : r ^ 2 / 2 ≤ s) : |g s| ≤ B := by
    have hsp : 0 < s := ha.trans_le hs
    have hbound :=
        canonicalPressure_partialZ_bound C (p := (t, (s, z))) hh hh1 ht hsp hf hb hmono hplateau
    have hK : TerminalStress.physicalHeat C (1 + h) (t, (s, z)) ≤
        TerminalStress.physicalHeat C (1 + h) p :=
      mul_le_mul_of_nonneg_left (spatialHeat_antitoneOn hh (sub_pos.mpr ht) ha hsp hs) hC.le
    have hK0 : 0 ≤ TerminalStress.physicalHeat C (1 + h) (t, (s, z)) :=
      (mul_pos hC (mul_pos (Real.rpow_pos_of_pos hsp _) (RadialHeatProfile.profile_pos (by linarith)
        (div_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr ht).le) hsp.le)))).le
    have hKsq := pow_le_pow_left₀ hK0 hK 2
    have hlog : Real.log (SimilarityProfile.X h p) ≤
        Real.log (SimilarityProfile.X h (t, (s, z))) :=
      Real.log_le_log (div_pos ha hq) ((div_le_div_iff_of_pos_right hq).mpr hs)
    have hfdec := sub_le_sub_left (hmonof hlog) 1
    exact hbound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hKsq (abs_nonneg _)) hfdec
      (sub_nonneg.mpr (hb _).2) (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hzero (s : ℝ) (hs : R ^ 2 / 2 < s) : g s = 0 := by
    have hsp : 0 < s := (show 0 < R ^ 2 / 2 by positivity).trans hs
    have hy : Y ≤ Real.log (SimilarityProfile.X h (t, (s, z))) :=
      hR.trans (Real.log_le_log (div_pos (by positivity : 0 < R ^ 2 / 2) hq)
        ((div_le_div_iff_of_pos_right hq).mpr hs.le))
    have hbound :=
        canonicalPressure_partialZ_bound C (p := (t, (s, z))) hh hh1 ht hsp hf hb hmono hplateau
    rw [hplateau _ hy, sub_self, mul_zero] at hbound
    exact abs_nonpos_iff.mp hbound
  have hcont : ContinuousOn g (Ioi 0) := by
    intro s hs
    have hd : ContDiffAt ℝ ∞ (SimilarityProfile.partialZ P) (t, (s, z)) :=
      ((canonicalPressure_contDiffAt C (p := (t, (s, z))) hh hh1 ht hs hf hb hplateau).fderiv_right
        (by simp)).clm_apply contDiffAt_const
    exact ((hd.comp s
      (contDiffAt_const.prodMk
          (contDiffAt_id.prodMk contDiffAt_const))).continuousAt).continuousWithinAt
  have hi : IntegrableOn g (Ioi (r ^ 2 / 2)) := integrableOn_Ioi_of_eventually_zero ha hcont
    ((eventually_gt_atTop _).mono hzero)
  refine ⟨hi, ?_⟩
  have hnorm : |∫ s in Ioi (r ^ 2 / 2), g s| ≤ B * (R ^ 2 / 2 - r ^ 2 / 2) := by
    rw [integral_tail_eq_interval hS hzero]
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := B)
      (a := r ^ 2 / 2) (b := R ^ 2 / 2)
      (fun s hs ↦ by
        rw [uIoc_of_le hS] at hs
        simpa only [Real.norm_eq_abs] using hpoint s hs.1.le)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hS)] using he
  rw [axialBackwardStress, abs_div, abs_of_pos hr]
  exact (div_le_div_of_nonneg_right hnorm hr.le).trans_eq (by
    dsimp [B, p, TerminalStress.physicalHeat, TerminalStress.heatAmplitude,
      TerminalStress.radiusPoint, RadialHeatProfile.radialProfile]; ring)

/-! ## Coarse angular/axial tilt on a fixed terminal annulus -/

/-- The constant `2(Λ - 1)Λ^A/(1 - 2h)` of the coarse tilt estimate. -/
noncomputable def tiltConstant (h Λ : ℝ) : ℝ :=
  (2 / (1 - 2 * h)) * (Λ - 1) / Λ ^ (-amplitudeExponent h)

/-- On an annulus with `R² ≤ Λ r²`, `|T_z|/T_θ ≤ tiltConstant × q^{1-D} K`; the factor `q^{1-D} K`
is then bounded by the released amplitude. -/
private theorem terminal_tilt_bound {C h t z r R Y Λ : ℝ} {f : ℝ → ℝ}
    (hC : 0 < C) (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    (hr : 0 < r) (hrR : r ≤ R) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hmono : ∀ y, 0 ≤ deriv f y)
    (hplateau : ∀ y, Y ≤ y → f y = 1)
    (hR : Y ≤ Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t R z)))
    (hΛ : 1 ≤ Λ) (hRΛ : R ^ 2 ≤ Λ * r ^ 2)
    (hinside : f (Real.log (SimilarityProfile.X h (TerminalStress.radiusPoint t r z))) < 1) :
    0 < TerminalStress.terminalStress C h f t z r ∧
    |axialBackwardStress C h f t z r| / TerminalStress.terminalStress C h f t z r ≤
      tiltConstant h Λ *
          SimilarityProfile.q h (TerminalStress.radiusPoint t r z) ^ (1 - CoordinateAlgebra.D h) *
        TerminalStress.heatAmplitude C (1 + h) t r := by
  let p := TerminalStress.radiusPoint t r z
  let q := SimilarityProfile.q h p
  let K := TerminalStress.heatAmplitude C (1 + h) t r
  let E := 1 - f (Real.log (SimilarityProfile.X h p))
  let b := Λ ^ (-amplitudeExponent h)
  let c := 2 / (1 - 2 * h)
  let S := TerminalStress.terminalStress C h f t z r
  have hq : 0 < q := SimilarityProfile.q_pos hh hh1 ht
  have hK : 0 < K := TerminalStress.heatAmplitude_pos hC (by linarith) ht hr
  have hE : 0 < E := sub_pos.mpr hinside
  have hbpos : 0 < b := Real.rpow_pos_of_pos (zero_lt_one.trans_le hΛ) _
  have hc : 0 < c := div_pos (by norm_num) (by linarith)
  have hQ := TerminalStress.timeDenominator_pos (z := z) hh hh1 ht
  have hm := terminalStress_ge_mass hC hh hh1 ht hr hrR hf hmono hplateau hR
  have hcarrier : Λ ^ (-amplitudeExponent h) * TerminalStress.heatAmplitude C (1 + h) t r ≤
      TerminalStress.heatAmplitude C (1 + h) t R := by
    have ha1 : 1 < 1 + h := by linarith
    have hanti : AntitoneOn (RadialHeatProfile.profile (1 + h)) (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        ((RadialHeatProfile.profile_contDiffOn ha1).continuousOn.mono Ioi_subset_Ici_self) ?_ ?_ <;>
        rw [interior_Ioi]
      · exact fun u hu ↦
          (RadialHeatProfile.profile_hasDerivAt ha1 hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hu)]
        exact (RadialHeatProfile.profile_derivWithin_neg ha1 hu.le).le
    have hR0 : 0 < R := hr.trans_le hrR
    have ha : 0 < r ^ 2 / 2 := by positivity
    have hb : 0 < R ^ 2 / 2 := by positivity
    have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
    have hpow : Λ ^ (-amplitudeExponent h) * (r ^ 2 / 2) ^ (-amplitudeExponent h) ≤
        (R ^ 2 / 2) ^ (-amplitudeExponent h) := by
      rw [← Real.mul_rpow hΛp.le ha.le]
      exact Real.rpow_le_rpow_of_nonpos hb (by linarith) (by dsimp [amplitudeExponent]; linarith)
    have harg : 2 * (1 - t) / (R ^ 2 / 2) ≤ 2 * (1 - t) / (r ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) ha (by linarith [pow_le_pow_left₀ hr.le hrR 2])
    have hH := hanti (div_pos (by positivity) hb) (div_pos (by positivity) ha) harg
    have hHa := (RadialHeatProfile.profile_pos (a := 1 + h) (by linarith)
      (show 0 ≤ 2 * (1 - t) / (r ^ 2 / 2) by positivity)).le
    have heC := mul_le_mul_of_nonneg_left (mul_le_mul hpow hH hHa (Real.rpow_nonneg hb.le _)) hC.le
    simpa only [TerminalStress.heatAmplitude, RadialHeatProfile.radialProfile_source_formula,
      amplitudeExponent, mul_assoc, mul_left_comm, mul_comm] using heC
  have hTq : TerminalStress.timeDenominator h t z ≤ SimilarityProfile.q h (t, (0, z)) := by
    have hL : CoordinateAlgebra.L h (SimilarityProfile.eta h (t, (0, z))) ≤ 1 := by
      unfold CoordinateAlgebra.L
      linarith [mul_nonneg hh.le (sq_nonneg (SimilarityProfile.eta h (t, (0, z))))]
    exact (mul_le_mul_of_nonneg_left hL
        (SimilarityProfile.q_pos hh hh1 (p := (t, (0, z))) ht).le).trans_eq
      (mul_one _)
  have hlow : r * b * K / (2 * q) * E ≤ S := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hE.le) hm
    calc
      _ ≤ r * TerminalStress.heatAmplitude C (1 + h) t R / (2 * q) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg hr.le
            (TerminalStress.heatAmplitude_pos hC (by linarith) ht (hr.trans_le hrR)).le)
        (by positivity) (mul_le_mul_of_nonneg_left hTq (by norm_num))
  have hS : 0 < S :=
      (mul_pos (div_pos (mul_pos (mul_pos hr hbpos) hK) (by positivity)) hE).trans_le hlow
  refine ⟨hS, ?_⟩
  have hax := (axialBackwardStress_bound hC hh hh1 ht hr hrR hf hb hmono hplateau hR).2
  have hlength : (R ^ 2 - r ^ 2) / (2 * r) ≤ (Λ - 1) * r / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlsd : |logScaleDerivative h p| ≤ c * q ^ (-CoordinateAlgebra.D h) := by
    have heta := SimilarityProfile.eta_sq_lt_one hh hh1 (p := p) ht
    have heta1 : |SimilarityProfile.eta h p| ≤ 1 := ((sq_lt_one_iff_abs_lt_one _).mp heta).le
    have hL := SimilarityProfile.L_pos hh hh1 (p := p) ht
    have hL0 : 1 - 2 * h ≤ CoordinateAlgebra.L h (SimilarityProfile.eta h p) := by
      unfold CoordinateAlgebra.L
      linarith [mul_le_mul_of_nonneg_left heta.le hh.le]
    have hh0 : 0 < 1 - 2 * h := by linarith
    have hpow := Real.rpow_pos_of_pos hq (CoordinateAlgebra.D h)
    rw [logScaleDerivative_eq hq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (mul_pos hpow hL)]
    calc
      _ ≤ 2 / (q ^ CoordinateAlgebra.D h * CoordinateAlgebra.L h (SimilarityProfile.eta h p)) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hpow hL).le
      _ ≤ 2 / (q ^ CoordinateAlgebra.D h * (1 - 2 * h)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hpow hh0)
          (mul_le_mul_of_nonneg_left hL0 hpow.le)
      _ = _ := by
        rw [Real.rpow_neg hq.le]
        dsimp only [c]
        field_simp [hpow.ne', hh0.ne']
  have hB : |axialBackwardStress C h f t z r| ≤
      ((Λ - 1) * r / 2) * (c * q ^ (-CoordinateAlgebra.D h)) * K ^ 2 * E :=
    hax.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hlength hlsd
      (abs_nonneg _) (div_nonneg (mul_nonneg (sub_nonneg.mpr hΛ) hr.le) (by norm_num)))
        (sq_nonneg K)) hE.le)
  let M := tiltConstant h Λ * q ^ (1 - CoordinateAlgebra.D h) * K
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hΛ)) hbpos.le)
      (Real.rpow_nonneg hq.le _)) hK.le
  have halg : ((Λ - 1) * r / 2) * (c * q ^ (-CoordinateAlgebra.D h)) * K ^ 2 * E =
      M * (r * b * K / (2 * q) * E) := by
    dsimp only [M, tiltConstant, b, c]
    rw [Real.rpow_sub hq, Real.rpow_one, Real.rpow_neg hq.le]
    field_simp [hq.ne', (Real.rpow_pos_of_pos hq (CoordinateAlgebra.D h)).ne',
      show Λ ^ (-amplitudeExponent h) ≠ 0 from hbpos.ne', show 1 - 2 * h ≠ 0 by linarith]
  exact (div_le_iff₀ hS).mpr (hB.trans (halg.trans_le (mul_le_mul_of_nonneg_left hlow hM)))

/-! ## Uniform smallness from the constructed release -/

/-- The carrier normalization `outgoingAmplitude × K^A`, the same as in
`ParametricHeatTail.physicalEdit_heat_carrier`. -/
noncomputable def releasedNormalization (d : OutgoingTail.TailData) (K : ℝ) : ℝ :=
  HeatTailEdit.outgoingAmplitude d * K ^ amplitudeExponent d.h

/-- The released normalization is positive. -/
theorem releasedNormalization_pos (d : OutgoingTail.TailData) {K : ℝ} (hK : 0 < K) :
    0 < releasedNormalization d K :=
  mul_pos (HeatTailEdit.outgoingAmplitude_pos d) (Real.rpow_pos_of_pos hK _)

/-- The parametric heat edit equals the physical heat carrier times the outgoing taper after the
switch; the diffusion identity is proved from the similarity coordinates. -/
theorem physicalEdit_eq_released_carrier (d : OutgoingTail.TailData) {K : ℝ} (hK : 0 < K)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1 / 2 ≤ Real.log (SimilarityProfile.X d.h p / K) + 1 / 5) :
    SimilarityProfile.q d.h p ^ (-amplitudeExponent d.h) *
      ParametricHeatTail.physicalEdit d K (SimilarityProfile.eta d.h p)
          (SimilarityProfile.X d.h p) =
        TerminalStress.physicalHeat (releasedNormalization d K) (1 + d.h) p *
          outgoingTaper d (Real.log K - 1 / 5) (Real.log (SimilarityProfile.X d.h p)) := by
  have hq := SimilarityProfile.q_pos d.h_pos d.h_lt_half ht
  have hτ : 1 - p.1 = SimilarityProfile.q d.h p * (1 - SimilarityProfile.eta d.h p ^ 2) :=
    SimilarityCoordinates.tau_coordinate_identity (by linarith [d.h_pos])
      (by linarith [d.h_lt_half]) (p := (1 - p.1, p.2.2)) (sub_pos.mpr ht)
  have hν : ParametricHeatTail.diffusion (SimilarityProfile.eta d.h p) =
      (1 - p.1) / SimilarityProfile.q d.h p := by
    rw [hτ]
    unfold ParametricHeatTail.diffusion
    cas
  have he := ParametricHeatTail.physicalEdit_heat_carrier d hK hq hs hν hfull
  have hlog : Real.log (SimilarityProfile.X d.h p / K) + 1 / 5 =
      Real.log (SimilarityProfile.X d.h p) - (Real.log K - 1 / 5) := by
    unfold SimilarityProfile.X
    rw [Real.log_div (div_pos hs hq).ne' hK.ne']
    ring
  simp only [SimilarityProfile.X] at hlog
  rw [hlog] at he
  simpa only [SimilarityProfile.X, TerminalStress.physicalHeat, releasedNormalization,
    outgoingTaper, HeatTailEdit.exponent, amplitudeExponent] using he

/-- Before `y₀ + 3` the taper is below one. -/
theorem outgoingTaper_lt_one (d : OutgoingTail.TailData) {y0 y : ℝ} (hy : y < y0 + 3) :
    outgoingTaper d y0 y < 1 := by
  have hδ : 0 < y0 + 3 - y := by linarith
  have he := TerminalStress.tailShape_deficit d (y0 + 3 - y)
  have hp := mul_pos (mul_pos d.rho_pos (FlatCutoff.edge_pos 4 hδ))
    (TerminalStress.taperFactor_pos (y0 + 3 - y))
  rw [show 3 - (y0 + 3 - y) = y - y0 by ring] at he
  change OutgoingTail.tailShape d (y - y0) < 1
  linarith

/-- `|T_z|/T_θ ≤ 16Λ(Λ - 1) E_final h⁴`, uniformly in spacetime, in the terminal scale `K` and in
the distance to the edge. -/
theorem released_terminal_tilt (d : OutgoingTail.TailData) {K y0 t z r R Λ : ℝ}
    (hK : 0 < K) (hh4 : d.h ≤ 1 / 4) (ht : t < 1) (hr : 0 < r) (hrR : r ≤ R)
    (hΛ : 1 ≤ Λ) (hRΛ : R ^ 2 ≤ Λ * r ^ 2)
    (hX : K ≤ SimilarityProfile.X d.h (TerminalStress.radiusPoint t r z))
    (hR : y0 + 3 ≤ Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint t R z)))
    (hinside : Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint t r z)) < y0 + 3) :
    0 < TerminalStress.terminalStress (releasedNormalization d K) d.h (outgoingTaper d y0) t z r ∧
    |axialBackwardStress (releasedNormalization d K) d.h (outgoingTaper d y0) t z r| /
      TerminalStress.terminalStress (releasedNormalization d K) d.h (outgoingTaper d y0) t z r ≤
        16 * Λ * (Λ - 1) * OutgoingTail.finalAngular d (d.releaseStart, 0) * d.h ^ 4 := by
  have hb := terminal_tilt_bound (releasedNormalization_pos d hK) d.h_pos d.h_lt_half ht hr hrR
    (outgoingTaper_contDiff d y0) (outgoingTaper_bounds d y0) (outgoingTaper_deriv_nonneg d y0)
    (outgoingTaper_plateau d y0) hR hΛ hRΛ (outgoingTaper_lt_one d hinside)
  refine ⟨hb.1, hb.2.trans ?_⟩
  let p := TerminalStress.radiusPoint t r z
  have hc : tiltConstant d.h Λ ≤ 4 * Λ * (Λ - 1) := by
    have hh := d.h_pos
    have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
    have hc : 2 / (1 - 2 * d.h) ≤ 4 := by cega
    have hp : Λ⁻¹ ≤ Λ ^ (-amplitudeExponent d.h) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hΛ (by dsimp [amplitudeExponent]; linarith)
    unfold tiltConstant
    calc
      _ ≤ 4 * (Λ - 1) / Λ ^ (-amplitudeExponent d.h) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hΛ))
          (Real.rpow_nonneg hΛp.le _)
      _ ≤ 4 * (Λ - 1) / Λ⁻¹ :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hΛ)) (inv_pos.mpr hΛp)
            hp
      _ = _ := by rw [div_inv_eq_mul]; ring
  have hheat : SimilarityProfile.q d.h p ^ (1 - CoordinateAlgebra.D d.h) *
      TerminalStress.physicalHeat (releasedNormalization d K) (1 + d.h) p ≤
        HeatTailEdit.outgoingAmplitude d := by
    have hs : 0 < p.2.1 := by dsimp [p, TerminalStress.radiusPoint]; positivity
    let A := amplitudeExponent d.h
    let q := SimilarityProfile.q d.h p
    have hq : 0 < q := SimilarityProfile.q_pos d.h_pos d.h_lt_half (ht : p.1 < 1)
    have hA : 0 ≤ A := by dsimp [A, amplitudeExponent]; linarith [d.h_pos]
    have hKq : K * q ≤ p.2.1 := (le_div_iff₀ hq).mp hX
    have hratio : (K * q) ^ A / p.2.1 ^ A ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hs A)).mpr (Real.rpow_le_rpow (mul_pos hK hq).le hKq hA)
    have hH := RadialHeatProfile.profile_le_one (a := 1 + d.h) (by linarith [d.h_pos])
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (ht : p.1 < 1).le)) hs.le)
    have hH0 := (RadialHeatProfile.profile_pos (a := 1 + d.h) (by linarith [d.h_pos])
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (ht : p.1 < 1).le)) hs.le)).le
    have hexp : 1 - CoordinateAlgebra.D d.h = A := by
      dsimp [CoordinateAlgebra.D, A, amplitudeExponent]
      ring
    have hexp' : RadialHeatProfile.spatialExponent (1 + d.h) = -A := by
      dsimp [RadialHeatProfile.spatialExponent, A, amplitudeExponent]
      ring
    calc
      _ = HeatTailEdit.outgoingAmplitude d * ((K * q) ^ A / p.2.1 ^ A) *
          RadialHeatProfile.profile (1 + d.h) (2 * (1 - p.1) / p.2.1) := by
        rw [hexp]
        unfold TerminalStress.physicalHeat RadialHeatProfile.spatialProfile releasedNormalization
        rw [hexp', Real.rpow_neg hs.le, Real.mul_rpow hK.le hq.le]
        dsimp only [A, q]
        ring
      _ ≤ HeatTailEdit.outgoingAmplitude d * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (HeatTailEdit.outgoingAmplitude_pos d).le)
          hH hH0 (mul_nonneg (HeatTailEdit.outgoingAmplitude_pos d).le (by norm_num))
      _ = _ := by ring
  have hp : 0 ≤
      SimilarityProfile.q d.h (TerminalStress.radiusPoint t r z) ^ (1 - CoordinateAlgebra.D d.h) *
      TerminalStress.heatAmplitude (releasedNormalization d K) (1 + d.h) t r :=
    mul_nonneg (Real.rpow_nonneg (SimilarityProfile.q_pos d.h_pos d.h_lt_half ht).le _)
      (TerminalStress.heatAmplitude_pos (releasedNormalization_pos d hK) (by linarith [d.h_pos]) ht
          hr).le
  have hsup : HeatTailEdit.outgoingAmplitude d ≤
      4 * OutgoingTail.finalAngular d (d.releaseStart, 0) * d.h ^ 4 := by
    have hstart : OutgoingTail.tailStart d ≤ HeatTailEdit.switchStart d := by
      unfold HeatTailEdit.switchStart
      linarith
    have hlate : d.releaseStart + d.secondRampStart ≤ HeatTailEdit.switchStart d := by
      dsimp [HeatTailEdit.switchStart, OutgoingTail.tailStart, OutgoingTail.TailData.rampEnd]
      linarith [OutgoingTail.decayHold_pos d]
    have he : OutgoingTail.finalAngular d (HeatTailEdit.switchStart d, 0) =
        HeatTailEdit.outgoingAmplitude d * (1 - d.rho) := by
      rw [OutgoingTail.finalAngular_tail d 0 hstart, OutgoingTail.tailShape_early d]
      · rfl
      · unfold HeatTailEdit.switchStart
        linarith
    have hb := TailCone.finalAngular_suppressed d 0 hlate
    rw [he] at hb
    have hp := HeatTailEdit.outgoingAmplitude_pos d
    have hρ := d.rho_lt_half
    nlinarith
  calc
    _ ≤ (4 * Λ * (Λ - 1)) * HeatTailEdit.outgoingAmplitude d := by
      rw [mul_assoc]
      exact mul_le_mul hc hheat hp (by positivity)
    _ ≤ (4 * Λ * (Λ - 1)) *
        (4 * OutgoingTail.finalAngular d (d.releaseStart, 0) * d.h ^ 4) :=
      mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = _ := by ring

end NavierStokes.TerminalPressure
