/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
import NavierStokes.Original.Mean.Local.RankDefect
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Moments on the moving profile strip

The five moment constraints of Section 8.6 are integrals of the mean
equations against powers of the radius. The pressure mass and the radial
moments send the mean class on the moving strip to the unweighted class on
the slow domain with the same exponent. The support predicate `GaugeSupported`
records that every band vanishes outside the moving radial window, and it
is preserved by the operators of the mean equations.

## Main definitions

* `GaugeSupported`: every band vanishes outside the moving radial window.
* `GaugeSupportedTriple`: all three mean components are supported.

## Main results

* `radialMoment_mem`: the radial moments preserve the exponent.
* `GaugeSupported.viscosity`, `gr_supportedGauge`: the operators of the mean equations and the
  radial source preserve the support.
* `rankStage_defectBounds`: the defect bounds for the rank stage of the five-row correction,
  from the defect gain of the moment remainders of a mean increment.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.8 and its proof: the bounds on the recomputed defects (8.27).
-/

noncomputable section

namespace NavierStokes.MovingMomentBounds

open Set Filter MeasureTheory CorrectionState WeightedClasses MeanIncrementBounds
open VariableGaugeMean LocalSignedRequest
open scoped ContDiff Topology BigOperators

section Moments

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab

/-- Integrating the pressure mass sends the mean class on the moving strip to the
unweighted class on the slow domain, with the same exponent. The jets are bounded before
integration. -/
private theorem pressureMass_mem {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    UnweightedClass
      (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL) α
      (fun n ↦ PressureStream.pressureMass (f n)) := by
  obtain ⟨a₀, b₀, R, _, hab₀, _, _, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hfixed (n : ℕ) := (hs n).supportedOn hleft hright
  have hm := fun n ↦ PhysicalMeanDomain.liftedPressureMass_contDiffOn U.isOpen (hf n) (hfixed n)
  have hsource := meanClass_moving_localBandJets U ha hcL hcR ε L hε hεone hL hf hs hclass
  have hb := hsource.liftedPressureMass hab₀.le U.isOpen hf hfixed
  refine ⟨fun _ _ _ ↦ zero_le_one, ?_, ?_⟩
  · intro n
    exact (hm n).comp (MeanMomentBounds.insertSlow (P := Plane)).contDiff.contDiffOn
      (fun _ hp ↦ hp)
  · intro m
    obtain ⟨C, hC, k, hbound⟩ := hb m
    refine ⟨C, hC, k, ?_⟩
    intro n s hsu j hj
    change ‖iteratedFDeriv ℝ j
      (MeanMomentBounds.liftedPressureMass (f n) ∘ MeanMomentBounds.insertSlow) s‖ ≤ _
    rw [MeanRankUpdate.iteratedFDeriv_comp_linear (PhysicalMeanDomain.slowDomain_open U.isOpen)
      (hm n) MeanMomentBounds.insertSlow j hsu]
    have hn := (iteratedFDeriv ℝ j (MeanMomentBounds.liftedPressureMass (f n))
      (MeanMomentBounds.insertSlow s)).norm_compContinuousLinearMap_le
        (fun _ ↦ MeanMomentBounds.insertSlow (P := Plane))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hp : ‖MeanMomentBounds.insertSlow (P := Plane)‖ ^ j ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) MeanMomentBounds.norm_insertSlow_le
    have h := hn.trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      (hbound n (MeanMomentBounds.insertSlow s) hsu j hj))
    simpa only [majorant, StripData.growth, PhysicalMeanDomain.localSlowStripData,
      MeanMomentBounds.slowStripData, inv_one, max_self, mul_one] using h

/-- The `k`-th radial moment `∫ r^k f` sends the mean class on the moving strip to the
unweighted class on the slow domain, with the same exponent. -/
theorem radialMoment_mem {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (k : ℕ) :
    UnweightedClass
      (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL) α
      (radialMoment k f) := by
  have hR : UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) 0
      (fun _ x ↦ x.1 ^ k) := by
    obtain ⟨a₀, b₀, R, _, _, _, hpositive, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
    apply unweighted_of_finiteJetBounds _ _ ((contDiff_id.pow k).comp contDiff_fst).contDiffOn
    intro m
    obtain ⟨C, _, hb⟩ := WeightedRadialPrimitive.cutoff_finiteJet_bound
      (E := Plane × Plane) a₀ b₀ (· ^ k) (contDiff_id.pow k) m
    refine ⟨C, ?_⟩
    intro j hj x hx
    obtain ⟨hslow, hrad⟩ := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx
    have hpos := hpositive x.2.1 hslow
    apply hb j hj x
    constructor
    · apply (hleft _ hslow).trans
      simpa only [mul_comm] using ((lt_div_iff₀ hpos).mp hrad.1).le
    · apply le_trans ((div_lt_iff₀ hpos).mp hrad.2).le
      simpa only [mul_comm] using hright _ hslow
  have hweighted : MeanClass
      (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n x ↦ x.1 ^ k * f n x) := by
    simpa only [one_mul, zero_add, id_eq] using hR.mul hclass
  exact pressureMass_mem U ha hab hcL hcR ε L hε hεone hL
    (fun n ↦ (contDiffOn_fst.pow k).mul (hf n))
    (fun n x hx hn ↦ hs n x hx (right_ne_zero_of_mul hn)) hweighted

end Moments

section Support

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Every band of `f` vanishes outside the radial window `a ℓ ≤ r ≤ b ℓ` over `U`. -/
def GaugeSupported (a b : ℝ) (ell : S → ℝ) (U : Set S)
    (f : ScalarField (PressureStream.Lift S)) : Prop :=
  ∀ n, SupportedGauge a b ell U (f n)

namespace GaugeSupported

variable {a b : ℝ} {ell : S → ℝ} {U : Set S} {f g : ScalarField (PressureStream.Lift S)}

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The zero field is supported. -/
theorem zero : GaugeSupported a b ell U (0 : ScalarField (PressureStream.Lift S)) := by
  intro n x _ hn
  exact (hn rfl).elim

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Sums of supported fields are supported. -/
theorem add (hf : GaugeSupported a b ell U f) (hg : GaugeSupported a b ell U g) :
    GaugeSupported a b ell U (f + g) := by
  intro n x hx hn
  by_cases hz : f n x = 0
  · exact hg n x hx (by simpa only [Pi.add_apply, hz, zero_add] using hn)
  · exact hf n x hx hz

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Negation preserves support. -/
theorem neg (hf : GaugeSupported a b ell U f) : GaugeSupported a b ell U (-f) :=
  fun n x hx hn ↦ hf n x hx (neg_ne_zero.mp hn)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Differences of supported fields are supported. -/
theorem sub (hf : GaugeSupported a b ell U f) (hg : GaugeSupported a b ell U g) :
    GaugeSupported a b ell U (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Multiplying on the left preserves support. -/
theorem mul_left (hf : GaugeSupported a b ell U f) (g : ScalarField (PressureStream.Lift S)) :
    GaugeSupported a b ell U (g * f) := fun n x hx hn ↦ hf n x hx (right_ne_zero_of_mul hn)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Multiplying on the right preserves support. -/
theorem mul_right (hf : GaugeSupported a b ell U f) (g : ScalarField (PressureStream.Lift S)) :
    GaugeSupported a b ell U (f * g) := fun n x hx hn ↦ hf n x hx (left_ne_zero_of_mul hn)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Scalar multiples preserve support. -/
theorem smul (hf : GaugeSupported a b ell U f) (r : ℝ) : GaugeSupported a b ell U (r • f) :=
  fun n x hx hn ↦ hf n x hx (right_ne_zero_of_mul hn)

/-- Directional derivatives preserve support. -/
theorem directional (hf : GaugeSupported a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (v : PressureStream.Lift S) : GaugeSupported a b ell U (fun n x ↦ fderiv ℝ (f n) x v) :=
  fun n ↦ fderiv_apply_supportedGauge hU hl (hf n) (fun _ ↦ v)

/-- `dr` preserves support. -/
theorem dr (hf : GaugeSupported a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) : GaugeSupported a b ell U (o.dr f) := by
  have hh := (hf.directional hU hl o.eR).add
    ((hf.directional hU hl o.vR).mul_left (fun n x ↦ o.radialFrequency n * o.radialProfile x))
  convert! hh using 1
  funext n x
  simp only [Operators.dr, graphDerivative, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- `dz` preserves support. -/
theorem dz (hf : GaugeSupported a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) : GaugeSupported a b ell U (o.dz f) :=
  (hf.directional hU hl o.eZ).mul_left (fun n _ ↦ o.epsilon n)

/-- The time derivative preserves support. -/
theorem time (hf : GaugeSupported a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) : GaugeSupported a b ell U (o.time f) :=
  ((hf.directional hU hl o.eT).mul_left (fun n _ ↦ o.epsilon n)).neg.add
    ((hf.directional hU hl o.vT).mul_left (fun n _ ↦ o.fastCoefficient n))

/-- The radial divergence preserves support. -/
theorem radialDiv (hf : GaugeSupported a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) (r : ℝ) : GaugeSupported a b ell U (o.radialDiv r f) :=
  (hf.dr hU hl o).add ((hf.mul_left o.invRadius).smul r)

/-- The viscous operator preserves support. -/
theorem viscosity (hf : GaugeSupported a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) (r : ℝ) : GaugeSupported a b ell U (o.viscosity r f) :=
  (((((hf.dr hU hl o).dr hU hl o).add ((hf.dr hU hl o).mul_left o.invRadius)).add
    ((hf.dz hU hl o).dz hU hl o)).sub
      (((hf.mul_left o.invRadius).mul_left o.invRadius).smul r)).mul_left (fun n _ ↦ o.epsilon n)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Every band of a supported field is supported in each fixed window `[c, e]` that contains the
moving windows. -/
theorem supportedOn {c e : ℝ} (hf : GaugeSupported a b ell U f)
    (hleft : ∀ s ∈ U, c ≤ ell s * a) (hright : ∀ s ∈ U, ell s * b ≤ e) (n : ℕ) :
    PhysicalMeanDomain.SupportedOn c e U (f n) :=
  (hf n).supportedOn hleft hright

end GaugeSupported

/-- All three components of the mean field are supported in the radial window. -/
def GaugeSupportedTriple (a b : ℝ) (ell : S → ℝ) (U : Set S)
    (m : Triple (PressureStream.Lift S)) : Prop :=
  m.Properties (GaugeSupported a b ell U) (GaugeSupported a b ell U) (GaugeSupported a b ell U)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Adding a supported increment to a supported triple gives a supported triple. -/
theorem GaugeSupportedTriple.updated {a b : ℝ} {ell : S → ℝ} {U : Set S}
    {m h : Triple (PressureStream.Lift S)} (hm : GaugeSupportedTriple a b ell U m)
    (hh : GaugeSupportedTriple a b ell U h) : GaugeSupportedTriple a b ell U (updated m h) :=
  ⟨hm.radial.add hh.radial, hm.angular.add hh.angular, hm.axial.add hh.axial⟩

/-- The radial source of a supported mean with supported covariance is supported. -/
theorem gr_supportedGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) (base m : Triple (PressureStream.Lift S))
    (W : Fin 3 → Fin 3 → ScalarField (PressureStream.Lift S))
    (hm : GaugeSupportedTriple a b ell U m) (hW : ∀ i j, GaugeSupported a b ell U (W i j)) :
    GaugeSupported a b ell U (gr o base m W) := by
  have hrr : GaugeSupported a b ell U (radialRadial base m) :=
    ((hm.radial.mul_left base.radial).smul 2).add (hm.radial.mul_right m.radial)
  have hzr : GaugeSupported a b ell U (axialRadial base m) :=
    ((hm.axial.mul_left base.radial).add (hm.radial.mul_right base.axial)).add
      (hm.radial.mul_right m.axial)
  have htt : GaugeSupported a b ell U (radialAngular base m) :=
    ((hm.angular.mul_left base.angular).smul 2).add (hm.angular.mul_right m.angular)
  exact (((((hm.radial.time hU hl o).add ((hrr.add (hW 0 0)).radialDiv hU hl o 1)).add
    ((hzr.add (hW 2 0)).dz hU hl o)).sub ((htt.add (hW 1 1)).mul_left o.invRadius)).sub
      (hm.radial.viscosity hU hl o 1)).neg

end Support

section PotentialSupport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph-derivative stream component `streamBeta w Ψ` vanishes off the support
of the potential `Ψ`. -/
private theorem streamBeta_tsupport (w : E) (Ψ : ℝ × E → ℝ) :
    tsupport (PressureStream.streamBeta w Ψ) ⊆ tsupport Ψ := by
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
  exact hx (by simp [PressureStream.streamBeta, PressureStream.graphDz, hd])

/-- The radial stream component `streamGamma k v Ψ` vanishes off the support of the
potential `Ψ`. -/
private theorem streamGamma_tsupport (k : ℝ → ℝ) (v : E) (Ψ : ℝ × E → ℝ) :
    tsupport (PressureStream.streamGamma k v Ψ) ⊆ tsupport Ψ := by
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
  have hz := image_eq_zero_of_notMem_tsupport hn
  exact hx (by simp [PressureStream.streamGamma, PressureStream.graphDr,
    PressureStream.divideRadius, hd, hz])

end PotentialSupport

section Remainders

open DefectIncrementBounds

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab in
/-- The three moment remainders of a mean increment gain the defect exponent
`H + 9/10 - 2κ` under the moving moment map. Base coefficient bounds are needed only on
sets `A n` containing the supports of the stream increments. Every covariance and
differentiated mean term stays in the source before integration. -/
private theorem remainders_mem {o : Operators Point} {base m h : Triple Point} {κ H : ℝ}
    (hop : LocalRankDefect.LocalOperators U.carrier o)
    (hbs : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base)
    (hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) m)
    (hhc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) h)
    (hms : GaugeSupportedTriple a b (qLength coord) U.carrier m)
    (hhs : GaugeSupportedTriple a b (qLength coord) U.carrier h)
    (W : Fin 3 → Fin 3 → CorrectionState.ScalarField Point)
        (hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (W i j))
    (hWs : ∀ i j, GaugeSupported a b (qLength coord) U.carrier (W i j))
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) o κ)
    {A : ℕ → Set Point}
    (hb : LocalBaseBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) A base)
    (hs : StreamSupport (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) A h)
    (hm : MeanIncrementBounds.CumulativeBounds
        (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) m)
    (hh : IncrementBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H h)
    (hH : 9 / 10 ≤ H) (i : Fin 3) :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      (H + 9 / 10 - 2 * κ) (fun n x ↦ DefectIncrementBounds.remainders o base m h W n x i) := by
  obtain ⟨a₀, b₀, R₀, ha₀, _, _, _, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hml : LocalRankDefect.LocalTriple a₀ b₀ U.carrier m :=
    ⟨⟨hmc.radial, hms.radial.supportedOn hleft hright⟩,
      ⟨hmc.angular, hms.angular.supportedOn hleft hright⟩,
      ⟨hmc.axial, hms.axial.supportedOn hleft hright⟩⟩
  have hhl : LocalRankDefect.LocalTriple a₀ b₀ U.carrier h :=
    ⟨⟨hhc.radial, hhs.radial.supportedOn hleft hright⟩,
      ⟨hhc.angular, hhs.angular.supportedOn hleft hright⟩,
      ⟨hhc.axial, hhs.axial.supportedOn hleft hright⟩⟩
  have hwl (i j : Fin 3) : LocalRankDefect.LocalShell a₀ b₀ U.carrier (W i j) :=
    ⟨hWc i j, (hWs i j).supportedOn hleft hright⟩
  have hrc := gr_change_sub_leading_mem_of_support ho hm hh hH W
    (fun i j n ↦ (hWc i j n).mono (fun x hx ↦
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx).1)) hb hs
  have hrl := LocalRankDefect.radialUpdateError_localShell ha₀ U.isOpen hbs hml hhl hop W hwl
  have hl : ContinuousOn (qLength coord) U.carrier :=
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono
        (fun x hx ↦ U.time_pos x hx)).continuousOn
  have hrs : GaugeSupported a b (qLength coord) U.carrier (radialUpdateError o base m h W) :=
    ((gr_supportedGauge U.isOpen hl o base (updated m h) W (hms.updated hhs) hWs).sub
      (gr_supportedGauge U.isOpen hl o base m W hms hWs)).sub
      (((hhs.angular.mul_left base.angular).smul 2).mul_left o.invRadius)
  have hts : GaugeSupported a b (qLength coord) U.carrier (thetaQuadratic m h) :=
    ((hms.axial.mul_right h.angular).add (hhs.axial.mul_right m.angular)).add
      (hhs.axial.mul_right h.angular)
  have hzs : GaugeSupported a b (qLength coord) U.carrier (axialQuadratic m h) :=
    ((hms.axial.mul_right h.axial).smul 2).add (hhs.axial.mul_right h.axial)
  have hP := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hrl.smooth hrs hrc 0
  have hP2 := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hrl.smooth hrs hrc 2
  have hT := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL
    (LocalRankDefect.thetaQuadratic_localShell hml hhl).smooth hts
        (thetaQuadratic_mem ho hm hh hH) 2
  have hZ := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL
    (LocalRankDefect.axialQuadratic_localShell hml hhl).smooth hzs
        (axialQuadratic_mem ho hm hh hH) 1
  fin_cases i
  · exact hP
  · exact hT
  · exact Class.sub hZ (Class.smul hP2 (1 / 2))

end Remainders

section RankDefect

variable {coord cL cR : ℝ} (U : SlowRegion coord)
    (g : GaugeData Plane) (r : RankData Plane)
    (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)
    (axial : Plane × Plane)
    (c : Context Point) (u : State Point)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)

include hell hg in
/-- The five-row rank stage gains the defect exponent `H + 9/10 - 2κ` on the original
moving strip, packaged as `DefectBounds` for any exponent `σ` with `1 + σ ≤ H + 9/10 - 2κ`.
The row cancellation comes from `RankGeometry`, and the base coefficient bounds are used only
on the support of the rank potential. -/
theorem rankStage_defectBounds {κ H σ : ℝ}
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbc : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier u.mean)
    (hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j))
    (hWs : ∀ i j, GaugeSupported g.radial.inner g.radial.outer
        (qLength coord) U.carrier (u.covariance i j))
    (hV : LocalRankDefect.IsSlowOn U.carrier c.base.angular)
    (hG : LocalRankDefect.IsSlowOn U.carrier c.base.axial)
    (ho : OperatorBounds
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      c.operators κ)
    (hb : BaseBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL
        hcR ε L hε hεone hL) c.base)
    (hm : MeanIncrementBounds.CumulativeBounds
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL) u.mean)
    (hi : IncrementBounds
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      H (rankIncrementState g r axial c u)) (hH : 9 / 10 ≤ H)
    (hσ : 1 + σ ≤ H + 9 / 10 - 2 * κ) :
    DefectBounds (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      σ c (rankStageState g r axial c u) := by
  intro i
  obtain ⟨a₀, b₀, R₀, ha₀, hab₀, _, _, hleft, hright, _⟩ :=
    qLength_reference_bounds U ha g.radial.inner_lt_outer
  have hl (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : a₀ ≤ r.length n x * r.inner := by
    have hh := hg.gauge_left n x hx
    rw [hell n] at hh
    exact (hleft x hx).trans hh
  have hr (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ b₀ := by
    have hh := hg.gauge_right n x hx
    rw [hell n] at hh
    exact hh.trans (hright x hx)
  have hml : LocalRankDefect.LocalTriple a₀ b₀ U.carrier u.mean :=
    ⟨⟨hmc.radial, hms.radial.supportedOn hleft hright⟩,
      ⟨hmc.angular, hms.angular.supportedOn hleft hright⟩,
      ⟨hmc.axial, hms.axial.supportedOn hleft hright⟩⟩
  have hwl (i j : Fin 3) : LocalRankDefect.LocalShell a₀ b₀ U.carrier (u.covariance i j) :=
    ⟨hWc i j, (hWs i j).supportedOn hleft hright⟩
  have hir := hg.increment_localTriple ha₀ hab₀ U.isOpen hl hr axial
  have his : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (rankIncrementState g r axial c u) := by
    have hcontain (n : ℕ) {f : Point → ℝ}
        (hs : SupportedGauge r.inner r.outer (r.length n) U.carrier f) :
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier f := by
      intro z hz hn
      obtain ⟨hzl, hzr⟩ := hs z hz hn
      have hgl := hg.gauge_left n z.2.1 hz
      have hgr := hg.gauge_right n z.2.1 hz
      rw [hell n] at hgl hgr
      exact ⟨hgl.trans hzl, hzr.trans hgr⟩
    exact ⟨fun n ↦ hcontain n (hg.increment_supportedGauge ha₀ hab₀ U.isOpen hl hr axial n).1,
      fun n ↦ hcontain n (hg.increment_supportedGauge ha₀ hab₀ U.isOpen hl hr axial n).2.1,
      fun n ↦ hcontain n (hg.increment_supportedGauge ha₀ hab₀ U.isOpen hl hr axial n).2.2⟩
  refine MemClass.mono_exponent ?_ hσ
  have hrem := remainders_mem U ha g.radial.inner_lt_outer hcL hcR ε L hε hεone hL hop hbc hmc
    hir.smooth hms his u.covariance hWc hWs ho hb.toLocal
    ⟨fun _ _ hx ↦ streamBeta_tsupport _ _ hx.1, fun _ _ hx ↦ streamGamma_tsupport _ _ _ hx.1⟩
    hm hi hH i
  apply MemClass.congr hrem
  intro n x hx
  exact congrArg (fun v : Fin 3 → ℝ ↦ v i)
    (hg.debt_eq_remainders ha₀ hab₀ U.isOpen hl hr axial hop hbc hml hwl hV hG n hx).symm

end RankDefect

end NavierStokes.MovingMomentBounds
