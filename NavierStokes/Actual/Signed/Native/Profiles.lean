/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Exterior

/-!
# Signed carrier profiles on their prepared regions

Each band label of the signed family keeps the prepared phase domain of its primary label, and
omitted labels get the empty region. The carrier profiles are the frequency and axial profiles of
the prepared primary family, so their polynomial jet constants are fixed before a physical label
or a lattice copy is selected. At positive time the closed one-mesh mask support lies strictly
inside the open two-mesh domain. This gives the closure-coverage condition of the physical
factory without extending the profiles across a native domain boundary. The profiles feed the
exact curls of Lemma 7.7 and the potential and pressure carriers of Section 8.

## Main definitions

* `region`: the prepared phase domain of an active band label, empty for an omitted one.
* `profilePair`: the frequency and axial profiles of the prepared primary family.
* `nativeProfiles`: the singleton interface required by the physical factory.

## Main results

* `profile_jets`: the profile pair has polynomial jets with constants fixed in advance.
* `closure_covers`: at preterminal times the closure of a primitive core lies in its region.
* `potential_profiles_jets`, `pressure_profiles_jets`: the assembled carriers keep the joint
  prepared bound.
-/

open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.SelectedSignedPhysicalBinding (Label)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedNativeProfiles

open Set Function Filter WeightedClasses PhaseJetBounds
open CorrectionInitialization PhysicalWaveSum
open scoped ContDiff Topology

/-- Native labels over the band labels of all signed labels. -/
abbrev NativeLabel (B N0 : ℕ) :=
  SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.labels B N0)

variable {B N0 : ℕ}

/-- The prepared phase domain of an active band label, and the empty set for an omitted label. -/
noncomputable def region (B N0 : ℕ) (L : BandLabel) : Set Slow := by
  classical
  exact if hL : L ∈ SelectedSignedExterior.labels B N0 then
    (SelectedSignedPhysicalBinding.domain
      (SelectedSignedExterior.signedLabel ⟨L.val,L.property,hL⟩)).carrier 0
  else ∅

/-- Each region is open. -/
theorem region_open (B N0 : ℕ) (L : BandLabel) : IsOpen (region B N0 L) := by
  classical
  unfold region
  split_ifs
  · exact (SelectedSignedPhysicalBinding.domain _).isOpen _
  · exact isOpen_empty

/-- The frequency and axial profiles of the prepared primary family at band `n`. -/
noncomputable def profilePair (B : ℕ) (n : ℕ) (p : Slow) : ℝ × ℝ :=
  (PrimaryGeometryAssembly.frequency SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B n p,
    PrimaryGeometryAssembly.axial SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B n p)

/-- The domain indexed by a lattice frequency and a band label, carried by `region`. -/
noncomputable def profileDomain (B N0 : ℕ) : Domain (Frequency × BandLabel) Slow :=
  PhysicalCopyBounds.copyBandDomain (fun (_ : Frequency) L ↦ region B N0 L)
    (fun _ L ↦ region_open B N0 L)

/-- The profile pair has polynomial jets on `profileDomain`. The constants come from the joint
prepared family, before a physical label or a lattice copy is selected. -/
private theorem profile_jets : PolynomialJets (profileDomain B N0)
    (fun I p ↦ profilePair B I.2.val.1 p) := by
  classical
  have hfg := (SelectedPrimary.choice B N0).prepared.frequency_jets.pair
    (SelectedPrimary.choice B N0).prepared.axial_jets
  constructor
  · intro I
    by_cases hI : I.2 ∈ SelectedSignedExterior.labels B N0
    · let L : NativeLabel B N0 := ⟨I.2.val,I.2.property,hI⟩
      have hb := SelectedSignedExterior.signedLabel_reference L
      change BaseChartJets.cellBand (SelectedSignedExterior.signedLabel L).1 = I.2.val.1 at hb
      have hs := hfg.smooth (SelectedSignedExterior.signedLabel L).1
      simpa only [profileDomain, PhysicalCopyBounds.copyBandDomain, region, dite_eq_left hI,
        SelectedSignedPhysicalBinding.domain, SelectedParticularStageControls.reindexDomain,
        profilePair, hb, L] using hs
    · intro p hp
      have hempty : p ∈ (∅ : Set Slow) := by
        simpa only [profileDomain, PhysicalCopyBounds.copyBandDomain, region, dite_eq_right hI]
          using hp
      exact hempty.elim
  · intro N
    obtain ⟨C,hC,m,hm⟩ := hfg.bound N
    refine ⟨C,hC,m,?_⟩
    intro I j hj p hp
    by_cases hI : I.2 ∈ SelectedSignedExterior.labels B N0
    · let L : NativeLabel B N0 := ⟨I.2.val,I.2.property,hI⟩
      have hb := SelectedSignedExterior.signedLabel_reference L
      change BaseChartJets.cellBand (SelectedSignedExterior.signedLabel L).1 = I.2.val.1 at hb
      have hp' : p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
          (SelectedPrimary.choice B N0).prepared.N).carrier
            (SelectedSignedExterior.signedLabel L).1 := by
        simpa only [profileDomain, PhysicalCopyBounds.copyBandDomain, region, dite_eq_left hI,
          SelectedSignedPhysicalBinding.domain, SelectedParticularStageControls.reindexDomain, L]
            using hp
      have hbound := hm (SelectedSignedExterior.signedLabel L).1 j hj p hp'
      simpa only [profileDomain, PhysicalCopyBounds.copyBandDomain, profilePair,
        PrimaryGeometryAssembly.domain, PrimaryGeometryAssembly.cellDomain, hb] using hbound
    · simp only [profileDomain, PhysicalCopyBounds.copyBandDomain, region, dite_eq_right hI] at hp
      exact hp.elim

/-- The slow point (radius, axial time coordinate) of a lifted point. -/
noncomputable def liftedSlow (x : LiftPoint) : Slow :=
  (PolarCharts.radius (PhysicalGraphBounds.liftXY x), PhysicalGraphBounds.liftZT x)

/-- `liftedSlow` is continuous. -/
private theorem liftedSlow_continuous : Continuous liftedSlow :=
  (PolarCharts.radius_continuous.comp PhysicalGraphBounds.liftXY.continuous).prodMk
    PhysicalGraphBounds.liftZT.continuous

/-- On the physical lift, `liftedSlow` is the native slow point of the graph map. -/
private theorem liftedSlow_physical (n : ℕ) (w : ProblemStatement.SpaceTime) :
    liftedSlow (PhysicalGraphBounds.physicalLift SelectedPrimary.h n w) =
      SelectedSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph SelectedPrimary.h n 0 w) :=
  SelectedSignedExterior.physicalLift_slow n w

variable (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- The extended carrier of a singleton family is the profile pair on its own label and zero on
every other label. -/
private theorem singleton_profiles (L : NativeLabel B N0) (K : BandLabel) (k : Frequency)
    (p : Slow) :
    ((SelectedSignedPhysicalData.extendedCarrier (h := SelectedPrimary.h)
        ((SelectedSignedExterior.family s).singleton L) K k).F p,
      (SelectedSignedPhysicalData.extendedCarrier (h := SelectedPrimary.h)
        ((SelectedSignedExterior.family s).singleton L) K k).G p) =
      if K = (L : BandLabel) then profilePair B K.val.1 p else 0 := by
  classical
  by_cases he : K = (L : BandLabel)
  · subst K
    have hm : (L : BandLabel) ∈ ((SelectedSignedExterior.family s).singleton L).active :=
      Set.mem_singleton _
    simp only [ite_true, SelectedSignedPhysicalData.extendedCarrier, dite_eq_left hm]
    have hb := SelectedSignedExterior.signedLabel_reference L
    change BaseChartJets.cellBand (SelectedSignedExterior.signedLabel L).1 = L.val.1 at hb
    change profilePair B (BaseChartJets.cellBand (SelectedSignedExterior.signedLabel L).1) p =
      profilePair B L.val.1 p
    rw [hb]
  · have hm : K ∉ ((SelectedSignedExterior.family s).singleton L).active := by
      change K ∉ {(L : BandLabel)}
      simpa only [Set.mem_singleton_iff] using he
    simp only [ite_eq_right he, SelectedSignedPhysicalData.extendedCarrier, dite_eq_right hm,
      SelectedSignedPhysicalData.carrier, Prod.zero_eq_mk]

/-- The carrier profiles of a singleton family have polynomial jets with the joint constants. The
active branch uses the profile pair and omitted branches are identically zero. -/
theorem singleton_jets (L : NativeLabel B N0) :
    PolynomialJets (profileDomain B N0) (fun I p ↦
      ((SelectedSignedPhysicalData.extendedCarrier (h := SelectedPrimary.h)
          ((SelectedSignedExterior.family s).singleton L) I.2 I.1).F p,
        (SelectedSignedPhysicalData.extendedCarrier (h := SelectedPrimary.h)
          ((SelectedSignedExterior.family s).singleton L) I.2 I.1).G p)) := by
  classical
  have he : (fun I p ↦
      ((SelectedSignedPhysicalData.extendedCarrier (h := SelectedPrimary.h)
          ((SelectedSignedExterior.family s).singleton L) I.2 I.1).F p,
        (SelectedSignedPhysicalData.extendedCarrier (h := SelectedPrimary.h)
          ((SelectedSignedExterior.family s).singleton L) I.2 I.1).G p)) =
      (fun (I : Frequency × BandLabel) p ↦
        if I.2 = (L : BandLabel) then profilePair B I.2.val.1 p else 0) := by
    funext I p
    exact singleton_profiles s L I.2 I.1 p
  rw [he]
  constructor
  · intro I
    by_cases hI : I.2 = (L : BandLabel)
    · simpa only [hI, ite_true] using (profile_jets (B := B) (N0 := N0)).smooth I
    · simpa only [ite_eq_right hI] using (contDiffOn_const :
        ContDiffOn ℝ ∞ (fun _ : Slow ↦ (0 : ℝ × ℝ)) ((profileDomain B N0).carrier I))
  · intro N
    obtain ⟨C,hC,m,hm⟩ := (profile_jets (B := B) (N0 := N0)).bound N
    refine ⟨C,hC,m,?_⟩
    intro I j hj p hp
    by_cases hI : I.2 = (L : BandLabel)
    · simpa only [ite_eq_left hI] using hm I j hj p hp
    · simp only [ite_eq_right hI, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (zero_le_one.trans hC)
        (pow_nonneg (zero_le_one.trans ((profileDomain B N0).one_le_scale I)) m)

/-- At preterminal times, a point whose lift lies in the closure of a primitive core has its native
slow point in the region of that label. -/
theorem closure_covers (L : NativeLabel B N0) (K : BandLabel) (w : ProblemStatement.SpaceTime)
    (hw : w ∈ preterminal)
    (hc : PhysicalGraphBounds.physicalLift SelectedPrimary.h K.val.1 w ∈
      closure (SelectedSignedPhysicalData.primitiveCore
        ((SelectedSignedExterior.family s).singleton L) K)) :
    SelectedSignedPhysicalData.nativeSlow
      (PhysicalMeanJetBounds.graph SelectedPrimary.h K.val.1 0 w) ∈ region B N0 K := by
  classical
  by_cases he : K = (L : BandLabel)
  · subst K
    have hcore : SelectedSignedPhysicalData.primitiveCore
          ((SelectedSignedExterior.family s).singleton L) L ⊆
        liftedSlow ⁻¹' tsupport (PrimaryRepresentatives.nativeMask
          (BaseChartJets.cellBand (SelectedSignedExterior.signedLabel L).1)
          (PrimaryGeometryAssembly.label SelectedPrimary.nominal
            (SelectedSignedExterior.signedLabel L).1).2) :=
      fun x hx ↦ SelectedPrimary.spatialMask_native_support _ (liftedSlow x) hx.2.1
    have hmask := closure_minimal hcore ((isClosed_tsupport _).preimage liftedSlow_continuous) hc
    rw [mem_preimage, liftedSlow_physical] at hmask
    simp only [region, dite_eq_left L.mem]
    exact PrimaryGeometryAssembly.native_support_in_carrier SelectedPrimary.nominal
      (SelectedSignedExterior.signedLabel L).1
      ⟨hmask, PhysicalMeanJetBounds.graph_time_pos SelectedPrimary.h L.val.1 0 hw⟩
  · have hcore : SelectedSignedPhysicalData.primitiveCore
        ((SelectedSignedExterior.family s).singleton L) K = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ he (Set.mem_singleton_iff.mp hx.1)
    rw [hcore, closure_empty] at hc
    exact hc.elim

/-- The homogeneous singleton interface required by the physical factory, with no extension or
output-bound hypotheses. -/
noncomputable def nativeProfiles (L : NativeLabel B N0) :
    SelectedSignedPhysicalData.NativeProfiles (h := SelectedPrimary.h)
      ((SelectedSignedExterior.family s).singleton L) where
  region := region B N0
  region_open := region_open B N0
  jets := singleton_jets s L
  covers K w hw _ hc := closure_covers s L K w hw hc

/-- The assembled potential carrier keeps the joint prepared bound, uniformly in the copy index and
the physical label. -/
theorem potential_profiles_jets (i : Fin 3) :
    PolynomialJets (profileDomain B N0) (fun I p ↦
      ((((SelectedSignedExterior.family s).potentialCopies SelectedPrimary.slots
          SelectedPrimary.outgoing.data.h_pos.le i).carrier I.1 I.2).F p,
        (((SelectedSignedExterior.family s).potentialCopies SelectedPrimary.slots
          SelectedPrimary.outgoing.data.h_pos.le i).carrier I.1 I.2).G p)) := by
  classical
  apply (profile_jets (B := B) (N0 := N0)).congr
  intro I p hp
  by_cases hI : I.2 ∈ SelectedSignedExterior.labels B N0
  · have hactive : I.2 ∈ (SelectedSignedExterior.family s).active := hI
    have he := singleton_profiles s ⟨I.2.val,I.2.property,hI⟩ I.2 I.1 p
    simp only [ite_true] at he
    simp only [DependentSignedPhysicalFamily.Family.potentialCopies,
      DependentSignedPhysicalFamily.Family.assembled, DependentSignedPhysicalFamily.diagonal,
      DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hactive,
      SelectedSignedPhysicalData.potentialFamily]
    exact he.symm
  · have hempty : p ∈ (∅ : Set Slow) := by
      simpa only [profileDomain, PhysicalCopyBounds.copyBandDomain, region,
        dite_eq_right hI] using hp
    exact hempty.elim

/-- The assembled pressure carrier keeps the joint prepared bound, uniformly in the copy index and
the physical label. -/
theorem pressure_profiles_jets :
    PolynomialJets (profileDomain B N0) (fun I p ↦
      ((((SelectedSignedExterior.family s).pressureCopies SelectedPrimary.slots
          SelectedPrimary.outgoing.data.h_pos.le).carrier I.1 I.2).F p,
        (((SelectedSignedExterior.family s).pressureCopies SelectedPrimary.slots
          SelectedPrimary.outgoing.data.h_pos.le).carrier I.1 I.2).G p)) := by
  classical
  apply (profile_jets (B := B) (N0 := N0)).congr
  intro I p hp
  by_cases hI : I.2 ∈ SelectedSignedExterior.labels B N0
  · have hactive : I.2 ∈ (SelectedSignedExterior.family s).active := hI
    have he := singleton_profiles s ⟨I.2.val,I.2.property,hI⟩ I.2 I.1 p
    simp only [ite_true] at he
    simp only [DependentSignedPhysicalFamily.Family.pressureCopies,
      DependentSignedPhysicalFamily.Family.assembled, DependentSignedPhysicalFamily.diagonal,
      DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hactive,
      SelectedSignedPhysicalData.pressureFamily]
    exact he.symm
  · have hempty : p ∈ (∅ : Set Slow) := by
      simpa only [profileDomain, PhysicalCopyBounds.copyBandDomain, region,
        dite_eq_right hI] using hp
    exact hempty.elim

end NavierStokes.SelectedSignedNativeProfiles
