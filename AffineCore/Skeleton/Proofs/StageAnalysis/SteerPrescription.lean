/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Framework.StageAux.SteerPrescriptionHead
import AffineCore.Skeleton.Framework.StageAux.SteerPrescriptionCurve
import AffineCore.Skeleton.Framework.StageAux.SteerPrescriptionChart

/-!
# Step S along the kick family

We prove `SteerPrescriptionStatement`: in the steer of every later stage, for every kick `λ` and
while the steer bootstrap holds, the horizontal component of the newest covector follows the
prescription `ZsteerAt`, with `sin φ_m = ZsteerAt/χ`, `sin ϑ_m = κ/χ` and `b = N_m ZsteerAt`. In the
first unit of clock the prescription is `κ(t₁)(1 + e4)(1 - η(τ))`, and during the kick it is
`-λ χ₁ η₂(Λ(τ - 1))`, of size at most `cLam H2 Λ sin s_m χ₁`. The facts come from
`SteerPrescriptionHead`, `SteerPrescriptionCurve` and `SteerPrescriptionChart`.
-/

public section

noncomputable section

open Set

namespace AffineCore.StageAnalysis

/-- Step S holds along every member of the kick family of every stage `m ≥ 2`, for every kick and
every time in the steer, under the standing hypotheses, the model links and the stage hypotheses.
The proof takes no other leaf as input. -/
theorem SteerPrescriptionStatement.proof : SteerPrescriptionStatement := by
  intro W L P ε εs N1 k hW _ _ hP _ _ _ _ hsmall _ _ hsched m hm2 hnd hHb hNDb hHS lam t' hm hJ
    hH hB ht1 ht2 hlam hctrl hBS t ht
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl] at hnd
  have K := Skeleton.StageAux.SteerPrescriptionHead.headKit_of W L P ε εs N1 k n lam t' hW hP
      hsmall hsched hnd hH
    ht1 ht2 hlam
  have htS : t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 2))
      ((Protocol.readout W P N1 k).tB (n + 2)) :=
    ⟨ht.1, ht.2.trans ht2⟩
  have htR : t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1)) := by
    rw [← Skeleton.StageAux.Bridge.readout_tOne_succ, ← Skeleton.StageAux.Bridge.readout_tB_succ]
    exact htS
  have htW : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2))
      ((Protocol.readout W P N1 k).tB (n + 2)) :=
    ⟨(K.hord.1.trans K.hord.2.1).trans htS.1, htS.2⟩
  have hlt : (Protocol.readout W P N1 k).tIn (n + 2) < (Protocol.readout W P N1 k).tB (n + 2) :=
    lt_of_le_of_lt (K.hord.1.trans K.hord.2.1) K.hord.2.2
  have hS1 : ((Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t) 0 =
      (Protocol.familyReadout W P N1 k (n + 2) lam).ZsteerAt P N1 k (n + 2) lam t :=
    Skeleton.StageAux.SteerPrescriptionCurve.zeta1_eq_ZsteerAt W hP N1 k (n + 1) K.H hnd K.hΓinp
      K.hordR K.hlamI
      t htR
  have hκ : 0 < kappa (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)
      ((Protocol.familyReadout W P N1 k (n + 2) lam).tOne (n + 2)) :=
    Skeleton.StageAux.SteerPrescriptionChart.kappa_pos_family W L P ε εs N1 k n lam K.hHS hlt K.hsin
      K.hsol ⟨K.hord.1.trans K.hord.2.1, K.hord.2.2.le⟩
  refine ⟨hS1, Skeleton.StageAux.SteerPrescriptionChart.sin_phi_eq_Zsteer_div_chi W P N1 k
      (n + 2) lam t hS1,
    Skeleton.StageAux.SteerPrescriptionChart.sin_vartheta_eq_kappa_div_chi _ (n + 2) t
      (K.hzeta t htW).1, ?_, ?_, ?_⟩
  · change N P N1 (n + 2) * ((Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t) 0 = _
    rw [hS1]
  · intro hτ
    exact Skeleton.StageAux.SteerPrescriptionCurve.ZsteerAt_first hP N1 k _ (n + 2) lam t K.hGam
        K.hLam.le hκ.ne' hτ
  · intro hτ
    exact Skeleton.StageAux.SteerPrescriptionCurve.ZsteerAt_dip hP N1 k _ (n + 2) (by omega) hlam t
        K.hGam hτ

end AffineCore.StageAnalysis
