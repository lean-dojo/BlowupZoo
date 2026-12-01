/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 950 to 974

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `950`. -/
def resNode950 : ℕ := precomputed% 26775 0x4f6c874d5f9505c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 950)
    (fun v ↦ residualKernel.profStage1 v 950) 950)

/-- At `β = 950π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode950`. -/
theorem resNode950_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 950)
      (fun v ↦ residualKernel.profStage1 v 950) 950 resNode950 = true := by
  decide +kernel

/-- The packed pairings at the node `951`. -/
def resNode951 : ℕ := precomputed% 26775 0x1abdbc2b96711ae3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 951)
    (fun v ↦ residualKernel.profStage1 v 951) 951)

/-- At `β = 951π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode951`. -/
theorem resNode951_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 951)
      (fun v ↦ residualKernel.profStage1 v 951) 951 resNode951 = true := by
  decide +kernel

/-- The packed pairings at the node `952`. -/
def resNode952 : ℕ := precomputed% 26775 0x7e606f8219124f64
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 952)
    (fun v ↦ residualKernel.profStage1 v 952) 952)

/-- At `β = 952π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode952`. -/
theorem resNode952_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 952)
      (fun v ↦ residualKernel.profStage1 v 952) 952 resNode952 = true := by
  decide +kernel

/-- The packed pairings at the node `953`. -/
def resNode953 : ℕ := precomputed% 26775 0x87c4e2b7ac2a1317
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 953)
    (fun v ↦ residualKernel.profStage1 v 953) 953)

/-- At `β = 953π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode953`. -/
theorem resNode953_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 953)
      (fun v ↦ residualKernel.profStage1 v 953) 953 resNode953 = true := by
  decide +kernel

/-- The packed pairings at the node `954`. -/
def resNode954 : ℕ := precomputed% 26775 0xe50d92ae04ef943c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 954)
    (fun v ↦ residualKernel.profStage1 v 954) 954)

/-- At `β = 954π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode954`. -/
theorem resNode954_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 954)
      (fun v ↦ residualKernel.profStage1 v 954) 954 resNode954 = true := by
  decide +kernel

/-- The packed pairings at the node `955`. -/
def resNode955 : ℕ := precomputed% 26775 0x24e7e1bc2588e8b5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 955)
    (fun v ↦ residualKernel.profStage1 v 955) 955)

/-- At `β = 955π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode955`. -/
theorem resNode955_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 955)
      (fun v ↦ residualKernel.profStage1 v 955) 955 resNode955 = true := by
  decide +kernel

/-- The packed pairings at the node `956`. -/
def resNode956 : ℕ := precomputed% 26775 0x0cf4b33ecb433225
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 956)
    (fun v ↦ residualKernel.profStage1 v 956) 956)

/-- At `β = 956π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode956`. -/
theorem resNode956_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 956)
      (fun v ↦ residualKernel.profStage1 v 956) 956 resNode956 = true := by
  decide +kernel

/-- The packed pairings at the node `957`. -/
def resNode957 : ℕ := precomputed% 26775 0x9f75638ecbe7d554
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 957)
    (fun v ↦ residualKernel.profStage1 v 957) 957)

/-- At `β = 957π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode957`. -/
theorem resNode957_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 957)
      (fun v ↦ residualKernel.profStage1 v 957) 957 resNode957 = true := by
  decide +kernel

/-- The packed pairings at the node `958`. -/
def resNode958 : ℕ := precomputed% 26775 0xb78681e0a6989db9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 958)
    (fun v ↦ residualKernel.profStage1 v 958) 958)

/-- At `β = 958π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode958`. -/
theorem resNode958_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 958)
      (fun v ↦ residualKernel.profStage1 v 958) 958 resNode958 = true := by
  decide +kernel

/-- The packed pairings at the node `959`. -/
def resNode959 : ℕ := precomputed% 26775 0x25fa1e0ce1d2cbdc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 959)
    (fun v ↦ residualKernel.profStage1 v 959) 959)

/-- At `β = 959π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode959`. -/
theorem resNode959_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 959)
      (fun v ↦ residualKernel.profStage1 v 959) 959 resNode959 = true := by
  decide +kernel

/-- The packed pairings at the node `960`. -/
def resNode960 : ℕ := precomputed% 26775 0x6e4ab7dccddad4dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 960)
    (fun v ↦ residualKernel.profStage1 v 960) 960)

/-- At `β = 960π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode960`. -/
theorem resNode960_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 960)
      (fun v ↦ residualKernel.profStage1 v 960) 960 resNode960 = true := by
  decide +kernel

/-- The packed pairings at the node `961`. -/
def resNode961 : ℕ := precomputed% 26775 0x90426cf8cf9ca7f5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 961)
    (fun v ↦ residualKernel.profStage1 v 961) 961)

/-- At `β = 961π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode961`. -/
theorem resNode961_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 961)
      (fun v ↦ residualKernel.profStage1 v 961) 961 resNode961 = true := by
  decide +kernel

/-- The packed pairings at the node `962`. -/
def resNode962 : ℕ := precomputed% 26775 0x6876046d491c06ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 962)
    (fun v ↦ residualKernel.profStage1 v 962) 962)

/-- At `β = 962π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode962`. -/
theorem resNode962_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 962)
      (fun v ↦ residualKernel.profStage1 v 962) 962 resNode962 = true := by
  decide +kernel

/-- The packed pairings at the node `963`. -/
def resNode963 : ℕ := precomputed% 26775 0x7b1ded4a0928942f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 963)
    (fun v ↦ residualKernel.profStage1 v 963) 963)

/-- At `β = 963π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode963`. -/
theorem resNode963_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 963)
      (fun v ↦ residualKernel.profStage1 v 963) 963 resNode963 = true := by
  decide +kernel

/-- The packed pairings at the node `964`. -/
def resNode964 : ℕ := precomputed% 26775 0xc5ca010fbe410701
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 964)
    (fun v ↦ residualKernel.profStage1 v 964) 964)

/-- At `β = 964π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode964`. -/
theorem resNode964_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 964)
      (fun v ↦ residualKernel.profStage1 v 964) 964 resNode964 = true := by
  decide +kernel

/-- The packed pairings at the node `965`. -/
def resNode965 : ℕ := precomputed% 26775 0xbc4bb9ad274a41ca
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 965)
    (fun v ↦ residualKernel.profStage1 v 965) 965)

/-- At `β = 965π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode965`. -/
theorem resNode965_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 965)
      (fun v ↦ residualKernel.profStage1 v 965) 965 resNode965 = true := by
  decide +kernel

/-- The packed pairings at the node `966`. -/
def resNode966 : ℕ := precomputed% 26775 0x18bd134e2d9eff81
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 966)
    (fun v ↦ residualKernel.profStage1 v 966) 966)

/-- At `β = 966π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode966`. -/
theorem resNode966_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 966)
      (fun v ↦ residualKernel.profStage1 v 966) 966 resNode966 = true := by
  decide +kernel

/-- The packed pairings at the node `967`. -/
def resNode967 : ℕ := precomputed% 26775 0x731a3322dbc42b55
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 967)
    (fun v ↦ residualKernel.profStage1 v 967) 967)

/-- At `β = 967π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode967`. -/
theorem resNode967_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 967)
      (fun v ↦ residualKernel.profStage1 v 967) 967 resNode967 = true := by
  decide +kernel

/-- The packed pairings at the node `968`. -/
def resNode968 : ℕ := precomputed% 26775 0x9136bd663e242a2b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 968)
    (fun v ↦ residualKernel.profStage1 v 968) 968)

/-- At `β = 968π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode968`. -/
theorem resNode968_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 968)
      (fun v ↦ residualKernel.profStage1 v 968) 968 resNode968 = true := by
  decide +kernel

/-- The packed pairings at the node `969`. -/
def resNode969 : ℕ := precomputed% 26775 0xb17c995cf022ef92
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 969)
    (fun v ↦ residualKernel.profStage1 v 969) 969)

/-- At `β = 969π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode969`. -/
theorem resNode969_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 969)
      (fun v ↦ residualKernel.profStage1 v 969) 969 resNode969 = true := by
  decide +kernel

/-- The packed pairings at the node `970`. -/
def resNode970 : ℕ := precomputed% 26775 0x33954897d6005dc6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 970)
    (fun v ↦ residualKernel.profStage1 v 970) 970)

/-- At `β = 970π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode970`. -/
theorem resNode970_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 970)
      (fun v ↦ residualKernel.profStage1 v 970) 970 resNode970 = true := by
  decide +kernel

/-- The packed pairings at the node `971`. -/
def resNode971 : ℕ := precomputed% 26775 0x34615ee63e64ab3e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 971)
    (fun v ↦ residualKernel.profStage1 v 971) 971)

/-- At `β = 971π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode971`. -/
theorem resNode971_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 971)
      (fun v ↦ residualKernel.profStage1 v 971) 971 resNode971 = true := by
  decide +kernel

/-- The packed pairings at the node `972`. -/
def resNode972 : ℕ := precomputed% 26775 0x5c41f8afead00d1b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 972)
    (fun v ↦ residualKernel.profStage1 v 972) 972)

/-- At `β = 972π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode972`. -/
theorem resNode972_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 972)
      (fun v ↦ residualKernel.profStage1 v 972) 972 resNode972 = true := by
  decide +kernel

/-- The packed pairings at the node `973`. -/
def resNode973 : ℕ := precomputed% 26775 0x498a3d90f103a6b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 973)
    (fun v ↦ residualKernel.profStage1 v 973) 973)

/-- At `β = 973π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode973`. -/
theorem resNode973_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 973)
      (fun v ↦ residualKernel.profStage1 v 973) 973 resNode973 = true := by
  decide +kernel

/-- The packed pairings at the node `974`. -/
def resNode974 : ℕ := precomputed% 26775 0x47f176329cde9d6a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 974)
    (fun v ↦ residualKernel.profStage1 v 974) 974)

/-- At `β = 974π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode974`. -/
theorem resNode974_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 974)
      (fun v ↦ residualKernel.profStage1 v 974) 974 resNode974 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
