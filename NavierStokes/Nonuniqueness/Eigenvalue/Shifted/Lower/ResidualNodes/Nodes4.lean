/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 120 to 149

For every node `j` of this range, `nodeLit120` to `nodeLit149` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `120`. -/
def nodeLit120 : ℕ := precomputed% 26775 0x5d3a730bbc579ce2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 120)
    (fun v ↦ residualKernel.profStage1 v 120) 120)

/-- The check of the node `120`. -/
theorem nodeLit120_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 120)
      (fun v ↦ residualKernel.profStage1 v 120) 120 nodeLit120 = true := by
  decide +kernel

/-- The packed pairings at the node `121`. -/
def nodeLit121 : ℕ := precomputed% 26775 0xc4b481d14b444235
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 121)
    (fun v ↦ residualKernel.profStage1 v 121) 121)

/-- The check of the node `121`. -/
theorem nodeLit121_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 121)
      (fun v ↦ residualKernel.profStage1 v 121) 121 nodeLit121 = true := by
  decide +kernel

/-- The packed pairings at the node `122`. -/
def nodeLit122 : ℕ := precomputed% 26775 0x4e1ba3e6aad2bf44
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 122)
    (fun v ↦ residualKernel.profStage1 v 122) 122)

/-- The check of the node `122`. -/
theorem nodeLit122_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 122)
      (fun v ↦ residualKernel.profStage1 v 122) 122 nodeLit122 = true := by
  decide +kernel

/-- The packed pairings at the node `123`. -/
def nodeLit123 : ℕ := precomputed% 26775 0xfa749a5c0addb612
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 123)
    (fun v ↦ residualKernel.profStage1 v 123) 123)

/-- The check of the node `123`. -/
theorem nodeLit123_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 123)
      (fun v ↦ residualKernel.profStage1 v 123) 123 nodeLit123 = true := by
  decide +kernel

/-- The packed pairings at the node `124`. -/
def nodeLit124 : ℕ := precomputed% 26775 0xa01aeadfde09d3cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 124)
    (fun v ↦ residualKernel.profStage1 v 124) 124)

/-- The check of the node `124`. -/
theorem nodeLit124_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 124)
      (fun v ↦ residualKernel.profStage1 v 124) 124 nodeLit124 = true := by
  decide +kernel

/-- The packed pairings at the node `125`. -/
def nodeLit125 : ℕ := precomputed% 26775 0x88a90a6effd5d302
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 125)
    (fun v ↦ residualKernel.profStage1 v 125) 125)

/-- The check of the node `125`. -/
theorem nodeLit125_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 125)
      (fun v ↦ residualKernel.profStage1 v 125) 125 nodeLit125 = true := by
  decide +kernel

/-- The packed pairings at the node `126`. -/
def nodeLit126 : ℕ := precomputed% 26775 0x454e6ae11334e480
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 126)
    (fun v ↦ residualKernel.profStage1 v 126) 126)

/-- The check of the node `126`. -/
theorem nodeLit126_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 126)
      (fun v ↦ residualKernel.profStage1 v 126) 126 nodeLit126 = true := by
  decide +kernel

/-- The packed pairings at the node `127`. -/
def nodeLit127 : ℕ := precomputed% 26775 0xded05fca7bb9bba7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 127)
    (fun v ↦ residualKernel.profStage1 v 127) 127)

/-- The check of the node `127`. -/
theorem nodeLit127_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 127)
      (fun v ↦ residualKernel.profStage1 v 127) 127 nodeLit127 = true := by
  decide +kernel

/-- The packed pairings at the node `128`. -/
def nodeLit128 : ℕ := precomputed% 26775 0x002e3427e1613e0b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 128)
    (fun v ↦ residualKernel.profStage1 v 128) 128)

/-- The check of the node `128`. -/
theorem nodeLit128_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 128)
      (fun v ↦ residualKernel.profStage1 v 128) 128 nodeLit128 = true := by
  decide +kernel

/-- The packed pairings at the node `129`. -/
def nodeLit129 : ℕ := precomputed% 26775 0x465cedbc06b87389
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 129)
    (fun v ↦ residualKernel.profStage1 v 129) 129)

/-- The check of the node `129`. -/
theorem nodeLit129_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 129)
      (fun v ↦ residualKernel.profStage1 v 129) 129 nodeLit129 = true := by
  decide +kernel

/-- The packed pairings at the node `130`. -/
def nodeLit130 : ℕ := precomputed% 26775 0x1e957335e6aab717
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 130)
    (fun v ↦ residualKernel.profStage1 v 130) 130)

/-- The check of the node `130`. -/
theorem nodeLit130_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 130)
      (fun v ↦ residualKernel.profStage1 v 130) 130 nodeLit130 = true := by
  decide +kernel

/-- The packed pairings at the node `131`. -/
def nodeLit131 : ℕ := precomputed% 26775 0x4930f59613297017
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 131)
    (fun v ↦ residualKernel.profStage1 v 131) 131)

/-- The check of the node `131`. -/
theorem nodeLit131_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 131)
      (fun v ↦ residualKernel.profStage1 v 131) 131 nodeLit131 = true := by
  decide +kernel

/-- The packed pairings at the node `132`. -/
def nodeLit132 : ℕ := precomputed% 26775 0x94520e04d30e088d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 132)
    (fun v ↦ residualKernel.profStage1 v 132) 132)

/-- The check of the node `132`. -/
theorem nodeLit132_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 132)
      (fun v ↦ residualKernel.profStage1 v 132) 132 nodeLit132 = true := by
  decide +kernel

/-- The packed pairings at the node `133`. -/
def nodeLit133 : ℕ := precomputed% 26775 0x0c5db2dcc49b1e0e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 133)
    (fun v ↦ residualKernel.profStage1 v 133) 133)

/-- The check of the node `133`. -/
theorem nodeLit133_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 133)
      (fun v ↦ residualKernel.profStage1 v 133) 133 nodeLit133 = true := by
  decide +kernel

/-- The packed pairings at the node `134`. -/
def nodeLit134 : ℕ := precomputed% 26775 0xa8c1683f52202da8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 134)
    (fun v ↦ residualKernel.profStage1 v 134) 134)

/-- The check of the node `134`. -/
theorem nodeLit134_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 134)
      (fun v ↦ residualKernel.profStage1 v 134) 134 nodeLit134 = true := by
  decide +kernel

/-- The packed pairings at the node `135`. -/
def nodeLit135 : ℕ := precomputed% 26775 0xaba94569d7787828
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 135)
    (fun v ↦ residualKernel.profStage1 v 135) 135)

/-- The check of the node `135`. -/
theorem nodeLit135_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 135)
      (fun v ↦ residualKernel.profStage1 v 135) 135 nodeLit135 = true := by
  decide +kernel

/-- The packed pairings at the node `136`. -/
def nodeLit136 : ℕ := precomputed% 26775 0xaa9ee985c79e5472
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 136)
    (fun v ↦ residualKernel.profStage1 v 136) 136)

/-- The check of the node `136`. -/
theorem nodeLit136_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 136)
      (fun v ↦ residualKernel.profStage1 v 136) 136 nodeLit136 = true := by
  decide +kernel

/-- The packed pairings at the node `137`. -/
def nodeLit137 : ℕ := precomputed% 26775 0xa6feff1d3041d2d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 137)
    (fun v ↦ residualKernel.profStage1 v 137) 137)

/-- The check of the node `137`. -/
theorem nodeLit137_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 137)
      (fun v ↦ residualKernel.profStage1 v 137) 137 nodeLit137 = true := by
  decide +kernel

/-- The packed pairings at the node `138`. -/
def nodeLit138 : ℕ := precomputed% 26775 0xad1a2abffc9c4ed4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 138)
    (fun v ↦ residualKernel.profStage1 v 138) 138)

/-- The check of the node `138`. -/
theorem nodeLit138_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 138)
      (fun v ↦ residualKernel.profStage1 v 138) 138 nodeLit138 = true := by
  decide +kernel

/-- The packed pairings at the node `139`. -/
def nodeLit139 : ℕ := precomputed% 26775 0x19f4849df7b5232f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 139)
    (fun v ↦ residualKernel.profStage1 v 139) 139)

/-- The check of the node `139`. -/
theorem nodeLit139_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 139)
      (fun v ↦ residualKernel.profStage1 v 139) 139 nodeLit139 = true := by
  decide +kernel

/-- The packed pairings at the node `140`. -/
def nodeLit140 : ℕ := precomputed% 26775 0x409b8dd71e4d2790
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 140)
    (fun v ↦ residualKernel.profStage1 v 140) 140)

/-- The check of the node `140`. -/
theorem nodeLit140_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 140)
      (fun v ↦ residualKernel.profStage1 v 140) 140 nodeLit140 = true := by
  decide +kernel

/-- The packed pairings at the node `141`. -/
def nodeLit141 : ℕ := precomputed% 26775 0xefb5011cdcbc06d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 141)
    (fun v ↦ residualKernel.profStage1 v 141) 141)

/-- The check of the node `141`. -/
theorem nodeLit141_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 141)
      (fun v ↦ residualKernel.profStage1 v 141) 141 nodeLit141 = true := by
  decide +kernel

/-- The packed pairings at the node `142`. -/
def nodeLit142 : ℕ := precomputed% 26775 0xceb59fde23919403
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 142)
    (fun v ↦ residualKernel.profStage1 v 142) 142)

/-- The check of the node `142`. -/
theorem nodeLit142_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 142)
      (fun v ↦ residualKernel.profStage1 v 142) 142 nodeLit142 = true := by
  decide +kernel

/-- The packed pairings at the node `143`. -/
def nodeLit143 : ℕ := precomputed% 26775 0x5962ea3249f681d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 143)
    (fun v ↦ residualKernel.profStage1 v 143) 143)

/-- The check of the node `143`. -/
theorem nodeLit143_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 143)
      (fun v ↦ residualKernel.profStage1 v 143) 143 nodeLit143 = true := by
  decide +kernel

/-- The packed pairings at the node `144`. -/
def nodeLit144 : ℕ := precomputed% 26775 0x24b4550b04ffbe72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 144)
    (fun v ↦ residualKernel.profStage1 v 144) 144)

/-- The check of the node `144`. -/
theorem nodeLit144_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 144)
      (fun v ↦ residualKernel.profStage1 v 144) 144 nodeLit144 = true := by
  decide +kernel

/-- The packed pairings at the node `145`. -/
def nodeLit145 : ℕ := precomputed% 26775 0xb28b2380a619d597
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 145)
    (fun v ↦ residualKernel.profStage1 v 145) 145)

/-- The check of the node `145`. -/
theorem nodeLit145_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 145)
      (fun v ↦ residualKernel.profStage1 v 145) 145 nodeLit145 = true := by
  decide +kernel

/-- The packed pairings at the node `146`. -/
def nodeLit146 : ℕ := precomputed% 26775 0x3cba30f7e7e81964
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 146)
    (fun v ↦ residualKernel.profStage1 v 146) 146)

/-- The check of the node `146`. -/
theorem nodeLit146_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 146)
      (fun v ↦ residualKernel.profStage1 v 146) 146 nodeLit146 = true := by
  decide +kernel

/-- The packed pairings at the node `147`. -/
def nodeLit147 : ℕ := precomputed% 26775 0xa778f9e2663cf597
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 147)
    (fun v ↦ residualKernel.profStage1 v 147) 147)

/-- The check of the node `147`. -/
theorem nodeLit147_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 147)
      (fun v ↦ residualKernel.profStage1 v 147) 147 nodeLit147 = true := by
  decide +kernel

/-- The packed pairings at the node `148`. -/
def nodeLit148 : ℕ := precomputed% 26775 0x1cfea38d616b932a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 148)
    (fun v ↦ residualKernel.profStage1 v 148) 148)

/-- The check of the node `148`. -/
theorem nodeLit148_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 148)
      (fun v ↦ residualKernel.profStage1 v 148) 148 nodeLit148 = true := by
  decide +kernel

/-- The packed pairings at the node `149`. -/
def nodeLit149 : ℕ := precomputed% 26775 0x8d528853e43752f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 149)
    (fun v ↦ residualKernel.profStage1 v 149) 149)

/-- The check of the node `149`. -/
theorem nodeLit149_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 149)
      (fun v ↦ residualKernel.profStage1 v 149) 149 nodeLit149 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
