/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 125 to 149

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `125`. -/
def evNode125 : ℕ := precomputed% 2280 0xf30ef4ce5a18f5ea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 125)
    (fun v ↦ evenKernel.profStage1 v 125) 125)

/-- At `β = 125π/3612`, the stored values `evNode125` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode125_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 125)
      (fun v ↦ evenKernel.profStage1 v 125) 125 evNode125 = true := by
  decide +kernel

/-- The packed values at the node `126`. -/
def evNode126 : ℕ := precomputed% 2280 0xe27257bc034aabcf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 126)
    (fun v ↦ evenKernel.profStage1 v 126) 126)

/-- At `β = 126π/3612`, the stored values `evNode126` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode126_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 126)
      (fun v ↦ evenKernel.profStage1 v 126) 126 evNode126 = true := by
  decide +kernel

/-- The packed values at the node `127`. -/
def evNode127 : ℕ := precomputed% 2280 0xaae6b11632cfe230
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 127)
    (fun v ↦ evenKernel.profStage1 v 127) 127)

/-- At `β = 127π/3612`, the stored values `evNode127` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode127_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 127)
      (fun v ↦ evenKernel.profStage1 v 127) 127 evNode127 = true := by
  decide +kernel

/-- The packed values at the node `128`. -/
def evNode128 : ℕ := precomputed% 2280 0xc94fee92210141a8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 128)
    (fun v ↦ evenKernel.profStage1 v 128) 128)

/-- At `β = 128π/3612`, the stored values `evNode128` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode128_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 128)
      (fun v ↦ evenKernel.profStage1 v 128) 128 evNode128 = true := by
  decide +kernel

/-- The packed values at the node `129`. -/
def evNode129 : ℕ := precomputed% 2280 0x22eba1c116c079ac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 129)
    (fun v ↦ evenKernel.profStage1 v 129) 129)

/-- At `β = 129π/3612`, the stored values `evNode129` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode129_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 129)
      (fun v ↦ evenKernel.profStage1 v 129) 129 evNode129 = true := by
  decide +kernel

/-- The packed values at the node `130`. -/
def evNode130 : ℕ := precomputed% 2280 0x1862d559733656f0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 130)
    (fun v ↦ evenKernel.profStage1 v 130) 130)

/-- At `β = 130π/3612`, the stored values `evNode130` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode130_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 130)
      (fun v ↦ evenKernel.profStage1 v 130) 130 evNode130 = true := by
  decide +kernel

/-- The packed values at the node `131`. -/
def evNode131 : ℕ := precomputed% 2280 0xbe05425d13be687d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 131)
    (fun v ↦ evenKernel.profStage1 v 131) 131)

/-- At `β = 131π/3612`, the stored values `evNode131` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode131_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 131)
      (fun v ↦ evenKernel.profStage1 v 131) 131 evNode131 = true := by
  decide +kernel

/-- The packed values at the node `132`. -/
def evNode132 : ℕ := precomputed% 2280 0x7feb0502a403c6aa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 132)
    (fun v ↦ evenKernel.profStage1 v 132) 132)

/-- At `β = 132π/3612`, the stored values `evNode132` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode132_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 132)
      (fun v ↦ evenKernel.profStage1 v 132) 132 evNode132 = true := by
  decide +kernel

/-- The packed values at the node `133`. -/
def evNode133 : ℕ := precomputed% 2280 0x767245bde0147e2c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 133)
    (fun v ↦ evenKernel.profStage1 v 133) 133)

/-- At `β = 133π/3612`, the stored values `evNode133` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode133_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 133)
      (fun v ↦ evenKernel.profStage1 v 133) 133 evNode133 = true := by
  decide +kernel

/-- The packed values at the node `134`. -/
def evNode134 : ℕ := precomputed% 2280 0xa1ceeb548fec5a4d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 134)
    (fun v ↦ evenKernel.profStage1 v 134) 134)

/-- At `β = 134π/3612`, the stored values `evNode134` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode134_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 134)
      (fun v ↦ evenKernel.profStage1 v 134) 134 evNode134 = true := by
  decide +kernel

/-- The packed values at the node `135`. -/
def evNode135 : ℕ := precomputed% 2280 0x73ad3bd8880cb2f8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 135)
    (fun v ↦ evenKernel.profStage1 v 135) 135)

/-- At `β = 135π/3612`, the stored values `evNode135` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode135_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 135)
      (fun v ↦ evenKernel.profStage1 v 135) 135 evNode135 = true := by
  decide +kernel

/-- The packed values at the node `136`. -/
def evNode136 : ℕ := precomputed% 2280 0xdc5106fa615169a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 136)
    (fun v ↦ evenKernel.profStage1 v 136) 136)

/-- At `β = 136π/3612`, the stored values `evNode136` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode136_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 136)
      (fun v ↦ evenKernel.profStage1 v 136) 136 evNode136 = true := by
  decide +kernel

/-- The packed values at the node `137`. -/
def evNode137 : ℕ := precomputed% 2280 0xd0431ec840c94c46
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 137)
    (fun v ↦ evenKernel.profStage1 v 137) 137)

/-- At `β = 137π/3612`, the stored values `evNode137` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode137_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 137)
      (fun v ↦ evenKernel.profStage1 v 137) 137 evNode137 = true := by
  decide +kernel

/-- The packed values at the node `138`. -/
def evNode138 : ℕ := precomputed% 2280 0xf72db8020e268e6f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 138)
    (fun v ↦ evenKernel.profStage1 v 138) 138)

/-- At `β = 138π/3612`, the stored values `evNode138` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode138_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 138)
      (fun v ↦ evenKernel.profStage1 v 138) 138 evNode138 = true := by
  decide +kernel

/-- The packed values at the node `139`. -/
def evNode139 : ℕ := precomputed% 2280 0x59d9215df96cb091
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 139)
    (fun v ↦ evenKernel.profStage1 v 139) 139)

/-- At `β = 139π/3612`, the stored values `evNode139` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode139_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 139)
      (fun v ↦ evenKernel.profStage1 v 139) 139 evNode139 = true := by
  decide +kernel

/-- The packed values at the node `140`. -/
def evNode140 : ℕ := precomputed% 2280 0x5e84ace41c18b443
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 140)
    (fun v ↦ evenKernel.profStage1 v 140) 140)

/-- At `β = 140π/3612`, the stored values `evNode140` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode140_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 140)
      (fun v ↦ evenKernel.profStage1 v 140) 140 evNode140 = true := by
  decide +kernel

/-- The packed values at the node `141`. -/
def evNode141 : ℕ := precomputed% 2280 0x295c41b88d8887f0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 141)
    (fun v ↦ evenKernel.profStage1 v 141) 141)

/-- At `β = 141π/3612`, the stored values `evNode141` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode141_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 141)
      (fun v ↦ evenKernel.profStage1 v 141) 141 evNode141 = true := by
  decide +kernel

/-- The packed values at the node `142`. -/
def evNode142 : ℕ := precomputed% 2280 0xf39376dc0cafc0aa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 142)
    (fun v ↦ evenKernel.profStage1 v 142) 142)

/-- At `β = 142π/3612`, the stored values `evNode142` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode142_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 142)
      (fun v ↦ evenKernel.profStage1 v 142) 142 evNode142 = true := by
  decide +kernel

/-- The packed values at the node `143`. -/
def evNode143 : ℕ := precomputed% 2280 0xab37cad34fd302e6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 143)
    (fun v ↦ evenKernel.profStage1 v 143) 143)

/-- At `β = 143π/3612`, the stored values `evNode143` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode143_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 143)
      (fun v ↦ evenKernel.profStage1 v 143) 143 evNode143 = true := by
  decide +kernel

/-- The packed values at the node `144`. -/
def evNode144 : ℕ := precomputed% 2280 0x220c38792e6f357c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 144)
    (fun v ↦ evenKernel.profStage1 v 144) 144)

/-- At `β = 144π/3612`, the stored values `evNode144` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode144_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 144)
      (fun v ↦ evenKernel.profStage1 v 144) 144 evNode144 = true := by
  decide +kernel

/-- The packed values at the node `145`. -/
def evNode145 : ℕ := precomputed% 2280 0x974bcfd5bc54d8fa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 145)
    (fun v ↦ evenKernel.profStage1 v 145) 145)

/-- At `β = 145π/3612`, the stored values `evNode145` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode145_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 145)
      (fun v ↦ evenKernel.profStage1 v 145) 145 evNode145 = true := by
  decide +kernel

/-- The packed values at the node `146`. -/
def evNode146 : ℕ := precomputed% 2280 0xd10d0e36ad94b575
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 146)
    (fun v ↦ evenKernel.profStage1 v 146) 146)

/-- At `β = 146π/3612`, the stored values `evNode146` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode146_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 146)
      (fun v ↦ evenKernel.profStage1 v 146) 146 evNode146 = true := by
  decide +kernel

/-- The packed values at the node `147`. -/
def evNode147 : ℕ := precomputed% 2280 0xec6c8ed49d03923f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 147)
    (fun v ↦ evenKernel.profStage1 v 147) 147)

/-- At `β = 147π/3612`, the stored values `evNode147` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode147_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 147)
      (fun v ↦ evenKernel.profStage1 v 147) 147 evNode147 = true := by
  decide +kernel

/-- The packed values at the node `148`. -/
def evNode148 : ℕ := precomputed% 2280 0x6d8410e36503a8f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 148)
    (fun v ↦ evenKernel.profStage1 v 148) 148)

/-- At `β = 148π/3612`, the stored values `evNode148` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode148_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 148)
      (fun v ↦ evenKernel.profStage1 v 148) 148 evNode148 = true := by
  decide +kernel

/-- The packed values at the node `149`. -/
def evNode149 : ℕ := precomputed% 2280 0xe1060f133bfc8e84
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 149)
    (fun v ↦ evenKernel.profStage1 v 149) 149)

/-- At `β = 149π/3612`, the stored values `evNode149` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode149_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 149)
      (fun v ↦ evenKernel.profStage1 v 149) 149 evNode149 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
