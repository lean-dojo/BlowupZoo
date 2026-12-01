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
# The even residual pairings at the nodes 275 to 299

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

/-- The packed values at the node `275`. -/
def evNode275 : ℕ := precomputed% 2280 0x0bb81338ff09d4ac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 275)
    (fun v ↦ evenKernel.profStage1 v 275) 275)

/-- At `β = 275π/3612`, the stored values `evNode275` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode275_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 275)
      (fun v ↦ evenKernel.profStage1 v 275) 275 evNode275 = true := by
  decide +kernel

/-- The packed values at the node `276`. -/
def evNode276 : ℕ := precomputed% 2280 0x9274f678e1e08cfb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 276)
    (fun v ↦ evenKernel.profStage1 v 276) 276)

/-- At `β = 276π/3612`, the stored values `evNode276` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode276_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 276)
      (fun v ↦ evenKernel.profStage1 v 276) 276 evNode276 = true := by
  decide +kernel

/-- The packed values at the node `277`. -/
def evNode277 : ℕ := precomputed% 2280 0x4c2695c5fcffaa7e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 277)
    (fun v ↦ evenKernel.profStage1 v 277) 277)

/-- At `β = 277π/3612`, the stored values `evNode277` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode277_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 277)
      (fun v ↦ evenKernel.profStage1 v 277) 277 evNode277 = true := by
  decide +kernel

/-- The packed values at the node `278`. -/
def evNode278 : ℕ := precomputed% 2280 0xa7d40bbecac83abd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 278)
    (fun v ↦ evenKernel.profStage1 v 278) 278)

/-- At `β = 278π/3612`, the stored values `evNode278` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode278_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 278)
      (fun v ↦ evenKernel.profStage1 v 278) 278 evNode278 = true := by
  decide +kernel

/-- The packed values at the node `279`. -/
def evNode279 : ℕ := precomputed% 2280 0xe5dff443fbb3898c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 279)
    (fun v ↦ evenKernel.profStage1 v 279) 279)

/-- At `β = 279π/3612`, the stored values `evNode279` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode279_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 279)
      (fun v ↦ evenKernel.profStage1 v 279) 279 evNode279 = true := by
  decide +kernel

/-- The packed values at the node `280`. -/
def evNode280 : ℕ := precomputed% 2280 0xd193e6f0a2689bc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 280)
    (fun v ↦ evenKernel.profStage1 v 280) 280)

/-- At `β = 280π/3612`, the stored values `evNode280` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode280_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 280)
      (fun v ↦ evenKernel.profStage1 v 280) 280 evNode280 = true := by
  decide +kernel

/-- The packed values at the node `281`. -/
def evNode281 : ℕ := precomputed% 2280 0x6b690007b1be0785
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 281)
    (fun v ↦ evenKernel.profStage1 v 281) 281)

/-- At `β = 281π/3612`, the stored values `evNode281` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode281_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 281)
      (fun v ↦ evenKernel.profStage1 v 281) 281 evNode281 = true := by
  decide +kernel

/-- The packed values at the node `282`. -/
def evNode282 : ℕ := precomputed% 2280 0xdedd6e5db34b6131
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 282)
    (fun v ↦ evenKernel.profStage1 v 282) 282)

/-- At `β = 282π/3612`, the stored values `evNode282` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode282_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 282)
      (fun v ↦ evenKernel.profStage1 v 282) 282 evNode282 = true := by
  decide +kernel

/-- The packed values at the node `283`. -/
def evNode283 : ℕ := precomputed% 2280 0xa00731236c3ac8ba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 283)
    (fun v ↦ evenKernel.profStage1 v 283) 283)

/-- At `β = 283π/3612`, the stored values `evNode283` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode283_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 283)
      (fun v ↦ evenKernel.profStage1 v 283) 283 evNode283 = true := by
  decide +kernel

/-- The packed values at the node `284`. -/
def evNode284 : ℕ := precomputed% 2280 0xb4d872b28473a1ca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 284)
    (fun v ↦ evenKernel.profStage1 v 284) 284)

/-- At `β = 284π/3612`, the stored values `evNode284` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode284_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 284)
      (fun v ↦ evenKernel.profStage1 v 284) 284 evNode284 = true := by
  decide +kernel

/-- The packed values at the node `285`. -/
def evNode285 : ℕ := precomputed% 2280 0x1c79e7c03b62c017
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 285)
    (fun v ↦ evenKernel.profStage1 v 285) 285)

/-- At `β = 285π/3612`, the stored values `evNode285` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode285_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 285)
      (fun v ↦ evenKernel.profStage1 v 285) 285 evNode285 = true := by
  decide +kernel

/-- The packed values at the node `286`. -/
def evNode286 : ℕ := precomputed% 2280 0x037704c09179aed0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 286)
    (fun v ↦ evenKernel.profStage1 v 286) 286)

/-- At `β = 286π/3612`, the stored values `evNode286` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode286_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 286)
      (fun v ↦ evenKernel.profStage1 v 286) 286 evNode286 = true := by
  decide +kernel

/-- The packed values at the node `287`. -/
def evNode287 : ℕ := precomputed% 2280 0x0c3961c51a75b0d6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 287)
    (fun v ↦ evenKernel.profStage1 v 287) 287)

/-- At `β = 287π/3612`, the stored values `evNode287` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode287_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 287)
      (fun v ↦ evenKernel.profStage1 v 287) 287 evNode287 = true := by
  decide +kernel

/-- The packed values at the node `288`. -/
def evNode288 : ℕ := precomputed% 2280 0xdf2fd4d4ee816b0c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 288)
    (fun v ↦ evenKernel.profStage1 v 288) 288)

/-- At `β = 288π/3612`, the stored values `evNode288` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode288_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 288)
      (fun v ↦ evenKernel.profStage1 v 288) 288 evNode288 = true := by
  decide +kernel

/-- The packed values at the node `289`. -/
def evNode289 : ℕ := precomputed% 2280 0x22870c0827f0f770
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 289)
    (fun v ↦ evenKernel.profStage1 v 289) 289)

/-- At `β = 289π/3612`, the stored values `evNode289` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode289_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 289)
      (fun v ↦ evenKernel.profStage1 v 289) 289 evNode289 = true := by
  decide +kernel

/-- The packed values at the node `290`. -/
def evNode290 : ℕ := precomputed% 2280 0x63bbac050d0d12ba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 290)
    (fun v ↦ evenKernel.profStage1 v 290) 290)

/-- At `β = 290π/3612`, the stored values `evNode290` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode290_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 290)
      (fun v ↦ evenKernel.profStage1 v 290) 290 evNode290 = true := by
  decide +kernel

/-- The packed values at the node `291`. -/
def evNode291 : ℕ := precomputed% 2280 0xd2af017007a291d6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 291)
    (fun v ↦ evenKernel.profStage1 v 291) 291)

/-- At `β = 291π/3612`, the stored values `evNode291` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode291_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 291)
      (fun v ↦ evenKernel.profStage1 v 291) 291 evNode291 = true := by
  decide +kernel

/-- The packed values at the node `292`. -/
def evNode292 : ℕ := precomputed% 2280 0xea7814711838c1ec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 292)
    (fun v ↦ evenKernel.profStage1 v 292) 292)

/-- At `β = 292π/3612`, the stored values `evNode292` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode292_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 292)
      (fun v ↦ evenKernel.profStage1 v 292) 292 evNode292 = true := by
  decide +kernel

/-- The packed values at the node `293`. -/
def evNode293 : ℕ := precomputed% 2280 0x3629ad973f4d2cc0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 293)
    (fun v ↦ evenKernel.profStage1 v 293) 293)

/-- At `β = 293π/3612`, the stored values `evNode293` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode293_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 293)
      (fun v ↦ evenKernel.profStage1 v 293) 293 evNode293 = true := by
  decide +kernel

/-- The packed values at the node `294`. -/
def evNode294 : ℕ := precomputed% 2280 0xedcd3d8e5176f442
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 294)
    (fun v ↦ evenKernel.profStage1 v 294) 294)

/-- At `β = 294π/3612`, the stored values `evNode294` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode294_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 294)
      (fun v ↦ evenKernel.profStage1 v 294) 294 evNode294 = true := by
  decide +kernel

/-- The packed values at the node `295`. -/
def evNode295 : ℕ := precomputed% 2280 0xa5fbeb136a2225be
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 295)
    (fun v ↦ evenKernel.profStage1 v 295) 295)

/-- At `β = 295π/3612`, the stored values `evNode295` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode295_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 295)
      (fun v ↦ evenKernel.profStage1 v 295) 295 evNode295 = true := by
  decide +kernel

/-- The packed values at the node `296`. -/
def evNode296 : ℕ := precomputed% 2280 0x3bbe82220b15798f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 296)
    (fun v ↦ evenKernel.profStage1 v 296) 296)

/-- At `β = 296π/3612`, the stored values `evNode296` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode296_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 296)
      (fun v ↦ evenKernel.profStage1 v 296) 296 evNode296 = true := by
  decide +kernel

/-- The packed values at the node `297`. -/
def evNode297 : ℕ := precomputed% 2280 0x80b15cde9f178a1c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 297)
    (fun v ↦ evenKernel.profStage1 v 297) 297)

/-- At `β = 297π/3612`, the stored values `evNode297` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode297_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 297)
      (fun v ↦ evenKernel.profStage1 v 297) 297 evNode297 = true := by
  decide +kernel

/-- The packed values at the node `298`. -/
def evNode298 : ℕ := precomputed% 2280 0xe50887d636d7c8b6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 298)
    (fun v ↦ evenKernel.profStage1 v 298) 298)

/-- At `β = 298π/3612`, the stored values `evNode298` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode298_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 298)
      (fun v ↦ evenKernel.profStage1 v 298) 298 evNode298 = true := by
  decide +kernel

/-- The packed values at the node `299`. -/
def evNode299 : ℕ := precomputed% 2280 0xf1626f022ffd8334
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 299)
    (fun v ↦ evenKernel.profStage1 v 299) 299)

/-- At `β = 299π/3612`, the stored values `evNode299` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode299_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 299)
      (fun v ↦ evenKernel.profStage1 v 299) 299 evNode299 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
