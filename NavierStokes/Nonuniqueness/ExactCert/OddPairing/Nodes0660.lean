/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0648
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5280` to `5287` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5280` to `5287`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node5280` to `node5287`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5280_first`, `_second` to `node5287_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `5280`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5280 : ℕ :=
  consChunk 288 0x800000000000000b0aa87be38000000000000030fe00c3027fffffffffffffa53bbad1ed <|
  consChunk 288 0x8000000000000007b24e7bd27ffffffffffffff47cc7c0ab7ffffffffffffff1ae8eef0e <|
  consChunk 288 0x7ffffffffffffffb9f33d13c8000000000000005266d5f6b7ffffffffffffff9b8a97f9b <|
  consChunk 288 0x8000000000000002468405007ffffffffffffffdc83aa01f800000000000000498a5e336 <|
  consChunk 288 0x7ffffffffffffffe3d09eb5a7ffffffffffffffe495e43ea80000000000000023b2d7e70 <|
  consChunk 288 0x7fffffffffffffff75416a3480000000000000020dcbf295800000000000000000e4b683 <|
  consChunk 288 0x7fffffffffffffffb495cf7180000000000000013653b4897ffffffffffffffeff6554a2 <|
  consChunk 288 0x7fffffffffffffff2038c1b77fffffffffffffffbef78ff07ffffffffffffffeb359c304 <|
  consChunk 288 0x80000000000b096802a4203b80000000017c0058fc9791d77ffffffffffffffff20bada8 <|
  consChunk 288 0x80000000000006d6ed670d1080000000000067faca8123708000000000003a06ccf63eaf <|
  consChunk 288 0x8000000000001ab1b6ec2eb88000000000000487a63eb23d800000000000183354b7ab71 <|
  consChunk 288 0x8000000000000337be8a544580000000000000a0c53cd2d48000000000000b711f17350d <|
  consChunk 288 0x800000000000004e03871730800000000000003faaab01b580000000000000155810e079 <|
  consChunk 288 0x8000000000000030fef328c08000000000000002c5e6340380000000000000d6635ca754 <|
  consChunk 288 0x800000000000002b36c120a480000000000000681534d3458000000000000008087a6d3f <|
  consChunk 288 0x80000000000000099b59c911800000000000001a278ab6e2800000000000000fe5d3195b <|
  consChunk 288 0x8000000000000005c6428f988000000000000004937cc4e0800000000000003609952140 <|
  0x800000000000be418bbdb9fc800000000000515186a8a3e380000000000000003eb153bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5280` pass. -/
theorem node5280_first : firstCheck 5280 node5280 = true := by
  cega

/-- The fields `13` to `24` of the node `5280` pass. -/
theorem node5280_second : fieldsCheck 13 12 5280 node5280 = true := by
  cega

/-- The stored value of the node `5281`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5281 : ℕ :=
  consChunk 288 0x800000000000000adb00497f80000000000000301fac41c67fffffffffffffa68dce012d <|
  consChunk 288 0x80000000000000078efa91af7ffffffffffffff4af9f0fe27ffffffffffffff1ef728ef9 <|
  consChunk 288 0x7ffffffffffffffbb3df4ce9800000000000000510ae96777ffffffffffffff9d562bbc8 <|
  consChunk 288 0x80000000000000023c0fe10a7ffffffffffffffdd2fb3e31800000000000000483ad585d <|
  consChunk 288 0x7ffffffffffffffe4570f51c7ffffffffffffffe50b93d0a800000000000000230b25934 <|
  consChunk 288 0x7fffffffffffffff782aae1580000000000000020487535980000000000000000146e482 <|
  consChunk 288 0x7fffffffffffffffb579ad4f80000000000000013093893e7fffffffffffffff03ba95bc <|
  consChunk 288 0x7fffffffffffffff2425c4ab7fffffffffffffffbfc5f7087ffffffffffffffeb93ab535 <|
  consChunk 288 0x80000000000af0be11cf0ea68000000001797b4f1c8d12f87ffffffffffffffff2867528 <|
  consChunk 288 0x80000000000006c9528a243880000000000066b62cdcff6180000000000039d76a855b85 <|
  consChunk 288 0x8000000000001a8ef13c80428000000000000473e5d3638880000000000017db7beaf242 <|
  consChunk 288 0x800000000000032ca8bab52a800000000000009e58c80c018000000000000b4bc238721e <|
  consChunk 288 0x800000000000004c67187ee0800000000000003e7c0db2808000000000000014f6ab99fa <|
  consChunk 288 0x800000000000002ffd1d964a8000000000000002c207706d80000000000000d30d3b0ac2 <|
  consChunk 288 0x800000000000002a757a719980000000000000667e2adaaf8000000000000007ef063c3a <|
  consChunk 288 0x800000000000000978761d1f80000000000000199e1703fc800000000000000fdeee81cf <|
  consChunk 288 0x8000000000000005ad3b05d08000000000000004846b7a68800000000000003531e17166 <|
  0x800000000000bde76cea14db80000000000050f6411f261680000000000000003e67b4f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5281` pass. -/
theorem node5281_first : firstCheck 5281 node5281 = true := by
  cega

/-- The fields `13` to `24` of the node `5281` pass. -/
theorem node5281_second : fieldsCheck 13 12 5281 node5281 = true := by
  cega

/-- The stored value of the node `5282`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5282 : ℕ :=
  consChunk 288 0x800000000000000aac356250800000000000002f4596e6a27fffffffffffffa7da86f82a <|
  consChunk 288 0x80000000000000076c52b7777ffffffffffffff4e18587227ffffffffffffff22f1cd302 <|
  consChunk 288 0x7ffffffffffffffbc82391038000000000000004fb52a4897ffffffffffffff9f19184da <|
  consChunk 288 0x800000000000000231cf89937ffffffffffffffddd85644380000000000000046f18e0ab <|
  consChunk 288 0x7ffffffffffffffe4dae0f557ffffffffffffffe57f1b9498000000000000002266976f8 <|
  consChunk 288 0x7fffffffffffffff7b04eaba8000000000000001fb6f3c71800000000000000001a5532a <|
  consChunk 288 0x7fffffffffffffffb65af88c80000000000000012aef75337fffffffffffffff07fb7c30 <|
  consChunk 288 0x7fffffffffffffff280040b47fffffffffffffffc09196e87ffffffffffffffebeff809e <|
  consChunk 288 0x80000000000ad8600fbee6d5800000000176faea614a72827ffffffffffffffff2fe2c30 <|
  consChunk 288 0x80000000000006bcbffade9a800000000000657887594b7e80000000000039a9a115f3fe <|
  consChunk 288 0x8000000000001a6c35a097368000000000000461111ab0a080000000000017863c2ff509 <|
  consChunk 288 0x800000000000032203f7e43f800000000000009c34e956ee8000000000000b27997292dd <|
  consChunk 288 0x800000000000004ad1d2ced0800000000000003d6edafcb38000000000000014a393344b <|
  consChunk 288 0x800000000000002f09ccdd178000000000000002beb66a2f80000000000000cfe49d584e <|
  consChunk 288 0x8000000000000029c35d6d978000000000000064ec6b91bd8000000000000007dd0bfd08 <|
  consChunk 288 0x8000000000000009552f9cd180000000000000191b8944fe800000000000000fd90b4bc1 <|
  consChunk 288 0x800000000000000594aa3707800000000000000475645c8a80000000000000345fea8eec <|
  0x800000000000bd8d71b10f76800000000000509b78484edd80000000000000003e1ea5c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5282` pass. -/
theorem node5282_first : firstCheck 5282 node5282 = true := by
  cega

/-- The fields `13` to `24` of the node `5282` pass. -/
theorem node5282_second : fieldsCheck 13 12 5282 node5282 = true := by
  cega

/-- The stored value of the node `5283`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5283 : ℕ :=
  consChunk 288 0x800000000000000a7ebfb989800000000000002e70293a357fffffffffffffa92187a75a <|
  consChunk 288 0x80000000000000074ab5d30a7ffffffffffffff51217c20c7ffffffffffffff26d2408d4 <|
  consChunk 288 0x7ffffffffffffffbdbb096168000000000000004e67677387ffffffffffffffa0ce125d6 <|
  consChunk 288 0x800000000000000227e634347ffffffffffffffde79f4d0080000000000000045b2eb9c5 <|
  consChunk 288 0x7ffffffffffffffe559739e07ffffffffffffffe5f0a838f80000000000000021c83c4fc <|
  consChunk 288 0x7fffffffffffffff7db04fcb8000000000000001f29a474c800000000000000001ec97c2 <|
  consChunk 288 0x7fffffffffffffffb74afee88000000000000001258423f77fffffffffffffff0c2a4d89 <|
  consChunk 288 0x7fffffffffffffff2bc153167fffffffffffffffc16bcd527ffffffffffffffec498b8eb <|
  consChunk 288 0x80000000000ac0388f83b9348000000001747f7afccc6a1d7ffffffffffffffff364867c <|
  consChunk 288 0x80000000000006b0bf050623800000000000643da04b9801800000000000397d97b05577 <|
  consChunk 288 0x8000000000001a49d0931793800000000000044e58b0e42d8000000000001731a5623a07 <|
  consChunk 288 0x800000000000031760ede965800000000000009a23e145318000000000000b0390f84ee5 <|
  consChunk 288 0x800000000000004944c42404800000000000003c646d6fd9800000000000001452fb119f <|
  consChunk 288 0x800000000000002e18fbebe98000000000000002bbbe158980000000000000ccbccb1f5d <|
  consChunk 288 0x800000000000002911a05cdb800000000000006360c381ed8000000000000007cae72c38 <|
  consChunk 288 0x800000000000000933b8630c800000000000001899e230f8800000000000000fd2589f61 <|
  consChunk 288 0x80000000000000057c8db300800000000000000467886afe80000000000000338fd54e7a <|
  0x800000000000bd3393720b25800000000000504128f0520780000000000000003dd62653

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5283` pass. -/
theorem node5283_first : firstCheck 5283 node5283 = true := by
  cega

/-- The fields `13` to `24` of the node `5283` pass. -/
theorem node5283_second : fieldsCheck 13 12 5283 node5283 = true := by
  cega

/-- The stored value of the node `5284`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5284 : ℕ :=
  consChunk 288 0x800000000000000a52f7b36e800000000000002d9fad074e7fffffffffffffaa628fbb4f <|
  consChunk 288 0x80000000000000072a69e2be7ffffffffffffff5410ca5df7ffffffffffffff2a93a59c2 <|
  consChunk 288 0x7ffffffffffffffbee4b6ce88000000000000004d22f5cd07ffffffffffffffa2712ec4f <|
  consChunk 288 0x80000000000000021e6da4a37ffffffffffffffdf11e59ea8000000000000004482307fc <|
  consChunk 288 0x7ffffffffffffffe5d0d70d57ffffffffffffffe6605cc3780000000000000021325b7aa <|
  consChunk 288 0x7fffffffffffffff80153bfb8000000000000001ea191c398000000000000000020e780e <|
  consChunk 288 0x7fffffffffffffffb856808c80000000000000012066dd587fffffffffffffff1048c432 <|
  consChunk 288 0x7fffffffffffffff2f63d7cd7fffffffffffffffc261754d7ffffffffffffffec9faf6b6 <|
  consChunk 288 0x80000000000aa835d7a06fe980000000017209433797e0767ffffffffffffffff3aef1ab <|
  consChunk 288 0x80000000000006a4dbb16b908000000000006301e2f523a880000000000039534b07e732 <|
  consChunk 288 0x8000000000001a280216c782800000000000043b05b03dc580000000000016dc0b6b75d4 <|
  consChunk 288 0x800000000000030c5e0d8c1c8000000000000097f1cba4ad8000000000000adeb969e36f <|
  consChunk 288 0x8000000000000047c10dc721800000000000003b3fd1d8628000000000000013f955256b <|
  consChunk 288 0x800000000000002d2020572d8000000000000002b8856a1a80000000000000c96de53f89 <|
  consChunk 288 0x800000000000002852c70c5f8000000000000061dc4737528000000000000007b0e56405 <|
  consChunk 288 0x800000000000000915a4de5d8000000000000018141fa0c4800000000000000fc8f049ca <|
  consChunk 288 0x800000000000000564e317a180000000000000045b8c4bf18000000000000032be9bb2e6 <|
  0x800000000000bcd9e028de518000000000004fe75df0e5f080000000000000003d8e2bf6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5284` pass. -/
theorem node5284_first : firstCheck 5284 node5284 = true := by
  cega

/-- The fields `13` to `24` of the node `5284` pass. -/
theorem node5284_second : fieldsCheck 13 12 5284 node5284 = true := by
  cega

/-- The stored value of the node `5285`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5285 : ℕ :=
  consChunk 288 0x800000000000000a2902ac74800000000000002cd439174d7fffffffffffffab9d8f2b81 <|
  consChunk 288 0x80000000000000070b8c8d0e7ffffffffffffff56e45c04c7ffffffffffffff2e33f827d <|
  consChunk 288 0x7ffffffffffffffbffdb0d2d8000000000000004be8620227ffffffffffffffa400beca4 <|
  consChunk 288 0x800000000000000215708e8a7ffffffffffffffdf9f03fea8000000000000004360c72c5 <|
  consChunk 288 0x7ffffffffffffffe64035c5f7ffffffffffffffe6ce4d93b80000000000000020a5f684d <|
  consChunk 288 0x7fffffffffffffff822944aa8000000000000001e1f2c29680000000000000000204e873 <|
  consChunk 288 0x7fffffffffffffffb98306c280000000000000011ba0ee627fffffffffffffff1457c9a2 <|
  consChunk 288 0x7fffffffffffffff32e5932a7fffffffffffffffc37837d57ffffffffffffffecf215b9b <|
  consChunk 288 0x80000000000a904d6e4cd79880000000016f9867131f67cf7ffffffffffffffff3d8cfff <|
  consChunk 288 0x8000000000000698c2e0972d80000000000061c32207424c800000000000392a918807d7 <|
  consChunk 288 0x8000000000001a06f0bd29e88000000000000426a5e987ae800000000000168465a1367e <|
  consChunk 288 0x8000000000000300bf3b68e280000000000000957c4dd8ec8000000000000ab87f85ba77 <|
  consChunk 288 0x8000000000000046479056b28000000000000039ee5e5fbc80000000000000138f154241 <|
  consChunk 288 0x800000000000002c18b1afbb8000000000000002b4b3b20d80000000000000c5df04223e <|
  consChunk 288 0x80000000000000277e4a38d380000000000000605ffc2b0f80000000000000078a19edc4 <|
  consChunk 288 0x8000000000000008fbfdbd65800000000000001787575090800000000000000fbba7f144 <|
  consChunk 288 0x80000000000000054da8109c800000000000000451da6fdf8000000000000031ea938693 <|
  0x800000000000bc807f08cfc98000000000004f8e2f97612780000000000000003d46a1a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5285` pass. -/
theorem node5285_first : firstCheck 5285 node5285 = true := by
  cega

/-- The fields `13` to `24` of the node `5285` pass. -/
theorem node5285_second : fieldsCheck 13 12 5285 node5285 = true := by
  cega

/-- The stored value of the node `5286`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5286 : ℕ :=
  consChunk 288 0x800000000000000a00cabf2c800000000000002c0da847137fffffffffffffacd2ae0ea2 <|
  consChunk 288 0x8000000000000006ee0c949b7ffffffffffffff599d63d927ffffffffffffff31b487ab2 <|
  consChunk 288 0x7ffffffffffffffc106dad148000000000000004ab74e7987ffffffffffffffa57dae327 <|
  consChunk 288 0x80000000000000020ce8480a7ffffffffffffffe021ed903800000000000000424df4107 <|
  consChunk 288 0x7ffffffffffffffe6a801cb47ffffffffffffffe73a7e90e800000000000000202292f33 <|
  consChunk 288 0x7fffffffffffffff83f1550b8000000000000001da231081800000000000000001d33dd7 <|
  consChunk 288 0x7fffffffffffffffbacdd0b38000000000000001172db5b27fffffffffffffff18575dd4 <|
  consChunk 288 0x7fffffffffffffff3647b7267fffffffffffffffc4ad71597ffffffffffffffed40ea54a <|
  consChunk 288 0x80000000000a787df73908f480000000016d2ce2949a5d737ffffffffffffffff3e463e5 <|
  consChunk 288 0x800000000000068c4efe8c128000000000006080fda1c969800000000000390316ad361b <|
  consChunk 288 0x80000000000019e6a18c9cb2800000000000041122bb6bd4800000000000162a81553fb2 <|
  consChunk 288 0x80000000000002f47ac275c28000000000000092baa6e9c68000000000000a90ca395ff0 <|
  consChunk 288 0x8000000000000044d89eb38a80000000000000386c5b356f800000000000001312af15ca <|
  consChunk 288 0x800000000000002b014dca518000000000000002b09c032a80000000000000c20bbe034f <|
  consChunk 288 0x8000000000000026928dd320800000000000005eec79e969800000000000000755fe9d7d <|
  consChunk 288 0x8000000000000008e7503b808000000000000016f312edd5800000000000000faa98ee1c <|
  consChunk 288 0x800000000000000536da571a80000000000000044aadfd3f80000000000000311387d752 <|
  0x800000000000bc276c14bf958000000000004f35997b881980000000000000003cff8891

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5286` pass. -/
theorem node5286_first : firstCheck 5286 node5286 = true := by
  cega

/-- The fields `13` to `24` of the node `5286` pass. -/
theorem node5286_second : fieldsCheck 13 12 5286 node5286 = true := by
  cega

/-- The stored value of the node `5287`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5287 : ℕ :=
  consChunk 288 0x8000000000000009da036942800000000000002b4b9dba9f7fffffffffffffae02482940 <|
  consChunk 288 0x8000000000000006d1ad7c1d7ffffffffffffff5c3ff15387ffffffffffffff3519b87b0 <|
  consChunk 288 0x7ffffffffffffffc203593f1800000000000000498e8440c7ffffffffffffffa6eb5081e <|
  consChunk 288 0x800000000000000204be40d37ffffffffffffffe09cdda6a8000000000000004146fedaa <|
  consChunk 288 0x7ffffffffffffffe709da4d87ffffffffffffffe7a4e4da88000000000000001fa6566fb <|
  consChunk 288 0x7fffffffffffffff858079298000000000000001d29b8931800000000000000001855765 <|
  consChunk 288 0x7fffffffffffffffbc2c8c0f800000000000000112fbb5f07fffffffffffffff1c46b0d1 <|
  consChunk 288 0x7fffffffffffffff398ea9de7fffffffffffffffc5f6e3b77ffffffffffffffed8cc992f <|
  consChunk 288 0x80000000000a60cf0d052d8f80000000016ac688c7443c247ffffffffffffffff3da3ddb <|
  consChunk 288 0x800000000000067f82e85f718000000000005f3cdc4d457d80000000000038dc56774917 <|
  consChunk 288 0x80000000000019c6f66b05ae80000000000003fabd8d607080000000000015cefe00176f <|
  consChunk 288 0x80000000000002e7b7f4c15c800000000000008fbb5ac1458000000000000a67f7ff909d <|
  consChunk 288 0x800000000000004373da0cca8000000000000036c3fdc06b800000000000001287fdbaf2 <|
  consChunk 288 0x8000000000000029dd5a3e868000000000000002ad12065c80000000000000be036f3d26 <|
  consChunk 288 0x800000000000002594839f3a800000000000005d81b22b1580000000000000071805e29c <|
  consChunk 288 0x8000000000000008d77f5cf480000000000000165905aa11800000000000000f97074928 <|
  consChunk 288 0x80000000000000052077b16f800000000000000445f9205680000000000000303a8be2e2 <|
  0x800000000000bbce85b9385a8000000000004edd826486bb80000000000000003cb8f1e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5287` pass. -/
theorem node5287_first : firstCheck 5287 node5287 = true := by
  cega

/-- The fields `13` to `24` of the node `5287` pass. -/
theorem node5287_second : fieldsCheck 13 12 5287 node5287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
