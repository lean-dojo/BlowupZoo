/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0586
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4784` to `4791` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4784` to `4791`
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

* `node4784` to `node4791`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4784_first`, `_second` to `node4791_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4784`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4784 : ℕ :=
  consChunk 288 0x7fffffffffff9aafcc5db2f57fffffffffff02c72f5a584c800000000000b3519639eb6f <|
  consChunk 288 0x7fffffffffffd149f8d8d8d9800000000000528ede726fd3800000000000409bf26a0c52 <|
  consChunk 288 0x80000000000028a7650030d57fffffffffffeb5d39f4ebed8000000000001f93cf4342f7 <|
  consChunk 288 0x7ffffffffffff543bbc755c780000000000010dcdb8660e77fffffffffffeda38c13c990 <|
  consChunk 288 0x800000000000077d6661e2be80000000000009313ef9f16f7fffffffffffece2bebc7180 <|
  consChunk 288 0x8000000000000460297f7b7f7ffffffffffff405b4e2b2137ffffffffffffbed132e9d71 <|
  consChunk 288 0x80000000000001cba4e50db67ffffffffffff5804055e6c280000000000004e32190a8ed <|
  consChunk 288 0x800000000000079e7682c03e80000000000004cba5a3e8db800000000000057530487e97 <|
  consChunk 288 0x800000099df918d346ba3a408000000521c1e897a964391580000000000000d0ce8fc9e0 <|
  consChunk 288 0x80000001481f573b531de930800000017f464388e26d647280000003c5815af4b53512ae <|
  consChunk 288 0x800000000f637d78469db294800000005e8b720cc731f9b580000000c28f1bd274be2836 <|
  consChunk 288 0x8000000012c5655d77ad86cd800000002931b364b1a6b7848000000050d15fa422bdf4e2 <|
  consChunk 288 0x80000000071019ab88e0cb4780000000112944d5be67c9228000000006be80dac87f77d2 <|
  consChunk 288 0x8000000007fbb394e69b71c980000000004200625a97487b800000000897c47b3a5e575b <|
  consChunk 288 0x8000000004e1af7e1c08441a80000000040d2e7c733cee9b80000000012785c800e079f0 <|
  consChunk 288 0x80000000006ea280bf81034180000000032dde0df94b203580000000001d3128444c7013 <|
  consChunk 288 0x80000000000001fccbae7467800000000013dde7cf0b52928000000002b02ac6ab0836f9 <|
  0x800000000018b4e3e8bae427800000000018c8206e65767780000000000000010df719ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4784` pass. -/
theorem node4784_first : firstCheck 4784 node4784 = true := by
  cega

/-- The fields `13` to `24` of the node `4784` pass. -/
theorem node4784_second : fieldsCheck 13 12 4784 node4784 = true := by
  cega

/-- The stored value of the node `4785`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4785 : ℕ :=
  consChunk 288 0x7fffffffffff96e87d7244637ffffffffffefafc4e1375af800000000000b8b7b00ba734 <|
  consChunk 288 0x7fffffffffffcfc393994cbb8000000000005555c1fcdb798000000000004332042aeb9c <|
  consChunk 288 0x80000000000029f0854b96547fffffffffffeaadb1b5f0b78000000000002106671bf4d0 <|
  consChunk 288 0x7ffffffffffff4ccee4784a380000000000011b3aa5c62937fffffffffffed10e3ee195b <|
  consChunk 288 0x80000000000007babfd6b3c4800000000000098cf567f9507fffffffffffec6ea193ce65 <|
  consChunk 288 0x80000000000004b634b56e647ffffffffffff3857da791d77ffffffffffffbd3dca6a887 <|
  consChunk 288 0x800000000000020385d749617ffffffffffff547564c74f580000000000005118e237551 <|
  consChunk 288 0x80000000000007eb3adf8af080000000000004d182f0962680000000000005abe8bbb7ea <|
  consChunk 288 0x80000009c001bb89a1c259cc800000053153708ab7dd74a580000000000000f3015fdb6f <|
  consChunk 288 0x800000014c0f416488522b59800000018239283ce837079080000003cb98df07f42afa2a <|
  consChunk 288 0x800000000faa55fd777ddcfc800000005f63d33ea20cbd4180000000c39df7336b1dca74 <|
  consChunk 288 0x80000000130dc1558dca9fdf800000002950dbdfc5fa08a38000000051ac747e5c87c03f <|
  consChunk 288 0x80000000071f139ef7a019b0800000001149fd32b91fce148000000006d7093c5b95c839 <|
  consChunk 288 0x80000000081ad533984fee058000000000436f31bd3eddc6800000000897caba3f038cac <|
  consChunk 288 0x8000000004e8bb75f7048464800000000411769fa3e7396b80000000013073982ad5649e <|
  consChunk 288 0x80000000006e9863afc12e4c80000000033062a3eeb09d8880000000001f294e8f6521dd <|
  consChunk 288 0x800000000000020b24d5bec28000000000146d14da30a3848000000002be1db41e12e647 <|
  0x800000000018e42e6f6f307c800000000018f65efa92400a800000000000000113369c5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4785` pass. -/
theorem node4785_first : firstCheck 4785 node4785 = true := by
  cega

/-- The fields `13` to `24` of the node `4785` pass. -/
theorem node4785_second : fieldsCheck 13 12 4785 node4785 = true := by
  cega

/-- The stored value of the node `4786`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4786 : ℕ :=
  consChunk 288 0x7fffffffffff930b94a14fb57ffffffffffef307d6d70a5c800000000000be3f5242e178 <|
  consChunk 288 0x7fffffffffffce354578cd77800000000000582bade1404a80000000000045d777d14ba0 <|
  consChunk 288 0x8000000000002b3f0a1894977fffffffffffe9fb37a8e44580000000000022836a4c31de <|
  consChunk 288 0x7ffffffffffff45443e1cde2800000000000129118c0c6397fffffffffffec7a72a4080a <|
  consChunk 288 0x80000000000007fabc4c183980000000000009eac8497ec27fffffffffffebfa72d3726f <|
  consChunk 288 0x800000000000050e72514c887ffffffffffff3018b0d21457ffffffffffffbbb625666ce <|
  consChunk 288 0x800000000000023cd3829ecf7ffffffffffff50fb6fbba90800000000000054146c9bd72 <|
  consChunk 288 0x8000000000000839080e6d1b80000000000004d52f75abc780000000000005e583909988 <|
  consChunk 288 0x80000009e26d59c86d1790da800000054128fafe4ec193b1800000000000011508f6c54b <|
  consChunk 288 0x80000001500b2f3336b9a02480000001853a549d98b45a4d80000003d1c5efa635ea79a8 <|
  consChunk 288 0x800000000ff1e85bfeb565d9800000006042afb7a78c268f80000000c4aebc02dc329ef9 <|
  consChunk 288 0x800000001358e59bd922fb40800000002970a4561c469b45800000005287f0421f362401 <|
  consChunk 288 0x80000000072e4a7e034ef83d80000000116990ef937867238000000006efcefadd513595 <|
  consChunk 288 0x80000000083af98a0dcaf967800000000044c69a5e1beb0180000000089828376faf8047 <|
  consChunk 288 0x8000000004ef05dc1749dc72800000000415c4c01df2d6fd800000000139cea2d6a4c300 <|
  consChunk 288 0x80000000006e4f8bf3872cf88000000003335302bc068ca58000000000215a9d4ecfee1d <|
  consChunk 288 0x8000000000000219e40dcc5b800000000015166c4477adfb8000000002cc2be801b76631 <|
  0x80000000001913fe425c0ea48000000000192516439c296b80000000000000011884abe1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4786` pass. -/
theorem node4786_first : firstCheck 4786 node4786 = true := by
  cega

/-- The fields `13` to `24` of the node `4786` pass. -/
theorem node4786_second : fieldsCheck 13 12 4786 node4786 = true := by
  cega

/-- The stored value of the node `4787`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4787 : ℕ :=
  consChunk 288 0x7fffffffffff8f19682efabe7ffffffffffeeaea5b76b95e800000000000c3e85bd6a0ff <|
  consChunk 288 0x7fffffffffffcc9f3b1f13d28000000000005b10676bf861800000000000488c1acf32bb <|
  consChunk 288 0x8000000000002c92c05c60be7fffffffffffe945e8bef5be800000000000240ad2438a49 <|
  consChunk 288 0x7ffffffffffff3d9dcf049d280000000000013752346046d7fffffffffffebe03826e3b9 <|
  consChunk 288 0x800000000000083d742f94348000000000000a4aaf08a4517fffffffffffeb8655bf1572 <|
  consChunk 288 0x8000000000000568c84ec49f7ffffffffffff279e515c4087ffffffffffffba3b4f6d7ee <|
  consChunk 288 0x80000000000002777b4e61937ffffffffffff4d97ed999ac80000000000005724ac77e30 <|
  consChunk 288 0x8000000000000887bab7cf6280000000000004d6984985d580000000000006221c78d1b6 <|
  consChunk 288 0x8000000a05350beafdbe0424800000055140a5949a6477a48000000000000136c276be91 <|
  consChunk 288 0x800000015412441f3426cf428000000188492f86986cb77f80000003d80728fce05a420e <|
  consChunk 288 0x80000000103a1d9314032712800000006127f71d7b419f0680000000c5c124286d62f94e <|
  consChunk 288 0x8000000013a6d06c57cd62718000000029910dc3c70c3b018000000053638ab2e2bf87c9 <|
  consChunk 288 0x80000000073dbab5934f3cd7800000001187f1fd366bf8b1800000000708c55c41e62d33 <|
  consChunk 288 0x80000000085c1c8bc4b1a45a800000000046053c763740f3800000000898e2dc74d76811 <|
  consChunk 288 0x8000000004f48b4f3db482d680000000041a18786086e98580000000014392cd907974e7 <|
  consChunk 288 0x80000000006dc936b131658a800000000336b4c7d519f8e0800000000023c4449b2584ae <|
  consChunk 288 0x80000000000002290bb2748f800000000015d7b09f907c298000000002da4acfa46685f0 <|
  0x80000000001944533995fc768000000000195445c486649880000000000000011de04dd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4787` pass. -/
theorem node4787_first : firstCheck 4787 node4787 = true := by
  cega

/-- The fields `13` to `24` of the node `4787` pass. -/
theorem node4787_second : fieldsCheck 13 12 4787 node4787 = true := by
  cega

/-- The stored value of the node `4788`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4788 : ℕ :=
  consChunk 288 0x7fffffffffff8b125effdae17ffffffffffee2a48a628780800000000000c9b297dfd2c1 <|
  consChunk 288 0x7fffffffffffcb01a9304a178000000000005e03a7fdf2788000000000004b4faea3916e <|
  consChunk 288 0x8000000000002deb6e6a27377fffffffffffe88de55ff62b800000000000259c913fe28a <|
  consChunk 288 0x7ffffffffffff35ddd39e385800000000000145fc179b9487fffffffffffeb4237bb9d17 <|
  consChunk 288 0x8000000000000882fedea3338000000000000aac9fac167a7fffffffffffeb126fb41f99 <|
  consChunk 288 0x80000000000005c51924ec007ffffffffffff1ee970710597ffffffffffffb8ce4bd2831 <|
  consChunk 288 0x80000000000002b3693e51577ffffffffffff4a4ca60948680000000000005a498b9919d <|
  consChunk 288 0x80000000000008d72d15801980000000000004d5ac5882048000000000000661ce076bf4 <|
  consChunk 288 0x8000000a28513ed8c24bb692800000056198397ebc3759d38000000000000158096369d7 <|
  consChunk 288 0x8000000158238bca8d0099e0800000018b6509efb6f4151880000003de5afddaa0c71ae2 <|
  consChunk 288 0x800000001082dcd89eaffce280000000621391c0f23fc3e780000000c6d4e1e9c3157d08 <|
  consChunk 288 0x8000000013f77d02be72f34a8000000029b217e439b0154480000000543ef652609d6be9 <|
  consChunk 288 0x80000000074d605364ab573e8000000011a51268a5194b77800000000721deabbd012618 <|
  consChunk 288 0x80000000087e38db97c10e9f80000000004729df6c66694b80000000089a0061af18788d <|
  consChunk 288 0x8000000004f9492129eed4ce80000000041e715052ab82b080000000014dbb11ed74e594 <|
  consChunk 288 0x80000000006d0719873f636b80000000033a8d7e8614aadb800000000026651539e1db1b <|
  consChunk 288 0x80000000000002389e258635800000000016ae663b31638c8000000002e86f4b1865e5c3 <|
  0x800000000019752cfea9d76c80000000001983ecc8000e48800000000000000123492035

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4788` pass. -/
theorem node4788_first : firstCheck 4788 node4788 = true := by
  cega

/-- The fields `13` to `24` of the node `4788` pass. -/
theorem node4788_second : fieldsCheck 13 12 4788 node4788 = true := by
  cega

/-- The stored value of the node `4789`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4789 : ℕ :=
  consChunk 288 0x7fffffffffff86f6ef321d407ffffffffffeda372dc6a0d7800000000000cf9dbe999abb <|
  consChunk 288 0x7fffffffffffc95ccb0d033a80000000000061051e3b153f8000000000004e21ea213bd9 <|
  consChunk 288 0x8000000000002f48d504c46d7fffffffffffe7d35105ac268000000000002738934e71da <|
  consChunk 288 0x7ffffffffffff2e06b70a3388000000000001550e686ab127fffffffffffeaa0770843bf <|
  consChunk 288 0x80000000000008cb7325a3548000000000000b108ec783037fffffffffffea9ee762bfec <|
  consChunk 288 0x8000000000000623443096e67ffffffffffff15faf336b9d7ffffffffffffb77019035d1 <|
  consChunk 288 0x80000000000002f087b403707ffffffffffff471b580149c80000000000005d82e8acb1e <|
  consChunk 288 0x8000000000000927371f686480000000000004d25c4cedde80000000000006a4b1baa6c5 <|
  consChunk 288 0x8000000a4bb9b960be96a44e80000005722d2ddf27d6a7808000000000000178b7eca2a3 <|
  consChunk 288 0x800000015c3dfb934b07aebc800000018e8d1fdca962f16a80000003e4bfb978a0f320a8 <|
  consChunk 288 0x8000000010cc0bc93490f08080000000630560bf638e30b180000000c7e9a0c5a860824a <|
  consChunk 288 0x80000000144ae39fc4c982bd8000000029d3c15f108993a0800000005519e12b570b3518 <|
  consChunk 288 0x80000000075d370501fe08988000000011c0e4a7752e409a80000000073b0c512676d423 <|
  consChunk 288 0x8000000008a147cccd04b4c6800000000048336dc735719f80000000089b865324eeccc0 <|
  consChunk 288 0x8000000004fd3d6ef6bf99df800000000422cebd421e4cf2800000000158417f624e05dd <|
  consChunk 288 0x80000000006c0b57a544bdfe80000000033ee29d22abcf368000000000293b7eb77adc2f <|
  consChunk 288 0x80000000000002489dce789180000000001797dbaba2f3878000000002f68dbebba4df07 <|
  0x800000000019a68b09e98fba800000000019b40a65b03be7800000000000000128bebfcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4789` pass. -/
theorem node4789_first : firstCheck 4789 node4789 = true := by
  cega

/-- The fields `13` to `24` of the node `4789` pass. -/
theorem node4789_second : fieldsCheck 13 12 4789 node4789 = true := by
  cega

/-- The stored value of the node `4790`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4790 : ℕ :=
  consChunk 288 0x7fffffffffff82c79c4a2a677ffffffffffed1a32a306bfc800000000000d5a976c5649a <|
  consChunk 288 0x7fffffffffffc7b0e13d926a80000000000064146f92468e80000000000051027b191a4a <|
  consChunk 288 0x80000000000030aab0b6fd317fffffffffffe71651bf32d780000000000028debf976efc <|
  consChunk 288 0x7ffffffffffff261b09038b5800000000000164882077e8a7fffffffffffe9fafce582ad <|
  consChunk 288 0x8000000000000916e7e0129d8000000000000b766f6b7bc07fffffffffffea2be3dc123e <|
  consChunk 288 0x8000000000000683263ba9147ffffffffffff0cd3eaf865d7ffffffffffffb621b4d0055 <|
  consChunk 288 0x800000000000032ebf24165a7ffffffffffff4405af3aaf5800000000000060d0968b5c3 <|
  consChunk 288 0x8000000000000977aec2c24e80000000000004cc9a69a5df80000000000006eae010b9ab <|
  consChunk 288 0x8000000a6f65a50eaaa285a48000000582fcac5bf7c814328000000000000198a74957fb <|
  consChunk 288 0x8000000160607510fc6142f78000000191c09a62e004be6380000003eb33833182a666bb <|
  consChunk 288 0x8000000011158ea6687770388000000063fd3e89bd381f5480000000c8ff06db94a77b59 <|
  consChunk 288 0x8000000014a0f9af57b2a0b48000000029f608187f91ef618000000055f3f5ed4bf73a48 <|
  consChunk 288 0x80000000076d3a18518249c48000000011db5bf34a522f728000000007543ef5cd3750c9 <|
  consChunk 288 0x8000000008c5416d0588b86b80000000004920f009be7f5a80000000089d7a1df4acb5f3 <|
  consChunk 288 0x800000000500673cb9fd72d780000000042730234eb643cd8000000001631f45b1e6c84e <|
  consChunk 288 0x80000000006ad875f3a85b4e800000000343b98450be3b1d80000000002c458c280ac962 <|
  consChunk 288 0x80000000000002590d1a1af680000000001891340f4c27c18000000003049a28f0bb9519 <|
  0x800000000019d86c9fb7a6a4800000000019e49d7f81447480000000000000012e740339

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4790` pass. -/
theorem node4790_first : firstCheck 4790 node4790 = true := by
  cega

/-- The fields `13` to `24` of the node `4790` pass. -/
theorem node4790_second : fieldsCheck 13 12 4790 node4790 = true := by
  cega

/-- The stored value of the node `4791`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4791 : ℕ :=
  consChunk 288 0x7fffffffffff7e84f56bf16f7ffffffffffec8e97d320ff2800000000000dbd556fc1639 <|
  consChunk 288 0x7fffffffffffc5fe2fe7a3c5800000000000673139ba94d880000000000053f107fc23eb <|
  consChunk 288 0x8000000000003210bb23858a7fffffffffffe6570fbaa5518000000000002a8ef9a059c6 <|
  consChunk 288 0x7ffffffffffff1e1d740f46a800000000000174680d2cd057fffffffffffe951d03a3e1f <|
  consChunk 288 0x80000000000009657491364c8000000000000bde331638c07fffffffffffe9b98ba55f04 <|
  consChunk 288 0x80000000000006e49a02ac577ffffffffffff037590a114b7ffffffffffffb4e4206e63c <|
  consChunk 288 0x800000000000036df5d000677ffffffffffff410d39db05c800000000000064325b8eda0 <|
  consChunk 288 0x80000000000009c8681c02af80000000000004c45a67c70a80000000000007347098b258 <|
  consChunk 288 0x8000000a934b9831d931d4b680000005940396501662d27580000000000001b7b01548fc <|
  consChunk 288 0x800000016489c8ec871cd6bb8000000194fe924f998c8e2080000003f1b46368ab71206a <|
  consChunk 288 0x80000000115f4896f403bc2d8000000064faffa82f1b11db80000000ca14b698494ea284 <|
  consChunk 288 0x8000000014f9b2002d0fbe33800000002a18e99330063b238000000056ccdd21bd3c09d9 <|
  consChunk 288 0x80000000077d647db1fcfb3b8000000011f46ca3b816cbe080000000076d66b08e7c7de6 <|
  consChunk 288 0x8000000008ea1c926174a871800000000049f188391bf15f80000000089fe122944b063a <|
  consChunk 288 0x800000000502c68f129199d880000000042b94d7ff81294580000000016e4cc59b1a5211 <|
  consChunk 288 0x8000000000697150325949e5800000000349177f02957def80000000002f80e040cb08ab <|
  consChunk 288 0x8000000000000269ee7a43b880000000001997726ac7c875800000000312883acad4c270 <|
  0x80000000001a0ad0cde849bf80000000001a15a4bf021caf80000000000000013442197d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4791` pass. -/
theorem node4791_first : firstCheck 4791 node4791 = true := by
  cega

/-- The fields `13` to `24` of the node `4791` pass. -/
theorem node4791_second : fieldsCheck 13 12 4791 node4791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
