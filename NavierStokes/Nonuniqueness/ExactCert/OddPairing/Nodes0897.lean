/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0885
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7176` to `7183` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7176` to `7183`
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

* `node7176` to `node7183`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7176_first`, `_second` to `node7183_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7176`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7176 : ℕ :=
  consChunk 288 0x8000000000094a8d278f442480000000000e24ab3380d29d7ffffffffff809a57340931c <|
  consChunk 288 0x800000000004096ae3e676267ffffffffffa9dd2134efbd47ffffffffffa42f5e4a5770b <|
  consChunk 288 0x7ffffffffffd6030c4aba5f38000000000016616a371102f7ffffffffffd22feeba657dc <|
  consChunk 288 0x800000000000e13fd7df57637ffffffffffe8ef128080de7800000000001c35a6e072e1f <|
  consChunk 288 0x7fffffffffff24ee78a1adab7fffffffffff34732aebc553800000000001021faab61d9f <|
  consChunk 288 0x7fffffffffffa4f7e7aebbbf800000000000f653aa01a3fb8000000000000922f308fbf5 <|
  consChunk 288 0x7fffffffffffe2297dcd993b8000000000007acde5071bac7fffffffffff77e7c98e5efb <|
  consChunk 288 0x7fffffffffff94ac42a99fd17fffffffffffec3e06fc155d7fffffffffff59424ee2136d <|
  consChunk 288 0x80000040e519688c280b314080000016ff84bed55dc530388000000000000b3cf23d039f <|
  consChunk 288 0x8000000979ac4329dc3f85868000000a992ca1bbf8cf53ba8000001c8f7d5661e4493e98 <|
  consChunk 288 0x80000000990150544aeebb6480000002b056a87c62282e798000000556177bd23f2940e6 <|
  consChunk 288 0x80000000aef7be4de6a397a18000000104b308f7bf4095468000000241523a06c5ff0e1d <|
  consChunk 288 0x80000000345ad610064c5a918000000058ed885777195f1c800000003e6beee9ce4dabe6 <|
  consChunk 288 0x800000004b71586ee26ec4a48000000000489b21304aa689800000003d41ecb896c770e0 <|
  consChunk 288 0x800000001404c72e2abb410480000000185760f3caba3ac5800000000b3fd4c6b4e8f24a <|
  consChunk 288 0x80000000007d4e51d775f398800000002254dde658cec3118000000001597e5e912db3d2 <|
  consChunk 288 0x8000000000001305b416eaa680000000003842d8f398b94b80000000101bce5d42ddf12e <|
  0x800000000043ebe12f49a490800000000045c778f225a51d8000000000000003e627076d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7176` pass. -/
theorem node7176_first : firstCheck 7176 node7176 = true := by
  cega

/-- The fields `13` to `24` of the node `7176` pass. -/
theorem node7176_second : fieldsCheck 13 12 7176 node7176 = true := by
  cega

/-- The stored value of the node `7177`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7177 : ℕ :=
  consChunk 288 0x800000000008fbba8d9b65bd80000000000d9619538480687ffffffffff868b6c505ed49 <|
  consChunk 288 0x800000000003e881902f896d7ffffffffffad148555b6a987ffffffffffa763b16d72a84 <|
  consChunk 288 0x7ffffffffffd7672fc94b2568000000000015a09a6b57d337ffffffffffd3fcc3b3a07d7 <|
  consChunk 288 0x800000000000dbb4e1e7d8bf7ffffffffffe9e31e13c4642800000000001b393c1bd07a3 <|
  consChunk 288 0x7fffffffffff2e85988e388b7fffffffffff3b18036ce00d800000000000fa2d2f95296c <|
  consChunk 288 0x7fffffffffffa7167c870a22800000000000edcb5ca318a680000000000008a18d4aeb98 <|
  consChunk 288 0x7fffffffffffe34a36346d2b80000000000076482e669f107fffffffffff7c0035f361a7 <|
  consChunk 288 0x7fffffffffff970e7ee752e57fffffffffffece5ed8509ea7fffffffffff6007a7e3d6cb <|
  consChunk 288 0x8000003dab143816ba7d8fb080000015c91178945c216afc8000000000000a8b557262d6 <|
  consChunk 288 0x8000000903f76c17011a01e68000000a19bb99349c273cb08000001b48e66c33c8cb5574 <|
  consChunk 288 0x80000000925177c2f4905032800000028d001a759d97ae89800000051ae4dbb8c8b69159 <|
  consChunk 288 0x80000000a5d668858eb3459580000000f8777abae3e2d0778000000227bcad1627a7887c <|
  consChunk 288 0x800000003204b067485e47fe80000000554697dbf3e24dad800000003c22281542e9237e <|
  consChunk 288 0x8000000047fa926f9367ce298000000000456a9e9dfb15c28000000039d1ed34c4c6c055 <|
  consChunk 288 0x800000001314093c9c27b7cb80000000174f4fb0e1c9e039800000000adf4ef623a5b3d4 <|
  consChunk 288 0x800000000079009eac2f0d178000000020888bed439c8dea80000000014b6602e47bb16a <|
  consChunk 288 0x80000000000012861f617c53800000000033efadb0ab7835800000000f99b8296e525533 <|
  0x800000000041cc044f73ae4d800000000043a303095627528000000000000003d25e95ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7177` pass. -/
theorem node7177_first : firstCheck 7177 node7177 = true := by
  cega

/-- The fields `13` to `24` of the node `7177` pass. -/
theorem node7177_second : fieldsCheck 13 12 7177 node7177 = true := by
  cega

/-- The stored value of the node `7178`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7178 : ℕ :=
  consChunk 288 0x800000000008ac8b3362dbe880000000000d07b1001169737ffffffffff8c711720dcb61 <|
  consChunk 288 0x800000000003c7609149c7ff7ffffffffffb04c5c48352837ffffffffffaa9a90daa0489 <|
  consChunk 288 0x7ffffffffffd8cd945ff8d498000000000014de3c4bb5ff57ffffffffffd5c881ab5feaa <|
  consChunk 288 0x800000000000d5fd0a07ba777ffffffffffead69fb19e524800000000001a3ccc802adcc <|
  consChunk 288 0x7fffffffffff38054f7baedc7fffffffffff41c9f6b672da800000000000f2327bc91b2c <|
  consChunk 288 0x7fffffffffffa94afbbb22ac800000000000e52f3a4ea94e80000000000008296d344c1f <|
  consChunk 288 0x7fffffffffffe46a38ddb10f80000000000071d4520abef47fffffffffff802330d449c8 <|
  consChunk 288 0x7fffffffffff997c69ffa55b7fffffffffffed86c34b0be67fffffffffff66d388f614e7 <|
  consChunk 288 0x8000003a8d6ff0d532f51490800000149fac658d0268a67080000000000009d8bcc1439f <|
  consChunk 288 0x8000000892011b5c30daba2a800000099e2147466df5c8188000001a0b4a6cc9cccb5564 <|
  consChunk 288 0x800000008bcc6243157cd637800000026ae825ff9700b15480000004e14102adcc1a83f8 <|
  consChunk 288 0x800000009d05e60a5997209d80000000eca1aed3559ea37a800000020ed369bd1a3a0b85 <|
  consChunk 288 0x800000002fbe598cdc653dc78000000051b989cbd20a21c48000000039ded58c10af7417 <|
  consChunk 288 0x80000000449a357840cdbf198000000000427c17dd4d7abe8000000036867d9a834d10a7 <|
  consChunk 288 0x80000000122dbbbcdf0b530a80000000164e0da361a2b9c8800000000a7ef5b2ab2fc2c7 <|
  consChunk 288 0x8000000000750f9efff21117800000001eca6b7dd86cc8f580000000013da8c7a7af063a <|
  consChunk 288 0x800000000000120ac2c2d4df80000000002fd7c358de0c6e800000000f19c442c0d5d700 <|
  0x80000000003fc88247504ad480000000004184f3d7af8ec08000000000000003bec1d621

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7178` pass. -/
theorem node7178_first : firstCheck 7178 node7178 = true := by
  cega

/-- The fields `13` to `24` of the node `7178` pass. -/
theorem node7178_second : fieldsCheck 13 12 7178 node7178 = true := by
  cega

/-- The stored value of the node `7179`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7179 : ℕ :=
  consChunk 288 0x8000000000085d36dbd6cc6780000000000c79cceb199b237ffffffffff92480964474ab <|
  consChunk 288 0x800000000003a62014703b287ffffffffffb3828bd9aff517ffffffffffadd1bf8f71fe9 <|
  consChunk 288 0x7ffffffffffda353bd39e4fa80000000000141ae146189c27ffffffffffd792050b1c3cc <|
  consChunk 288 0x800000000000d01e15a30ca67ffffffffffebc8fd21cec3e80000000000194101184b4ae <|
  consChunk 288 0x7fffffffffff4167eedd35f67fffffffffff488400b2f69b800000000000ea3499b17edb <|
  consChunk 288 0x7fffffffffffab9388c38ec8800000000000dc85d5a6eded80000000000007b9fe941814 <|
  consChunk 288 0x7fffffffffffe5897a52ec9f8000000000006d7425e79cb27fffffffffff844d6f43d36c <|
  consChunk 288 0x7fffffffffff9bf4c25c64337fffffffffffee203850761f7fffffffffff6da09245fd7f <|
  consChunk 288 0x800000378c628e3380073208800000138341f787ec9410f4800000000000092614f2c90b <|
  consChunk 288 0x8000000823d5772a49288f2880000009266d71b497db8f5e80000018d6dbecd44a79969c <|
  consChunk 288 0x8000000085739279c4a2d408800000024a10923dd1407cf380000004a935c2bdc1eb2e1c <|
  consChunk 288 0x8000000094871a3204f38bdb80000000e1326276d261b8dd80000001f69af9d77cb4ee1b <|
  consChunk 288 0x800000002d8841be48a162c4800000004e469432957e47828000000037a2ea6d1f841136 <|
  consChunk 288 0x8000000041511f4ecef1449080000000003fca4734072c5380000000335f74ec950fad8c <|
  consChunk 288 0x8000000011519c60ab4e483e800000001553caaacc6810fb800000000a1ef46d906f8b54 <|
  consChunk 288 0x80000000007176aca3d97112800000001d1af3e8bd9c1b8b800000000130458afe426551 <|
  consChunk 288 0x80000000000011937241076280000000002bfde86b5e6e56800000000e9bf3ebc9161175 <|
  0x80000000003dcb57a2b8287380000000003f84156a651ecf8000000000000003ab51f33b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7179` pass. -/
theorem node7179_first : firstCheck 7179 node7179 = true := by
  cega

/-- The fields `13` to `24` of the node `7179` pass. -/
theorem node7179_second : fieldsCheck 13 12 7179 node7179 = true := by
  cega

/-- The stored value of the node `7180`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7180 : ℕ :=
  consChunk 288 0x8000000000080df217626b2a80000000000becc2091bb8737ffffffffff980d333c308d2 <|
  consChunk 288 0x80000000000384d6ec2ae0147ffffffffffb6b51adf70b507ffffffffffb1072248c0a5f <|
  consChunk 288 0x7ffffffffffdb9d35f125fca8000000000013571348d472c7ffffffffffd9583d5f167dc <|
  consChunk 288 0x800000000000ca1d97d7a13f7ffffffffffecb9a5dddb7a980000000000184677d865289 <|
  consChunk 288 0x7fffffffffff4aa83b9b813c7fffffffffff4f4160e25169800000000000e238404adf26 <|
  consChunk 288 0x7fffffffffffadee4bd42b5b800000000000d3d5715601618000000000000752ab67d5e6 <|
  consChunk 288 0x7fffffffffffe6a7ec423ca18000000000006929422b13587fffffffffff887bd294aae9 <|
  consChunk 288 0x7fffffffffff9e7655ee13697fffffffffffeeb2149053e47fffffffffff7469a952af31 <|
  consChunk 288 0x80000034a80809492e17f6a08000001273b4c2be6d6bfa28800000000000087445c805d2 <|
  consChunk 288 0x80000007b97cf01915904df680000008b2abeba8e2fb370680000017abc3a04b19decfc8 <|
  consChunk 288 0x800000007f48548890c34d9f800000022a7a00861ae22ddf8000000472cb2b203b4ad2d5 <|
  consChunk 288 0x800000008c5a95b2da56b7c180000000d629f24c8a8950e780000001df172370ba041c00 <|
  consChunk 288 0x800000002b62c71488a26a5d800000004aedd7a32f0a6b8d80000000356f4a9e4b128cc6 <|
  consChunk 288 0x800000003e201104432454d780000000003d502e3c276d2480000000305c8906fc66d052 <|
  consChunk 288 0x80000000107f63db210cbb5f800000001460aead9e11938a8000000009bf763b573deff2 <|
  consChunk 288 0x80000000006e3129939f0155800000001b7a87ca9c0ec4198000000001233b9bc512afb2 <|
  consChunk 288 0x8000000000001120030b4e1b8000000000286436a9036136800000000e204850f6b47481 <|
  0x80000000003bd4c8c9f3c8ad80000000003d89d13202279e800000000000000398100617

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7180` pass. -/
theorem node7180_first : firstCheck 7180 node7180 = true := by
  cega

/-- The fields `13` to `24` of the node `7180` pass. -/
theorem node7180_second : fieldsCheck 13 12 7180 node7180 = true := by
  cega

/-- The stored value of the node `7181`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7181 : ℕ :=
  consChunk 288 0x800000000007beee46e0f54580000000000b60df9fb670107ffffffffff9dbdc213987e1 <|
  consChunk 288 0x800000000003639a916ef4747ffffffffffb9e230ef7c74a7ffffffffffb438bf5027de9 <|
  consChunk 288 0x7ffffffffffdd04a07fc07bd80000000000129354b8fd8d57ffffffffffdb1a2d19a6aa4 <|
  consChunk 288 0x800000000000c400ef9b99a67ffffffffffeda812f9acc6f80000000000174dc3c287ce7 <|
  consChunk 288 0x7fffffffffff53c16c14afd17fffffffffff55fd9a97de1e800000000000da41d5088a63 <|
  consChunk 288 0x7fffffffffffb0597270b038800000000000cb23ff3e3add80000000000006f2dcf0783f <|
  consChunk 288 0x7fffffffffffe7c57d1751af80000000000064f50446be827fffffffffff8cab688f3a1c <|
  consChunk 288 0x7fffffffffffa10000f43b937fffffffffffef3c36cd101a7fffffffffff7b29fa3d3ef1 <|
  consChunk 288 0x80000031e063bedc07b3f6108000001170de354cf2d4920480000000000007c4305cee23 <|
  consChunk 288 0x8000000752fc71ca5279dff48000000842e4c7c929d8310e800000168a20c2e4607256ec <|
  consChunk 288 0x80000000794bbfa7b686de96800000020c23ff6a060bffe4800000043e079c7960af1509 <|
  consChunk 288 0x8000000084809b140172c09c80000000cb886183ab18e92380000001c84af13e15cd357a <|
  consChunk 288 0x80000000294e3603d7104aa18000000047af6135a073f2b2800000003344caca86824817 <|
  consChunk 288 0x800000003b07af88e18eb2c680000000003b09142be96ee2800000002d7d517a841655a0 <|
  consChunk 288 0x800000000fb6c6e413ac5638800000001374d9d9882d25e2800000000960a5cb0919b3c1 <|
  consChunk 288 0x80000000006b3a841d4104688000000019e9757ac3a147b68000000001168aafeac6a884 <|
  consChunk 288 0x80000000000010b04b8b371c8000000000250c1228426fa0800000000da6c2bee14ca13a <|
  0x800000000039e511cb36bbbe80000000003b965338cf465b800000000000000384fd16ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7181` pass. -/
theorem node7181_first : firstCheck 7181 node7181 = true := by
  cega

/-- The fields `13` to `24` of the node `7181` pass. -/
theorem node7181_second : fieldsCheck 13 12 7181 node7181 = true := by
  cega

/-- The stored value of the node `7182`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7182 : ℕ :=
  consChunk 288 0x8000000000077059a32e324880000000000ad66f5a52bd407ffffffffffa3571f3ec1547 <|
  consChunk 288 0x800000000003427f27011e487ffffffffffbd0815eaefd427ffffffffffb764be1a6c34b <|
  consChunk 288 0x7ffffffffffde6aa719358908000000000011d02076b81807ffffffffffdcd6e93ab4b27 <|
  consChunk 288 0x800000000000bdcd4691fda17ffffffffffee93c6fb914218000000000016576d1e280bc <|
  consChunk 288 0x7fffffffffff5caf255dfe1f7fffffffffff5cb474e89714800000000000d2556e49af43 <|
  consChunk 288 0x7fffffffffffb2d32fbe9644800000000000c277203f09328000000000000699fc834311 <|
  consChunk 288 0x7fffffffffffe8e217d19f9680000000000060d89252ea8a7fffffffffff90d96b703b00 <|
  consChunk 288 0x7fffffffffffa390acbc9bdc7fffffffffffefbe936c3f717fffffffffff81dcf898915a <|
  consChunk 288 0x8000002f3561e23aa6a62a10800000107a8f53422c6fb1248000000000000716ad959748 <|
  consChunk 288 0x80000006f05596ac838d4b9180000007d71c8d54a2e802e68000001572098b4538ca3c78 <|
  consChunk 288 0x80000000737eb8197ec3538f80000001ef0d1e5f0e92d178800000040aefdf20c0d98b18 <|
  consChunk 288 0x800000007cf92367557e702d80000000c14d612eaeeecde680000001b238bc1292a39258 <|
  consChunk 288 0x80000000274ac9edced0ad1380000000448b2c926c78eae08000000031243094084497d0 <|
  consChunk 288 0x800000003808846cf248a42b800000000038f083fa25a74a800000002ac14a7518185da2 <|
  consChunk 288 0x800000000ef77733f77d0baf80000000129064eafeec86c9800000000902ad60b207f2f7 <|
  consChunk 288 0x8000000000688e381423d706800000001867f79e1e12380380000000010a32d967b5a38d <|
  consChunk 288 0x80000000000010442372c812800000000021f62c0a66f7a3800000000d2f64d47e484ad3 <|
  0x800000000037fc6b425eda33800000000039a9d51e85a15a8000000000000003721a1de8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7182` pass. -/
theorem node7182_first : firstCheck 7182 node7182 = true := by
  cega

/-- The fields `13` to `24` of the node `7182` pass. -/
theorem node7182_second : fieldsCheck 13 12 7182 node7182 = true := by
  cega

/-- The stored value of the node `7183`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7183 : ℕ :=
  consChunk 288 0x800000000007225f489d325580000000000a4db563e94a777ffffffffffa8d6ee5fb3949 <|
  consChunk 288 0x80000000000321977ea57c2a7ffffffffffc0253162bb1d77ffffffffffba8966c033537 <|
  consChunk 288 0x7ffffffffffdfce82edd5dea80000000000110de9ed4e51f7ffffffffffde8d98e234870 <|
  consChunk 288 0x800000000000b787906fdb837ffffffffffef7c4da77b210800000000001563f1bd755f1 <|
  consChunk 288 0x7fffffffffff656d77f895b07fffffffffff6361fa4e84fd800000000000ca76d634e78f <|
  consChunk 288 0x7fffffffffffb559bcae2b4f800000000000b9d4247519ea80000000000006477428a014 <|
  consChunk 288 0x7fffffffffffe9fda405abb28000000000005cd4dea5c38e7fffffffffff950341b48b35 <|
  consChunk 288 0x7fffffffffffa6274e65f2ac7ffffffffffff0393358815a7fffffffffff887e5fc805b7 <|
  consChunk 288 0x8000002ca6d8f3f85459dcb08000000f9091738a074dd208800000000000066c8ca774b7 <|
  consChunk 288 0x800000069186dca60ba45a84800000076f546d9997dd713a80000014638ba40270734b4c <|
  consChunk 288 0x800000006de1f14b8c84e60980000001d333010a7fa0ac2480000003d98739dd711be4d2 <|
  consChunk 288 0x8000000075c3e30af754ede480000000b778575b653b1c45800000019ce2348aa333ab26 <|
  consChunk 288 0x800000002558adc50e63cb8f80000000418125d82b68784c800000002f0e32d855b5b56b <|
  consChunk 288 0x800000003522febad6d82a73800000000037024a9ac269de800000002827d795f0c3751b <|
  consChunk 288 0x800000000e41246a212c02ab8000000011b3617b723fb0638000000008a5b6c87682f5ce <|
  consChunk 288 0x80000000006627ce3806cb168000000016f635d6657f5d0a8000000000fe347b89464551 <|
  consChunk 288 0x8000000000000fdb63c7ca9180000000001f22891a15068a800000000cba30ac5346139a <|
  0x8000000000361b0aab3058e7800000000037c48d654e43ed80000000000000035f680289

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7183` pass. -/
theorem node7183_first : firstCheck 7183 node7183 = true := by
  cega

/-- The fields `13` to `24` of the node `7183` pass. -/
theorem node7183_second : fieldsCheck 13 12 7183 node7183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
