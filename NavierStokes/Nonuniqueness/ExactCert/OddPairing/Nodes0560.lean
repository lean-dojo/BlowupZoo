/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0548
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4480` to `4487` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4480` to `4487`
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

* `node4480` to `node4487`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4480_first`, `_second` to `node4487_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4480`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4480 : ℕ :=
  consChunk 288 0x800000000000028d9cc5e86880000000000003aad4bf2c4c7ffffffffffffb968ef7750e <|
  consChunk 288 0x800000000000016a29fb55e17ffffffffffffe5d764df3807ffffffffffffe25d36add41 <|
  consChunk 288 0x7fffffffffffff540c544a1c800000000000004f7f6661617fffffffffffff0a227772ac <|
  consChunk 288 0x8000000000000043c15250a77fffffffffffff821d4cf06d800000000000008a398134fb <|
  consChunk 288 0x7fffffffffffffb855d8f41f7fffffffffffffc7eab5a169800000000000006506987b32 <|
  consChunk 288 0x7ffffffffffffff543d73492800000000000003e8df81974800000000000000c1b42c35d <|
  consChunk 288 0x7ffffffffffffff96a88c1088000000000000028397f47c07fffffffffffffcbf124e81e <|
  consChunk 288 0x7fffffffffffffdb32256d538000000000000008dd6b4f227fffffffffffffcd78bde6c0 <|
  consChunk 288 0x80000004245423fbf27fc11f8000000503338e7ed149131e7ffffffffffffffc0724ea6f <|
  consChunk 288 0x80000000a5832279d7004c43800000012dc8a5231a237a638000000275f471d16b2f8b59 <|
  consChunk 288 0x8000000007a6c20e802cb773800000004433ff882d116731800000006d5cada2f06638b9 <|
  consChunk 288 0x800000000d163dcb5cf82d11800000001a0bd69763b0beb6800000002f4efa67fe56f74d <|
  consChunk 288 0x8000000004bb47eb57db77e38000000007a181201163016b80000000038fbc72a7b54754 <|
  consChunk 288 0x80000000049825bc45f7f5e980000000002e4bf04d17a8cf8000000006550e1cfde71db1 <|
  consChunk 288 0x80000000025372c7643cc7708000000001fed226dfc9a0188000000001371d2ee7bb52e0 <|
  consChunk 288 0x80000000004137a9ff68cda98000000002f27f1f05ed366c8000000000557415cb380910 <|
  consChunk 288 0x8000000000000000cf5fb52180000000001383fd3d47fb0f80000000016a39b58dd4660e <|
  0x80000000000a3f6169ff873380000000000a3eb845d64d98800000000000000005d6e852

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4480` pass. -/
theorem node4480_first : firstCheck 4480 node4480 = true := by
  cega

/-- The fields `13` to `24` of the node `4480` pass. -/
theorem node4480_second : fieldsCheck 13 12 4480 node4480 = true := by
  cega

/-- The stored value of the node `4481`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4481 : ℕ :=
  consChunk 288 0x800000000000027fdc164c8e800000000000039b51b886c77ffffffffffffba47d2beb5f <|
  consChunk 288 0x800000000000016501de211f7ffffffffffffe6371d47da47ffffffffffffe2ee7de3a0f <|
  consChunk 288 0x7fffffffffffff5801590ada800000000000004dd8eb93617fffffffffffff0f00d9a4af <|
  consChunk 288 0x8000000000000042f0c5eee57fffffffffffff836cf383a48000000000000087fa0cc048 <|
  consChunk 288 0x7fffffffffffffba2e9e3dee7fffffffffffffc90ca50b63800000000000006375334abb <|
  consChunk 288 0x7ffffffffffffff5f3151260800000000000003d559daf55800000000000000c5661b680 <|
  consChunk 288 0x7ffffffffffffffa1d2cdf8c8000000000000027de983d127fffffffffffffcca4840fb1 <|
  consChunk 288 0x7fffffffffffffdbf83eab0c8000000000000009416ed87e7fffffffffffffce2185c995 <|
  consChunk 288 0x800000041f2a9305b6460e1a80000004fd70e06c77679c6f7ffffffffffffffc484d9d42 <|
  consChunk 288 0x80000000a4be7c1f247ca8fb800000012c767de44d90ab938000000272f95b20083ccbaf <|
  consChunk 288 0x80000000079eadadb30dea588000000043f1d5ac3e9a9a06800000006ce0a57d145fa8e1 <|
  consChunk 288 0x800000000d044b6089960b8c8000000019e7b8a14b0087aa800000002f1b819d021e45ee <|
  consChunk 288 0x8000000004b4fa93e3d0c42f800000000799582346ff3b1f80000000038b6a554fdad215 <|
  consChunk 288 0x8000000004945bb78428c4ef80000000002e5220655d328180000000065064b10998ebf8 <|
  consChunk 288 0x80000000024f8bc293e6e6968000000001fde5fea76a3ce9800000000135d0c9feebde8f <|
  consChunk 288 0x800000000040dba4be0e97548000000002ee73da8cc282d7800000000056182d2176613f <|
  consChunk 288 0x8000000000000000d32301cd800000000012db92b70eef0a80000000016713f8969b4ac6 <|
  0x80000000000a4009eb61352980000000000a3f57c0022f3c800000000000000005e70dae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4481` pass. -/
theorem node4481_first : firstCheck 4481 node4481 = true := by
  cega

/-- The fields `13` to `24` of the node `4481` pass. -/
theorem node4481_second : fieldsCheck 13 12 4481 node4481 = true := by
  cega

/-- The stored value of the node `4482`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4482 : ℕ :=
  consChunk 288 0x8000000000000271ebbd8d93800000000000038b8785c7fa7ffffffffffffbb2b8c72009 <|
  consChunk 288 0x800000000000015fc3f3699f7ffffffffffffe697fb830997ffffffffffffe3814e405da <|
  consChunk 288 0x7fffffffffffff5c00214830800000000000004c2c91ac2a7fffffffffffff13f26e11f5 <|
  consChunk 288 0x80000000000000421b33d6427fffffffffffff84c28ffd008000000000000085b7424f99 <|
  consChunk 288 0x7fffffffffffffbc0e3f6be67fffffffffffffca31ca4ee68000000000000061d9605b13 <|
  consChunk 288 0x7ffffffffffffff69f6e51f1800000000000003c1bc60c30800000000000000c92405b78 <|
  consChunk 288 0x7ffffffffffffffad249c9a5800000000000002785b03d107fffffffffffffcd5bfbce76 <|
  consChunk 288 0x7fffffffffffffdcc36d26f08000000000000009a16f97db7fffffffffffffcecf709d3a <|
  consChunk 288 0x800000041a07a214f20ea31780000004f7af38ee8f9cf4f87ffffffffffffffc8efd0a76 <|
  consChunk 288 0x80000000a3fbf09237a11b92800000012b290459a3f434e5800000027006efcc45c16cf4 <|
  consChunk 288 0x800000000796b08136c32bfb8000000043b0878f4ddc751d800000006c65cd57505311b2 <|
  consChunk 288 0x800000000cf28d1691f121758000000019c3f6646e4b0ddd800000002ee88b75c172600c <|
  consChunk 288 0x8000000004aebea8da5316c68000000007914bc2d4a6b0ca800000000387273a2a36157d <|
  consChunk 288 0x8000000004909ce1fbf2a03a80000000002e592e3fe0ff1880000000064be3c5992a0aaf <|
  consChunk 288 0x80000000024ba9ba83140c908000000001fcfde68e882e9080000000013476097ab66700 <|
  consChunk 288 0x80000000004073c2174724d58000000002ea6d08b039551d800000000056bdbbef747b3b <|
  consChunk 288 0x8000000000000000d6f8fc68800000000012379f6c0011da800000000163ff66e142dc66 <|
  0x80000000000a4096af5d444a80000000000a3fdb5f1c1f11800000000000000005f75091

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4482` pass. -/
theorem node4482_first : firstCheck 4482 node4482 = true := by
  cega

/-- The fields `13` to `24` of the node `4482` pass. -/
theorem node4482_second : fieldsCheck 13 12 4482 node4482 = true := by
  cega

/-- The stored value of the node `4483`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4483 : ℕ :=
  consChunk 288 0x8000000000000263cbc06bf5800000000000037b75e6ff927ffffffffffffbc1423601de <|
  consChunk 288 0x800000000000015a70022ff67ffffffffffffe6fa0183b6b7ffffffffffffe415a7075b8 <|
  consChunk 288 0x7fffffffffffff6008987d03800000000000004a7a58137f7fffffffffffff18f74787f3 <|
  consChunk 288 0x8000000000000041407681857fffffffffffff861e5969b080000000000000837116ff0f <|
  consChunk 288 0x7fffffffffffffbdf4a3d1d07fffffffffffffcb5a246b93800000000000006032fd710c <|
  consChunk 288 0x7ffffffffffffff748bfee65800000000000003ae087f1ac800000000000000ccec7d222 <|
  consChunk 288 0x7ffffffffffffffb89b273be80000000000000272ea643a67fffffffffffffce17980f12 <|
  consChunk 288 0x7fffffffffffffdd93a964b98000000000000009fd3575fa7fffffffffffffcf82b7f265 <|
  consChunk 288 0x8000000414eaf7e9a7dcf05d80000004f1ee3d0596f9b1697ffffffffffffffcdb283c19 <|
  consChunk 288 0x80000000a33b5e405e2bed2e8000000129e002d8b37af6db800000026d1ce17fdab1a12a <|
  consChunk 288 0x80000000078ec88ec415654f800000004370052f673568be800000006bec0ebe97942730 <|
  consChunk 288 0x800000000ce0fdd46a12573f8000000019a086f55a450243800000002eb609899cb16900 <|
  consChunk 288 0x8000000004a8941b0b2f885c8000000007895a27da87dcab800000000382f1d445e35b86 <|
  consChunk 288 0x80000000048ce757c49876b480000000002e60d7b37fe0a280000000064788ae48fcdfef <|
  consChunk 288 0x800000000247cc76a9443dea8000000001fc19c0310755d38000000001330bd5e9c16a20 <|
  consChunk 288 0x800000000040002976628fc18000000002e669d65a030b2580000000005764af83ba752c <|
  consChunk 288 0x8000000000000000dae1fa6f80000000001198e1c80aba05800000000160fc6a82d4b403 <|
  0x80000000000a41079d7c4b8380000000000a40430a5d2baf80000000000000000607b12a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4483` pass. -/
theorem node4483_first : firstCheck 4483 node4483 = true := by
  cega

/-- The fields `13` to `24` of the node `4483` pass. -/
theorem node4483_second : fieldsCheck 13 12 4483 node4483 = true := by
  cega

/-- The stored value of the node `4484`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4484 : ℕ :=
  consChunk 288 0x80000000000002557c2fcfe0800000000000036b1ca82c267ffffffffffffbd019db0954 <|
  consChunk 288 0x800000000000015505db556d7ffffffffffffe75d30a3e317ffffffffffffe4ab86d3a54 <|
  consChunk 288 0x7fffffffffffff641aa102f28000000000000048c241c1187fffffffffffff1e0f6ed431 <|
  consChunk 288 0x8000000000000040606cac027fffffffffffff87808127aa80000000000000812786a263 <|
  consChunk 288 0x7fffffffffffffbfe1ac32a47fffffffffffffcc85b37ea8800000000000005e81ef75e5 <|
  consChunk 288 0x7ffffffffffffff7eee405998000000000000039a3fc2bb9800000000000000d0bddd7d4 <|
  consChunk 288 0x7ffffffffffffffc433b1dcb8000000000000026d959b40d7fffffffffffffced7658fba <|
  consChunk 288 0x7fffffffffffffde68e8e826800000000000000a548c3fa77fffffffffffffd03b940b95 <|
  consChunk 288 0x800000040fd44e31a020420380000004ec2da6fe459ba3ad7ffffffffffffffd2cbee242 <|
  consChunk 288 0x80000000a27ca70f3e74d81c80000001289b492a5f8302e4800000026a3aed689c784136 <|
  consChunk 288 0x800000000786f42a53e7810c800000004330411149213a31800000006b7356687c4194a1 <|
  consChunk 288 0x800000000ccf993f69429dc580000000197d62bece3b924d800000002e83ef8f41af8c03 <|
  consChunk 288 0x8000000004a27ace2155c02080000000078181f377afc1a980000000037ec90eadd30c68 <|
  consChunk 288 0x8000000004893952bd9d1d6a80000000002e68de8ad38b0680000000064351059b77b3f2 <|
  consChunk 288 0x800000000243f3e7c3496e548000000001fb39660149ebb48000000001319152d36619e0 <|
  consChunk 288 0x80000000003f81002766f4f68000000002e2698e6e195b238000000000580ce20502d220 <|
  consChunk 288 0x8000000000000000dede52e8800000000011000e07ff67b580000000015e0b719356ed2c <|
  0x80000000000a415c94f6f19b80000000000a408ea0ad4a32800000000000000006182fac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4484` pass. -/
theorem node4484_first : firstCheck 4484 node4484 = true := by
  cega

/-- The fields `13` to `24` of the node `4484` pass. -/
theorem node4484_second : fieldsCheck 13 12 4484 node4484 = true := by
  cega

/-- The stored value of the node `4485`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4485 : ℕ :=
  consChunk 288 0x8000000000000246fd3c1563800000000000035a7bb6464f7ffffffffffffbdf3ffa38b2 <|
  consChunk 288 0x800000000000014f85656e8d7ffffffffffffe7c188cabcf7ffffffffffffe542ea96c9b <|
  consChunk 288 0x7fffffffffffff68360c081f8000000000000047045875667fffffffffffff233ad94172 <|
  consChunk 288 0x800000000000003f7afc2bad7fffffffffffff88e92dff97800000000000007eda9a3c9e <|
  consChunk 288 0x7fffffffffffffc1d52f423d7fffffffffffffcdb47713dd800000000000005cc62667a2 <|
  consChunk 288 0x7ffffffffffffff891b05287800000000000003866409347800000000000000d4964d132 <|
  consChunk 288 0x7ffffffffffffffcfeb90db2800000000000002685acd3987fffffffffffffcf9b6feeb1 <|
  consChunk 288 0x7fffffffffffffdf431be39b800000000000000aa743b1787fffffffffffffd0fa39118a <|
  consChunk 288 0x800000040ac387068365505c80000004e66d5b1c87ee482d7ffffffffffffffd83ab5bd9 <|
  consChunk 288 0x80000000a1bfb69e27b8cafa80000001275ab68b98cbf18b800000026760ed404ee3c2a2 <|
  consChunk 288 0x80000000077f325ecbfe1c098000000042f133adc9c6b861800000006afb98d729d26a27 <|
  consChunk 288 0x800000000cbe5c8b4a0a04d580000000195a85273f693172800000002e52361970b731cc <|
  consChunk 288 0x80000000049c72a104466e9d800000000779c2c353dce54680000000037aac4c33f82326 <|
  consChunk 288 0x800000000485916ce688aaf980000000002e710c2508c85480000000063f3b27d4338a2e <|
  consChunk 288 0x800000000240205a51f7c0b28000000001fa5cb225fccb44800000000130060c50c24d87 <|
  consChunk 288 0x80000000003ef65e5379ba878000000002de6bbe1ef6f56b800000000058b60f04432288 <|
  consChunk 288 0x8000000000000000e2ee5e6b8000000000106dcafb1ed4ab80000000015b2cfbdb2b2d6b <|
  0x80000000000a41958351efa880000000000a40be0f3f563c80000000000000000628cc48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4485` pass. -/
theorem node4485_first : firstCheck 4485 node4485 = true := by
  cega

/-- The fields `13` to `24` of the node `4485` pass. -/
theorem node4485_second : fieldsCheck 13 12 4485 node4485 = true := by
  cega

/-- The stored value of the node `4486`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4486 : ℕ :=
  consChunk 288 0x80000000000002384f41cebc8000000000000349932d757b7ffffffffffffbeeb4ab808f <|
  consChunk 288 0x8000000000000149eea3d61a7ffffffffffffe82707e53d97ffffffffffffe5dbccf331f <|
  consChunk 288 0x7fffffffffffff6c5a95456c800000000000004540ae83aa7fffffffffffff2879632dbc <|
  consChunk 288 0x800000000000003e901337a47fffffffffffff8a5879d0c8800000000000007c8a6b3e84 <|
  consChunk 288 0x7fffffffffffffc3cef806a47fffffffffffffcee66c96a4800000000000005aff9f209f <|
  consChunk 288 0x7ffffffffffffff930f5f26080000000000000372779e7ba800000000000000d873c7f37 <|
  consChunk 288 0x7ffffffffffffffdbc01bd4c80000000000000263385fc447fffffffffffffd063bfe28e <|
  consChunk 288 0x7fffffffffffffe0222b6f15800000000000000af52eece07fffffffffffffd1bed52408 <|
  consChunk 288 0x8000000405b8b96b63399dad80000004e0ad72f8094526be7ffffffffffffffddfd33d25 <|
  consChunk 288 0x80000000a1048658fd26ce8980000001261e402fea5d479880000002648ee1e7f9d3c338 <|
  consChunk 288 0x800000000777832db177f0678000000042b2dd8b911a8a4c800000006a84d542e44484a1 <|
  consChunk 288 0x800000000cad46f175cd05c0800000001937ed88973e6e6b800000002e20dc3bb62bcbf3 <|
  consChunk 288 0x8000000004967b771a46eb838000000007721d7ff90940468000000003769b8de03ce93c <|
  consChunk 288 0x800000000481eecd91a449f080000000002e7933852af27280000000063b467fb8589ed1 <|
  consChunk 288 0x80000000023c52922c153ce88000000001f98385512228d080000000012e6a100de07dee <|
  consChunk 288 0x80000000003e6049dcf1d4e38000000002da704b119e07f28000000000595fcd60b07cbe <|
  consChunk 288 0x8000000000000000e712772c80000000000fe2b0e3ad2af980000000015861a43f16c9a1 <|
  0x80000000000a41b26148c9c580000000000a40d14e7d7f92800000000000000006398730

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4486` pass. -/
theorem node4486_first : firstCheck 4486 node4486 = true := by
  cega

/-- The fields `13` to `24` of the node `4486` pass. -/
theorem node4486_second : fieldsCheck 13 12 4486 node4486 = true := by
  cega

/-- The stored value of the node `4487`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4487 : ℕ :=
  consChunk 288 0x800000000000022972cd40c18000000000000338635d62107ffffffffffffbfe77d672ed <|
  consChunk 288 0x800000000000014441b77f227ffffffffffffe88da9ce39c7ffffffffffffe6762615824 <|
  consChunk 288 0x7fffffffffffff7087e35f648000000000000043775ecc257fffffffffffff2dcacfdfb5 <|
  consChunk 288 0x800000000000003d9fa7d9297fffffffffffff8bce724ac8800000000000007a3722db65 <|
  consChunk 288 0x7fffffffffffffc5cec6717e7fffffffffffffd01b8e3a9380000000000000592e6299b3 <|
  consChunk 288 0x7ffffffffffffff9cc8283b98000000000000035e7d416ce800000000000000dc54338c7 <|
  consChunk 288 0x7ffffffffffffffe7ae9ae7d8000000000000025e2cf46947fffffffffffffd1305a0121 <|
  consChunk 288 0x7fffffffffffffe105f8a8b2800000000000000b3e237d0e7fffffffffffffd2898faa80 <|
  consChunk 288 0x8000000400b432280a2233ce80000004daee3d24d7f727407ffffffffffffffe411835a8 <|
  consChunk 288 0x80000000a04b1e823795e8588000000124e5f2e95d882ba18000000261c4f55cafc74f6a <|
  consChunk 288 0x80000000076fe7985de3ee6a80000000427547929d7fd4a5800000006a0f162b16c86017 <|
  consChunk 288 0x800000000c9c59b76ce3b1c08000000019159f478a47a6e4800000002defe7bee35ba462 <|
  consChunk 288 0x800000000490954067f7f83280000000076a9463fcf95c3d8000000003729778111e216f <|
  consChunk 288 0x80000000047e5137dcff31c580000000002e81313bfad24f80000000063773948ada2bcc <|
  consChunk 288 0x8000000002388bc96f8b7d6e8000000001f8adcc1a5d07d680000000012cbdec79ade32b <|
  consChunk 288 0x80000000003dbeb8379732608000000002d67777034a8c3580000000005a09900b12638d <|
  consChunk 288 0x8000000000000000eb4af90880000000000f5f4a42a4c31e800000000155aa23ad93bbca <|
  0x80000000000a41b348d8cb4280000000000a40c878119e828000000000000000064a6097

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4487` pass. -/
theorem node4487_first : firstCheck 4487 node4487 = true := by
  cega

/-- The fields `13` to `24` of the node `4487` pass. -/
theorem node4487_second : fieldsCheck 13 12 4487 node4487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
