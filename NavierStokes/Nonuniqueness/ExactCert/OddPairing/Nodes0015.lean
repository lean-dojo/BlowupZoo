/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0003
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `120` to `127` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `120` to `127`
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

* `node0120` to `node0127`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0120_first`, `_second` to `node0127_first`, `_second`: the two tests of a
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

/-- The stored value of the node `120`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0120 : ℕ :=
  consChunk 288 0x8000000000000021ef1355aa80000000000000270b47378f7fffffffffffffda54a7c644 <|
  consChunk 288 0x800000000000000f1f5b1cb97fffffffffffffeb543e4b347fffffffffffffe526730631 <|
  consChunk 288 0x7ffffffffffffffbb0857062800000000000000238dcd9217ffffffffffffff68be63725 <|
  consChunk 288 0x7ffffffffffffffe893b27b380000000000000033cbe6c3c80000000000000001b018cd6 <|
  consChunk 288 0x800000000000000666af1e928000000000000007fb6f38267ffffffffffffff98fb70e6b <|
  consChunk 288 0x80000000000000057059349b7ffffffffffffffa0be5af46800000000000000326d010e8 <|
  consChunk 288 0x7ffffffffffffffbbb22e3347ffffffffffffff87f9b3f327ffffffffffffffd8822491f <|
  consChunk 288 0x8000000000000000d07068ee7ffffffffffffff98a562504800000000000000366799aa7 <|
  consChunk 288 0x8000000001ab738a1b7a5fa480000000018efa19484aa715800000000000000589309116 <|
  consChunk 288 0x800000000079d652656cd2c58000000000cc5467c7d0ebcd8000000001492322cca5345f <|
  consChunk 288 0x800000000002b55ea5a6116280000000001fa985e5efd11c80000000004406828b94aaee <|
  consChunk 288 0x800000000012a373f1c7da9d80000000000f9bc05a15d04d800000000011321397aae590 <|
  consChunk 288 0x80000000001c0629474b992380000000001dee63cdf1254780000000000609dc03c1293b <|
  consChunk 288 0x8000000000183fa52441a891800000000003659bd1f8d5dd80000000001c0d45d310f7d2 <|
  consChunk 288 0x80000000001c53e3751974d78000000000033f6edafebbaa80000000000db78e8be85673 <|
  consChunk 288 0x80000000000cebc40b9cc11580000000000c62c5dc070230800000000005689e6401ca92 <|
  consChunk 288 0x80000000000000000e7a7ee88000000000092cbe0f7b0cc180000000000703d4f766a3e8 <|
  0x8000000000002fe9c8e9bfeb8000000000003081e024188580000000000000000117c817

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `120` pass. -/
theorem node0120_first : firstCheck 120 node0120 = true := by
  cega

/-- The fields `13` to `24` of the node `120` pass. -/
theorem node0120_second : fieldsCheck 13 12 120 node0120 = true := by
  cega

/-- The stored value of the node `121`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0121 : ℕ :=
  consChunk 288 0x80000000000000223bb2d5bb800000000000002778d897c27fffffffffffffd9e167ba93 <|
  consChunk 288 0x800000000000000f0599b6dc7fffffffffffffeb4f97d0157fffffffffffffe4ffcc26f7 <|
  consChunk 288 0x7ffffffffffffffbf609a2f980000000000000022319543e7ffffffffffffff6bcabbe9a <|
  consChunk 288 0x7ffffffffffffffe5cecc96a800000000000000382a98f557fffffffffffffffcda348dd <|
  consChunk 288 0x80000000000000068f5fd70a8000000000000007e73134a97ffffffffffffff951732c0b <|
  consChunk 288 0x800000000000000591e9f89c7ffffffffffffffa0c90b36c80000000000000035320e82a <|
  consChunk 288 0x7ffffffffffffffba824dbff7ffffffffffffff87d8e5c0e7ffffffffffffffd6427c5b7 <|
  consChunk 288 0x8000000000000000a3b469d87ffffffffffffff9892d5e0c8000000000000003454fe774 <|
  consChunk 288 0x8000000001afdd9d7f79e6e5800000000193e85403be7ecb80000000000000057a179d8c <|
  consChunk 288 0x800000000078a6421455c7da8000000000cc3513ad96fa7f80000000014b1802d12335d5 <|
  consChunk 288 0x800000000002a31889ffb4ef80000000001e9851ddfbc11480000000004289959be65672 <|
  consChunk 288 0x800000000013689a1d641a248000000000100103531ddf47800000000010de95eacf90a2 <|
  consChunk 288 0x80000000001bc23b16d6c6d380000000001eda81a2a7c1958000000000063c6b7ddb959e <|
  consChunk 288 0x8000000000181f46ac69404c800000000003a8d34423167880000000001c7bc7602e4180 <|
  consChunk 288 0x80000000001bdc17af522904800000000003790802aefc7980000000000ddab0b23734e6 <|
  consChunk 288 0x80000000000caff557ffce4480000000000bf41191e603f1800000000005801ef282c23f <|
  consChunk 288 0x80000000000000000ea8c51b800000000008d0319c35c224800000000006ff17519d63df <|
  0x8000000000003040ec356d3180000000000030d9eace1e0c8000000000000000011a01e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `121` pass. -/
theorem node0121_first : firstCheck 121 node0121 = true := by
  cega

/-- The fields `13` to `24` of the node `121` pass. -/
theorem node0121_second : fieldsCheck 13 12 121 node0121 = true := by
  cega

/-- The stored value of the node `122`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0122 : ℕ :=
  consChunk 288 0x800000000000002286d3cffb8000000000000027e562fd177fffffffffffffd96ed97dd3 <|
  consChunk 288 0x800000000000000ee9accfeb7fffffffffffffeb4d0174927fffffffffffffe4daf70f66 <|
  consChunk 288 0x7ffffffffffffffc3d23c2be80000000000000020cacdf8d7ffffffffffffff6ef66b865 <|
  consChunk 288 0x7ffffffffffffffe30ba20b78000000000000003c8b6f8547fffffffffffffff7f56de84 <|
  consChunk 288 0x8000000000000006b68f137f8000000000000007d242e7aa7ffffffffffffff91404f8f3 <|
  consChunk 288 0x8000000000000005b184418e7ffffffffffffffa0ecb82fb80000000000000037ed1d175 <|
  consChunk 288 0x7ffffffffffffffb97036f947ffffffffffffff87e4809ae7ffffffffffffffd40417653 <|
  consChunk 288 0x80000000000000007580ab227ffffffffffffff98a95b3fb8000000000000003220e87c2 <|
  consChunk 288 0x8000000001b43966ad09c239800000000198cfa48edbb81180000000000000056884f1ac <|
  consChunk 288 0x8000000000776999358b7c728000000000cc028acac46dd380000000014cf7c8dcb729e1 <|
  consChunk 288 0x8000000000029274ae8655b080000000001d8e461ed109f58000000000410a051e349db8 <|
  consChunk 288 0x800000000014359c15e4b192800000000010757b44bc126b8000000000109a44ff78ac9c <|
  consChunk 288 0x80000000001b809535b59a3780000000001fc4ba1dc43ff180000000000671a7237e8ca5 <|
  consChunk 288 0x800000000017f7818d67e71e800000000003ed65e8ba446380000000001ce1e5603a5fa2 <|
  consChunk 288 0x80000000001b57b6c0468cf0800000000003b4be04488f1580000000000df714b0d9d6db <|
  consChunk 288 0x80000000000c6d081d3499e480000000000b879b5f17e951800000000005942a3c8e5dcd <|
  consChunk 288 0x80000000000000000ed709ee8000000000087068570428a2800000000007034a4e3dd6d3 <|
  0x8000000000003095690c3d84800000000000312f4d0905668000000000000000011c3ad0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `122` pass. -/
theorem node0122_first : firstCheck 122 node0122 = true := by
  cega

/-- The fields `13` to `24` of the node `122` pass. -/
theorem node0122_second : fieldsCheck 13 12 122 node0122 = true := by
  cega

/-- The stored value of the node `123`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0123 : ℕ :=
  consChunk 288 0x8000000000000022d043e668800000000000002850b0dd4a7fffffffffffffd8fd30991e <|
  consChunk 288 0x800000000000000ecb7924377fffffffffffffeb4c9dd9437fffffffffffffe4b81d9c71 <|
  consChunk 288 0x7ffffffffffffffc85dcb1358000000000000001f59235fb7ffffffffffffff72428fd7a <|
  consChunk 288 0x7ffffffffffffffe04a8cdc980000000000000040ee140407fffffffffffffff301c024a <|
  consChunk 288 0x8000000000000006dc343afe8000000000000007bcac2f227ffffffffffffff8d7765866 <|
  consChunk 288 0x8000000000000005cf1da44c7ffffffffffffffa1294c3c78000000000000003a9d6bc01 <|
  consChunk 288 0x7ffffffffffffffb87c620af7ffffffffffffff881c8531b7ffffffffffffffd1c7b2fa4 <|
  consChunk 288 0x800000000000000045ecc03e7ffffffffffffff98e8ec2c98000000000000002fcc3f959 <|
  consChunk 288 0x8000000001b8859e033ea49d80000000019daed07947ce18800000000000000554814505 <|
  consChunk 288 0x80000000007620faefcf7f668000000000cbbcc0cb29b84e80000000014ec1a7398c1af9 <|
  consChunk 288 0x80000000000283a2255eea7880000000001c8cb3d9f3700e80000000003f8904ebb047db <|
  consChunk 288 0x8000000000150aa1bd217e32800000000010f9df6ca97738800000000010665c341d3849 <|
  consChunk 288 0x80000000001b414f2b647585800000000020acd9ba8c894f800000000006a98b8668da99 <|
  consChunk 288 0x800000000017c8ad26ef27dd800000000004330dda44db9980000000001d3f8ef19f589c <|
  consChunk 288 0x80000000001ac78dac762eae800000000003f277defd883b80000000000e0ca2a1e2a7f4 <|
  consChunk 288 0x80000000000c2372e78a4a2580000000000b1e49a3b9fbfc800000000005a4b4253fd4bb <|
  consChunk 288 0x80000000000000000f054be38000000000080e06ab33426e80000000000710de60070fdc <|
  0x80000000000030e6b635ed5180000000000031817d39d3558000000000000000011e72df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `123` pass. -/
theorem node0123_first : firstCheck 123 node0123 = true := by
  cega

/-- The fields `13` to `24` of the node `123` pass. -/
theorem node0123_second : fieldsCheck 13 12 123 node0123 = true := by
  cega

/-- The stored value of the node `124`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0124 : ℕ :=
  consChunk 288 0x800000000000002317f4c76d8000000000000028bab257617fffffffffffffd88c7c5be8 <|
  consChunk 288 0x800000000000000eaafcc28c7fffffffffffffeb4e73cbc57fffffffffffffe4974a8b30 <|
  consChunk 288 0x7ffffffffffffffcd029d5098000000000000001ddcba0767ffffffffffffff75aeecddf <|
  consChunk 288 0x7ffffffffffffffdd8c6485b800000000000000455162bf87ffffffffffffffee002f4b0 <|
  consChunk 288 0x8000000000000007003dec768000000000000007a673a4657ffffffffffffff89bdb9dd6 <|
  consChunk 288 0x8000000000000005eaa6879e7ffffffffffffffa17f0c12d8000000000000003d4211ee3 <|
  consChunk 288 0x7ffffffffffffffb7a759c2c7ffffffffffffff8881461007ffffffffffffffcf8df178f <|
  consChunk 288 0x8000000000000000150e1cca7ffffffffffffff995191e5c8000000000000002d57b30d9 <|
  consChunk 288 0x8000000001bcc2e5ec16ea528000000001a28668b4e8ea9780000000000000053e14d6df <|
  consChunk 288 0x800000000074cd6e1dd938b38000000000cb6489b0d7a09680000000015076541acb785f <|
  consChunk 288 0x80000000000276bdcd69f02680000000001b949822f7956780000000003e07c230f1da2a <|
  consChunk 288 0x800000000015e739713c55618000000000118e317e748a3b8000000000104378e1abfa19 <|
  consChunk 288 0x80000000001b04807e1b18198000000000219221aba714b4800000000006e3de3a72eb0e <|
  consChunk 288 0x80000000001792f406e3056c80000000000479789b2ea83f80000000001d944eee118660 <|
  consChunk 288 0x80000000001a2c4238101513800000000004321c153d5ba380000000000e1b1ee44749a6 <|
  consChunk 288 0x80000000000bd3a68953af5480000000000ab8f4268626e0800000000005b1af035cc443 <|
  consChunk 288 0x80000000000000000f338981800000000007a9ab44520baa8000000000072836e9b3778f <|
  0x8000000000003134f49b168d80000000000031d09878178380000000000000000120aa0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `124` pass. -/
theorem node0124_first : firstCheck 124 node0124 = true := by
  cega

/-- The fields `13` to `24` of the node `124` pass. -/
theorem node0124_second : fieldsCheck 13 12 124 node0124 = true := by
  cega

/-- The stored value of the node `125`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0125 : ℕ :=
  consChunk 288 0x80000000000000235dfec44d800000000000002923801c827fffffffffffffd81ca4f7dc <|
  consChunk 288 0x800000000000000e885048e47fffffffffffffeb526cb1297fffffffffffffe4786775eb <|
  consChunk 288 0x7ffffffffffffffd1bec7b648000000000000001c5633d5c7ffffffffffffff7939df103 <|
  consChunk 288 0x7ffffffffffffffdad27f60280000000000000049b3672207ffffffffffffffe8f2ce5cf <|
  consChunk 288 0x80000000000000072291da0380000000000000078f9e30237ffffffffffffff86153aa19 <|
  consChunk 288 0x8000000000000006040a47c47ffffffffffffffa1ee9c4748000000000000003fda04834 <|
  consChunk 288 0x7ffffffffffffffb6f1b60cd7ffffffffffffff89136975b7ffffffffffffffcd5752a3d <|
  consChunk 288 0x7fffffffffffffffe2f7a2127ffffffffffffff99e360bb88000000000000002ac3b3542 <|
  consChunk 288 0x8000000001c0f3a92d8a0fe98000000001a758aee71d990480000000000000052547a1e9 <|
  consChunk 288 0x8000000000737036102f2be68000000000cafb7348dbe2ae80000000015217e2e94702ab <|
  consChunk 288 0x8000000000026bce0ebbf8cf80000000001aa67acb3e097980000000003c873bde222bc3 <|
  consChunk 288 0x800000000016ca4edd25f43e80000000001231aa1724af72800000000010317da5874d08 <|
  consChunk 288 0x80000000001aca40d31fb8ed8000000000227346504a8065800000000007202b86bf294a <|
  consChunk 288 0x8000000000175655be6c3812800000000004c048d915f0f180000000001ddf4e9e9a5ebe <|
  consChunk 288 0x800000000019865a52d9df2a80000000000473910c17de5a80000000000e223061f9dc6a <|
  consChunk 288 0x80000000000b7e12102ac39280000000000a58678fb86828800000000005bb0f1448c925 <|
  consChunk 288 0x80000000000000000f61c15580000000000743f1dfe71ad180000000000749abcbc58525 <|
  0x8000000000003180d2e67843800000000000321d54b8fab180000000000000000122e04b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `125` pass. -/
theorem node0125_first : firstCheck 125 node0125 = true := by
  cega

/-- The fields `13` to `24` of the node `125` pass. -/
theorem node0125_second : fieldsCheck 13 12 125 node0125 = true := by
  cega

/-- The stored value of the node `126`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0126 : ℕ :=
  consChunk 288 0x8000000000000023a29af4c180000000000000298b55778e7fffffffffffffd7ad712d87 <|
  consChunk 288 0x800000000000000e63a25c557fffffffffffffeb585958207fffffffffffffe45b420ce7 <|
  consChunk 288 0x7ffffffffffffffd68f5930b8000000000000001ac6995b07ffffffffffffff7ce09b440 <|
  consChunk 288 0x7ffffffffffffffd81e97ee68000000000000004e1185e777ffffffffffffffe3dc8ab67 <|
  consChunk 288 0x8000000000000007430eb9428000000000000007782efffb7ffffffffffffff82805a702 <|
  consChunk 288 0x80000000000000061b30a8d37ffffffffffffffa278efc7f80000000000000042642387e <|
  consChunk 288 0x7ffffffffffffffb65c101e07ffffffffffffff89d3d41ca7ffffffffffffffcb2433548 <|
  consChunk 288 0x7fffffffffffffffafb9f96e7ffffffffffffff9a9e6c4bb80000000000000028107dbe9 <|
  consChunk 288 0x8000000001c51b876a15d2808000000001ac290f1b84355080000000000000050a21efbc <|
  consChunk 288 0x8000000000720a97a9a0b0ba8000000000ca836d5d41c3ce800000000153a944e19601a1 <|
  consChunk 288 0x80000000000262c2f9d0a350800000000019c262cd901cd380000000003b082000ab1abc <|
  consChunk 288 0x800000000017b243c9e27e80800000000012e2cdf5f8632b8000000000102f9a8dda8a61 <|
  consChunk 288 0x80000000001a92a7a0203c888000000000234e8cf4d6d8a28000000000075dd02f039c80 <|
  consChunk 288 0x80000000001712b394be89b8800000000005071add6f6bb780000000001e1f6fd883373c <|
  consChunk 288 0x800000000018d64dcc75e8a3800000000004b6bd4280c57080000000000e216ff86ec136 <|
  consChunk 288 0x80000000000b2328f2ec813a800000000009fd6a5ec93eff800000000005c0cf26804cec <|
  consChunk 288 0x80000000000000000f8ff1f2800000000006dd76f5489cd48000000000077589e45625c3 <|
  0x80000000000031cb671e10108000000000003268c475a95980000000000000000125159e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `126` pass. -/
theorem node0126_first : firstCheck 126 node0126 = true := by
  cega

/-- The fields `13` to `24` of the node `126` pass. -/
theorem node0126_second : fieldsCheck 13 12 126 node0126 = true := by
  cega

/-- The stored value of the node `127`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0127 : ℕ :=
  consChunk 288 0x8000000000000023e61616198000000000000029f282a6607fffffffffffffd73e93669a <|
  consChunk 288 0x800000000000000e3d2e48af7fffffffffffffeb5ffc38267fffffffffffffe43f977c91 <|
  consChunk 288 0x7ffffffffffffffdb70cfd61800000000000000192f2ca487ffffffffffffff809faf665 <|
  consChunk 288 0x7ffffffffffffffd5729b8838000000000000005268cc81e7ffffffffffffffdec0c7607 <|
  consChunk 288 0x8000000000000007618fe38f80000000000000076027e10a7ffffffffffffff7f01cd838 <|
  consChunk 288 0x800000000000000630004bb87ffffffffffffffa31f22d0c80000000000000044df4dcae <|
  consChunk 288 0x7ffffffffffffffb5e6f2cd77ffffffffffffff8ac3813e97ffffffffffffffc8f4d4b67 <|
  consChunk 288 0x7fffffffffffffff7b64a8397ffffffffffffff9b82b6edd800000000000000253e37e9d <|
  consChunk 288 0x8000000001c93e74cc00c7de8000000001b0fb4f3e1737398000000000000004ecad2b3e <|
  consChunk 288 0x8000000000709d9bfe3152618000000000c9fe585f4677a58000000001552d91ef714822 <|
  consChunk 288 0x8000000000025b7b2dec5d99800000000018e7e61219d1298000000000398ab9ab7d5bd4 <|
  consChunk 288 0x8000000000189d26873aaac18000000000139fa94211ab118000000000103c7b214fd505 <|
  consChunk 288 0x80000000001a5dcb7afd248e8000000000242202c222d1ec8000000000079c0d7b537c9d <|
  consChunk 288 0x800000000016c7e508ba54bd8000000000054d8ab86b9f7b80000000001e5378b26fbf9a <|
  consChunk 288 0x8000000000181c9d79e02f97800000000004fb875b1e198980000000000e187d397485e9 <|
  consChunk 288 0x80000000000ac3699ba157a5800000000009a8c17af0ca0b800000000005c2f53beb38e7 <|
  consChunk 288 0x80000000000000000fbe19ee80000000000676dae33d8a48800000000007ac11f35e710b <|
  0x8000000000003215f3eccfa380000000000032b42a5405598000000000000000012749ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `127` pass. -/
theorem node0127_first : firstCheck 127 node0127 = true := by
  cega

/-- The fields `13` to `24` of the node `127` pass. -/
theorem node0127_second : fieldsCheck 13 12 127 node0127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
