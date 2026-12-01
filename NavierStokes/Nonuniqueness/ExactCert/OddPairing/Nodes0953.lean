/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0941
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7624` to `7631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7624` to `7631`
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

* `node7624` to `node7631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7624_first`, `_second` to `node7631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7624 : ℕ :=
  consChunk 288 0x8000000000000079cc187d9780000000000000b2d5952afa7fffffffffffff1905895ac9 <|
  consChunk 288 0x800000000000003eabff8b5b7fffffffffffffc19751df237fffffffffffffb647729771 <|
  consChunk 288 0x7fffffffffffffdedb7e4a53800000000000000fdf664f567fffffffffffffcdbdc28e19 <|
  consChunk 288 0x8000000000000007b1fbb9617ffffffffffffff2783d8d4d8000000000000010c07694a0 <|
  consChunk 288 0x7fffffffffffffede2ac676c7ffffffffffffff60c2b7a818000000000000011ff76cb1e <|
  consChunk 288 0x7ffffffffffffff924c0e851800000000000000ceaf031707ffffffffffffffac4f63e9d <|
  consChunk 288 0x7ffffffffffffff8d20658eb8000000000000004d43a099e7ffffffffffffffb53db4e62 <|
  consChunk 288 0x7ffffffffffffffa8af7085a7ffffffffffffffabfbe4f2b7ffffffffffffffb72f3f393 <|
  consChunk 288 0x8000000603354d8a80ab27f780000006693516ab19d202f2800000000000000131edacb9 <|
  consChunk 288 0x80000001429c6ec51dbd891e800000024b9b6aa94c2c12af800000045141e037c60678b2 <|
  consChunk 288 0x800000000c3c57580aca93fb800000006d2688c6fdb0438a80000000bf4c8a22195f1351 <|
  consChunk 288 0x800000001a0515c7cce8334e80000000318efa4f16eb954e800000004e669aee4b8f2009 <|
  consChunk 288 0x80000000087ac71456c94f59800000000d31ba34a7f17b538000000007982bc1e7e3340b <|
  consChunk 288 0x8000000009786dbafd80f0878000000000c3fcb6b3b17ccc800000000b2bc36a5a0b0266 <|
  consChunk 288 0x8000000003f028c16373f031800000000328942e961d730c8000000001692132b1b22515 <|
  consChunk 288 0x80000000000ff567d59016e4800000000413a65fba24dbfc80000000001d097fd934fcc3 <|
  consChunk 288 0x800000000000000051687369800000000018267c3f13439d8000000002b32c6b4c27d54f <|
  0x80000000000a4cb8b036b9c880000000000a4c1d9f1e381780000000000000000330f7a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7624` pass. -/
theorem node7624_first : firstCheck 7624 node7624 = true := by
  cega

/-- The fields `13` to `24` of the node `7624` pass. -/
theorem node7624_second : fieldsCheck 13 12 7624 node7624 = true := by
  cega

/-- The stored value of the node `7625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7625 : ℕ :=
  consChunk 288 0x800000000000007f86f039fc80000000000000b8770a48ce7fffffffffffff149bc15fec <|
  consChunk 288 0x8000000000000040ed5bdb457fffffffffffffbe49b3b0517fffffffffffffb19e2642d2 <|
  consChunk 288 0x7fffffffffffffdd1f23d9df8000000000000010876c318f7fffffffffffffcc0343a491 <|
  consChunk 288 0x8000000000000008171554127ffffffffffffff18de8a9aa80000000000000123b31e4d2 <|
  consChunk 288 0x7fffffffffffffed7026a71f7ffffffffffffff5792fb3d78000000000000012706dd32b <|
  consChunk 288 0x7ffffffffffffff8ca4b107e800000000000000d7b5f14c37ffffffffffffffaf2206c08 <|
  consChunk 288 0x7ffffffffffffff8f25807e68000000000000005675d9c727ffffffffffffffb0d681ddc <|
  consChunk 288 0x7ffffffffffffffa5c98d6977ffffffffffffffab00165017ffffffffffffffb0cbb0e17 <|
  consChunk 288 0x8000000603dd4992b540e2ab80000006688a9f14aa8282ad80000000000000016cdb41f7 <|
  consChunk 288 0x8000000143f07d58efaaedb6800000024d66e7c94c41f00b8000000453035f8adddd42a9 <|
  consChunk 288 0x800000000c410b4d69f8788a800000006d603f8bf560243680000000c003f3fa208cc439 <|
  consChunk 288 0x800000001a1f496e6aa004e98000000031a31cb2109ea067800000004e72c6d8f1874cc1 <|
  consChunk 288 0x80000000087c4dffe767f838800000000d43946c63a46f268000000007a2fa0e6e218661 <|
  consChunk 288 0x800000000982c76dbc1d072c8000000000c5ba1f572ced64800000000b360e1c566998d0 <|
  consChunk 288 0x8000000003ee5c69d8e3509080000000032fb0aed276dd9b800000000166cc256a907924 <|
  consChunk 288 0x8000000000101606dcd948a380000000041398d9781b4e7280000000001cf132561e8089 <|
  consChunk 288 0x8000000000000000503ac9fb80000000001703b275cdacaa8000000002b47f5b96d9a3b8 <|
  0x80000000000a4d376fc3da5480000000000a4c9dd135fcac80000000000000000331ddf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7625` pass. -/
theorem node7625_first : firstCheck 7625 node7625 = true := by
  cega

/-- The fields `13` to `24` of the node `7625` pass. -/
theorem node7625_second : fieldsCheck 13 12 7625 node7625 = true := by
  cega

/-- The stored value of the node `7626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7626 : ℕ :=
  consChunk 288 0x80000000000000851eb4eae980000000000000bdefddeacb7fffffffffffff105823b17a <|
  consChunk 288 0x800000000000004323be7fc77fffffffffffffbb0a8647f27fffffffffffffad0c330c3a <|
  consChunk 288 0x7fffffffffffffdb6de4ba1680000000000000112b4817ff7fffffffffffffca53a8a66e <|
  consChunk 288 0x80000000000000087b65d9ee7ffffffffffffff0a658b4da8000000000000013aecd8f29 <|
  consChunk 288 0x7fffffffffffffed014515397ffffffffffffff4e902564a8000000000000012dfd92138 <|
  consChunk 288 0x7ffffffffffffff873c205e6800000000000000e07e3bd557ffffffffffffffb1fc9dfd1 <|
  consChunk 288 0x7ffffffffffffff9137c06e48000000000000005f777e9797ffffffffffffffac81bedbc <|
  consChunk 288 0x7ffffffffffffffa2e55b70d7ffffffffffffffaa3633b4b7ffffffffffffffaa74655d7 <|
  consChunk 288 0x800000060476a8725023abf78000000667d17f77c766c2a98000000000000001a52508f1 <|
  consChunk 288 0x800000014543017b9ce28111800000024f2d9715ed710e258000000454ba788dcede882e <|
  consChunk 288 0x800000000c45bdb5948f24ae800000006d9a07a1a25fdf2a80000000c0bb41e23e97fff3 <|
  consChunk 288 0x800000001a39034917be677b8000000031b64f8dfc5ad6b6800000004e7e7017a21b56b6 <|
  consChunk 288 0x80000000087db0373e762a3b800000000d557c61c9e248438000000007adb59359ce7ddd <|
  consChunk 288 0x80000000098d33def40a59648000000000c76a867878ecff800000000b4077b4de805ec0 <|
  consChunk 288 0x8000000003ec848d14da9ba2800000000336e4dff0fc30ef8000000001648c045817e8ce <|
  consChunk 288 0x8000000000103eb76f204aa28000000004136478f86994c680000000001cd5dbf8e194d9 <|
  consChunk 288 0x80000000000000004f13aabd800000000015ec984744b1ba8000000002b5c04a94f8e1e6 <|
  0x80000000000a4d9f645333e780000000000a4d072f90b2ce80000000000000000332c22f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7626` pass. -/
theorem node7626_first : firstCheck 7626 node7626 = true := by
  cega

/-- The fields `13` to `24` of the node `7626` pass. -/
theorem node7626_second : fieldsCheck 13 12 7626 node7626 = true := by
  cega

/-- The stored value of the node `7627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7627 : ℕ :=
  consChunk 288 0x800000000000008a931962e280000000000000c33fdf0e387fffffffffffff0c3ad0412b <|
  consChunk 288 0x80000000000000454ee987297fffffffffffffb7da24480e7fffffffffffffa891f8c982 <|
  consChunk 288 0x7fffffffffffffd9c7eaae528000000000000011caee02647fffffffffffffc8af14539c <|
  consChunk 288 0x8000000000000008ded1cf577fffffffffffffefc1c361ab80000000000000151b0b6c24 <|
  consChunk 288 0x7fffffffffffffec960489617ffffffffffffff45ba91aeb80000000000000134da65e59 <|
  consChunk 288 0x7ffffffffffffff8212a1a18800000000000000e907777dd7ffffffffffffffb4de7b3cc <|
  consChunk 288 0x7ffffffffffffff93554251e8000000000000006846159087ffffffffffffffa83fbeff8 <|
  consChunk 288 0x7ffffffffffffffa0035d8f97ffffffffffffffa99c88d0d7ffffffffffffffa42bb1751 <|
  consChunk 288 0x80000006050106d9b4bdebdb800000066709660cc2683bf88000000000000001dac3ba59 <|
  consChunk 288 0x800000014693d0cfeb06eaad8000000250ef3688bf319c18800000045666cc1ed71b5553 <|
  consChunk 288 0x800000000c4a6d28778ffdf6800000006dd3d3d1663abf6480000000c1725ae0bd9fd5da <|
  consChunk 288 0x800000001a523bf6562996a18000000031c88baa920adf7f800000004e898eee313cbf2f <|
  consChunk 288 0x80000000087eed701fbaa4b5800000000d676e2f2e6d5b698000000007b85ba3470035a7 <|
  consChunk 288 0x800000000997b1da4b9a5fba8000000000c90da04139b378800000000b4afdefc794a443 <|
  consChunk 288 0x8000000003eaa2ceecf5e15480000000033e3063862cd15d800000000162609311a9df12 <|
  consChunk 288 0x8000000000106e9306bc128b800000000413093d5f3887d680000000001cb78c6e2ad343 <|
  consChunk 288 0x80000000000000004df2f65a800000000014e1dd006a90248000000002b6ed593bb48226 <|
  0x80000000000a4df09b57dbc880000000000a4d59c7c095fd800000000000000003339fa5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7627` pass. -/
theorem node7627_first : firstCheck 7627 node7627 = true := by
  cega

/-- The fields `13` to `24` of the node `7627` pass. -/
theorem node7627_second : fieldsCheck 13 12 7627 node7627 = true := by
  cega

/-- The stored value of the node `7628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7628 : ℕ :=
  consChunk 288 0x800000000000008fe3d1a29b80000000000000c866de0e997fffffffffffff0843e5d736 <|
  consChunk 288 0x80000000000000476e9d53b27fffffffffffffb4b8e906767fffffffffffffa42fd6e482 <|
  consChunk 288 0x7fffffffffffffd82d60cead800000000000001266514fd67fffffffffffffc715ab299c <|
  consChunk 288 0x8000000000000009413c03c47fffffffffffffeee06078e680000000000000167fabf725 <|
  consChunk 288 0x7fffffffffffffec2e63c1e47ffffffffffffff3d128d48e8000000000000013b9c05aae <|
  consChunk 288 0x7ffffffffffffff7d2881b48800000000000000f1513c9a97ffffffffffffffb7c7081e9 <|
  consChunk 288 0x7ffffffffffffff957c1349180000000000000070df2d7fa7ffffffffffffffa410c531a <|
  consChunk 288 0x7ffffffffffffff9d2423cc57ffffffffffffffa9313c2097ffffffffffffff9df3e907f <|
  consChunk 288 0x80000006057c10eafc4cdb938000000666320ef13df80c7d80000000000000020db308b2 <|
  consChunk 288 0x8000000147e2c76b10507a858000000252ab8d32e448e8ab80000004580808697673f440 <|
  consChunk 288 0x800000000c4f1898ce33a51e800000006e0d9a0e238709c480000000c2292acc8ae136d8 <|
  consChunk 288 0x800000001a6aece9f1d0ae5c8000000031d9cb5bdd3fa110800000004e941de50b8672ea <|
  consChunk 288 0x8000000008800563d5e0efb4800000000d7966672cfb6b4e8000000007c2e9d6d43850ff <|
  consChunk 288 0x8000000009a2406855e6751a8000000000caa31d2d26163e800000000b559f03464efddc <|
  consChunk 288 0x8000000003e8b8ff1cb3651380000000034592db102917c280000000016049a9d6663ff9 <|
  consChunk 288 0x800000000010a4adaa5a403a800000000412875fb4036d6b80000000001c9659b60e1ce8 <|
  consChunk 288 0x80000000000000004cd88dfd800000000013e41a918fe2d78000000002b804b2c4dc963a <|
  0x80000000000a4e2b224d865d80000000000a4d95a7602c1a80000000000000000334730a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7628` pass. -/
theorem node7628_first : firstCheck 7628 node7628 = true := by
  cega

/-- The fields `13` to `24` of the node `7628` pass. -/
theorem node7628_second : fieldsCheck 13 12 7628 node7628 = true := by
  cega

/-- The stored value of the node `7629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7629 : ℕ :=
  consChunk 288 0x800000000000009510ae22ea80000000000000cd64c989527fffffffffffff0473667efa <|
  consChunk 288 0x800000000000004982aaee607fffffffffffffb1a71c13b47fffffffffffff9fe6150f12 <|
  consChunk 288 0x7fffffffffffffd69e65ee0b8000000000000012fd6a0d957fffffffffffffc587840d14 <|
  consChunk 288 0x8000000000000009a28afb9d7fffffffffffffee0260f5df8000000000000017dc79bedf <|
  consChunk 288 0x7fffffffffffffebca5cfe047ffffffffffffff349841be0800000000000001424165d82 <|
  consChunk 288 0x7ffffffffffffff787dd76f7800000000000000f95b6fcf47ffffffffffffffbab5af38c <|
  consChunk 288 0x7ffffffffffffff97aa4120e8000000000000007940a53a77ffffffffffffff9ff4e8dc8 <|
  consChunk 288 0x7ffffffffffffff9a481f6a67ffffffffffffffa8f2638467ffffffffffffff97cf232ee <|
  consChunk 288 0x8000000605e790d7c42374ed80000006654b518e0d19c9bb80000000000000023df09c97 <|
  consChunk 288 0x80000001492fcd0187c29e748000000254627398336e969380000004599df5d4f75d5420 <|
  consChunk 288 0x800000000c53bf97c79db84c800000006e4755950e7ac8e280000000c2dfa593e4c262d7 <|
  consChunk 288 0x800000001a831138ff62c8498000000031ea0bf6d3bac5b6800000004e9e1bb14e6dd2fe <|
  consChunk 288 0x800000000880f7d9fedef3e8800000000d8b626f3e7a82da8000000007cd5e487f20a198 <|
  consChunk 288 0x8000000009acdef7f0a07e328000000000cc2aa31602b7ca800000000b6059d6b782f9a3 <|
  consChunk 288 0x8000000003e6c93f153a393080000000034d0bf2e879531380000000015e47423ba18a34 <|
  consChunk 288 0x800000000010e016f88716ac800000000411df76e692b98f80000000001c7261f1b68b0d <|
  consChunk 288 0x80000000000000004bc4535a800000000012f3d0e729f36f8000000002b904a1572cc595 <|
  0x80000000000a4e4ef973903580000000000a4dbacecd4f7c800000000000000003353a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7629` pass. -/
theorem node7629_first : firstCheck 7629 node7629 = true := by
  cega

/-- The fields `13` to `24` of the node `7629` pass. -/
theorem node7629_second : fieldsCheck 13 12 7629 node7629 = true := by
  cega

/-- The stored value of the node `7630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7630 : ℕ :=
  consChunk 288 0x800000000000009a19b12c6f80000000000000d239c4d18c7fffffffffffff00c9222942 <|
  consChunk 288 0x800000000000004b8b02bd3e7fffffffffffffaea4e0f1467fffffffffffff9bb4d0e543 <|
  consChunk 288 0x7fffffffffffffd51b01746b8000000000000013903949147fffffffffffffc4049bda3c <|
  consChunk 288 0x800000000000000a02ad7e177fffffffffffffed27e79a9a80000000000000193152dd69 <|
  consChunk 288 0x7fffffffffffffeb69e0a7967ffffffffffffff2c4ba80cf80000000000000148ca24b28 <|
  consChunk 288 0x7ffffffffffffff74124d5e680000000000000101267bc167ffffffffffffffbda9c4bc7 <|
  consChunk 288 0x7ffffffffffffff99ddecc198000000000000008168e75b87ffffffffffffff9bec0487b <|
  consChunk 288 0x7ffffffffffffff976f8261d7ffffffffffffffa8de199f17ffffffffffffff91bf0b8e7 <|
  consChunk 288 0x8000000606437707e5ae9ac9800000066455281bbacff01b80000000000000026b7b0698 <|
  consChunk 288 0x800000014a7ad78ff3ec5bf0800000025613d8478dc9a737800000045b287e4cec57075c <|
  consChunk 288 0x800000000c58627579cae7f1800000006e8107e3a6b593b180000000c395c8bf3f92c659 <|
  consChunk 288 0x800000001a9aa610b211cff48000000031f94ea6109f2316800000004ea78c31027fae72 <|
  consChunk 288 0x800000000881c4b0606ea335800000000d9d60ab77d1ca478000000007d7b7b51794c6b1 <|
  consChunk 288 0x8000000009b78d6ef8b1181d8000000000cda3c9be9cf950800000000b6b2e128ad01ca2 <|
  consChunk 288 0x8000000003e4d612de54c3788000000003549b6a22065b7880000000015c5977dbd7fac9 <|
  consChunk 288 0x8000000000111fdc68d7a983800000000411128dd2d9e41b80000000001c4bcd924fc1d0 <|
  consChunk 288 0x80000000000000004ab628a88000000000121162f9373d7f8000000002b9eb9cb1d49306 <|
  0x80000000000a4e5c29e1a7d680000000000a4dc9473dd9ac80000000000000000335f3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7630` pass. -/
theorem node7630_first : firstCheck 7630 node7630 = true := by
  cega

/-- The fields `13` to `24` of the node `7630` pass. -/
theorem node7630_second : fieldsCheck 13 12 7630 node7630 = true := by
  cega

/-- The stored value of the node `7631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7631 : ℕ :=
  consChunk 288 0x800000000000009eff197b5e80000000000000d6e632f4007ffffffffffffefd44ac4700 <|
  consChunk 288 0x800000000000004d87bc54b07fffffffffffffabb22e98d77fffffffffffff979bf495af <|
  consChunk 288 0x7fffffffffffffd3a31d2c9d80000000000000141ecb6dab7fffffffffffffc28ccea3fd <|
  consChunk 288 0x800000000000000a619d43137fffffffffffffec5104a359800000000000001a7e2e5a1a <|
  consChunk 288 0x7fffffffffffffeb0cd240387ffffffffffffff242c8700c8000000000000014f36c4036 <|
  consChunk 288 0x7ffffffffffffff6fe4ff6c880000000000000108b36eb1a7ffffffffffffffc0a2742bb <|
  consChunk 288 0x7ffffffffffffff9c155a7ce80000000000000089570ca6b7ffffffffffffff97f5b225d <|
  consChunk 288 0x7ffffffffffffff949a313897ffffffffffffffa8f28f61d7ffffffffffffff8bc4cb04d <|
  consChunk 288 0x80000006068fd9fc4377741180000006634faf9ceb10921a80000000000000029650e2dd <|
  consChunk 288 0x800000014bc3eae68b7230648000000257bfbfa9afc9582c800000045ca7ad4661508bce <|
  consChunk 288 0x800000000c5d0236f4c07449800000006ebab84c5692de6f80000000c44b9ad909b5ef36 <|
  consChunk 288 0x800000001ab1aabd2e40d472800000003207986f1d6df8d3800000004eb07843cf556aba <|
  consChunk 288 0x8000000008826bddfae9af2b800000000daf60714264dfb88000000007e1f5795bcdf614 <|
  consChunk 288 0x8000000009c24c1eaff2267b8000000000cf0e1bc9b4b413800000000b761c05beca0b6d <|
  consChunk 288 0x8000000003e2e2590335d23d80000000035c411588abd61180000000015a807d5ad7d4d3 <|
  consChunk 288 0x800000000011630c690e456080000000041022262ff4297480000000001c22d14dac4378 <|
  consChunk 288 0x800000000000000049adf0a38000000000113d1614a826ca8000000002bab84fe93ccaf1 <|
  0x80000000000a4e52bfba07d680000000000a4dc11cf1de52800000000000000003369f85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7631` pass. -/
theorem node7631_first : firstCheck 7631 node7631 = true := by
  cega

/-- The fields `13` to `24` of the node `7631` pass. -/
theorem node7631_second : fieldsCheck 13 12 7631 node7631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
