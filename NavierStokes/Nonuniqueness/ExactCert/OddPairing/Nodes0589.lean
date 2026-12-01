/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0577
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4712` to `4719` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4712` to `4719`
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

* `node4712` to `node4719`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4712_first`, `_second` to `node4719_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4712`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4712 : ℕ :=
  consChunk 288 0x7ffffffffffffbbe868da91d7fffffffffffe3848d934b8a8000000000001f0201e5efb5 <|
  consChunk 288 0x7ffffffffffffb638292af4080000000000005107e9847bc7fffffffffffff74f6c80032 <|
  consChunk 288 0x80000000000001b383ff1b317fffffffffffff788ea28ae97fffffffffffff72cefdd02b <|
  consChunk 288 0x800000000000011aca26dfa78000000000000023f9e08ed37ffffffffffffd2c9a23037e <|
  consChunk 288 0x800000000000012d5dfbe30080000000000000583f3a28457fffffffffffff2204c716ad <|
  consChunk 288 0x7fffffffffffff64609313fa7ffffffffffffedf4154108a80000000000000c299acdf12 <|
  consChunk 288 0x7fffffffffffff3c71c453c88000000000000060a9000e5680000000000000bee7ebe647 <|
  consChunk 288 0x80000000000000fb37da61407fffffffffffff7cf43ee256800000000000005e7da2e80f <|
  consChunk 288 0x80000004923623460ec7c0ae8000000303d4f22aa03636d17fffffffffffff2be4e27423 <|
  consChunk 288 0x80000000b6ad6e9f19e3c4578000000129fe1f37466a726180000002e47661c3310a8169 <|
  consChunk 288 0x8000000006e4ee3b585beb2b800000004be92dbff66c567380000000924df0a2a528c4a7 <|
  consChunk 288 0x800000000e8dc97d0d45330d8000000021fdd7a980a51313800000002c0120cd953ba9b1 <|
  consChunk 288 0x80000000052b1fc1b1176e768000000007d92ad0624ce7c8800000000473101f84d81d42 <|
  consChunk 288 0x8000000005a4b2fec7e6dfa08000000000162c4b47e85df18000000007c072a376c0e472 <|
  consChunk 288 0x800000000219570c77db9c7980000000030a65bf411257b080000000010bccb9fc94217d <|
  consChunk 288 0x80000000000c70c6b019a7a18000000002dac85c008585088000000000455950abb0c05e <|
  consChunk 288 0x800000000000004c916f811b8000000000124014ca828ec78000000001a7793b99442710 <|
  0x8000000000108178af82b18780000000001099529767343480000000000000004c0c9991

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4712` pass. -/
theorem node4712_first : firstCheck 4712 node4712 = true := by
  cega

/-- The fields `13` to `24` of the node `4712` pass. -/
theorem node4712_second : fieldsCheck 13 12 4712 node4712 = true := by
  cega

/-- The stored value of the node `4713`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4713 : ℕ :=
  consChunk 288 0x7ffffffffffffbad7e758a787fffffffffffe2f135af0d728000000000001f6b3175b59d <|
  consChunk 288 0x7ffffffffffffb52691fc8c780000000000005372508250d7fffffffffffff7c742c20bf <|
  consChunk 288 0x80000000000001c92a5d1f337fffffffffffff6fc7e8028a7fffffffffffff6db16caa6d <|
  consChunk 288 0x800000000000011df51e0fb9800000000000001dd5092fdd7ffffffffffffd22441c72b9 <|
  consChunk 288 0x8000000000000135f797ff3a800000000000005915bcb3e37fffffffffffff137200d38f <|
  consChunk 288 0x7fffffffffffff5a9d5d01087ffffffffffffedd599c768680000000000000c11f49e67d <|
  consChunk 288 0x7fffffffffffff33f45a6733800000000000005d235bcbce80000000000000bf683f9c24 <|
  consChunk 288 0x80000000000000faba8aa5277fffffffffffff7fa13e5f808000000000000066a1d8ac25 <|
  consChunk 288 0x800000049a18d7a1dce49f5f8000000306cc7f2d631d24a17fffffffffffff224d92cad4 <|
  consChunk 288 0x80000000b790439503a15006800000012a5f3e3c6961c99480000002e6516d7ead641077 <|
  consChunk 288 0x8000000006e95600f99e188d800000004bf59dbf50666d668000000092cbcc7e864057ec <|
  consChunk 288 0x800000000e8a2edce7bc5edb800000002221303b143a3c06800000002c3a8f739e5b8a49 <|
  consChunk 288 0x80000000052e0b5ce3b9f3cb8000000007e7ab90988f40248000000004723cd7ca2c8b1e <|
  consChunk 288 0x8000000005a650979483aa49800000000015934afd41a82c8000000007ccd2177485c727 <|
  consChunk 288 0x80000000021a1cf00a74f4e780000000030dc22deab47424800000000109ee3775d5ef54 <|
  consChunk 288 0x80000000000bf9723b0afb808000000002e00a1e5fdbfaa0800000000044ecd9289c60c2 <|
  consChunk 288 0x800000000000004e6bc9a5c280000000001372d750ddcdb38000000001a6d5523110376e <|
  0x8000000000109573e0336350800000000010ad701b22da5b80000000000000004d334443

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4713` pass. -/
theorem node4713_first : firstCheck 4713 node4713 = true := by
  cega

/-- The fields `13` to `24` of the node `4713` pass. -/
theorem node4713_second : fieldsCheck 13 12 4713 node4713 = true := by
  cega

/-- The stored value of the node `4714`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4714 : ℕ :=
  consChunk 288 0x7ffffffffffffb99b964b96c7fffffffffffe257577b2e188000000000001fd7fe731a76 <|
  consChunk 288 0x7ffffffffffffb401b9faec3800000000000056013991c497fffffffffffff85d0cf1505 <|
  consChunk 288 0x80000000000001e01ccb115c7fffffffffffff66568540bd7fffffffffffff69574c5620 <|
  consChunk 288 0x8000000000000120c2aecf198000000000000017f1e788bf7ffffffffffffd178bc51079 <|
  consChunk 288 0x800000000000013ebee50c46800000000000005a26fc9da77fffffffffffff040e5d9d97 <|
  consChunk 288 0x7fffffffffffff50c32c01fb7ffffffffffffedb512ca0eb80000000000000bf5d9681da <|
  consChunk 288 0x7fffffffffffff2b583e8d6a80000000000000590090f8e880000000000000bffd617df6 <|
  consChunk 288 0x80000000000000fa2981264c7fffffffffffff82b8f5c39e800000000000006efaa4721c <|
  consChunk 288 0x80000004a21b374e003f243d8000000309d34755c45aaec87fffffffffffff188fad0af4 <|
  consChunk 288 0x80000000b8762bbc3dddbe3b800000012ac0f0c5e920f29d80000002e82c14a6de021c9f <|
  consChunk 288 0x8000000006edfa35c79ca643800000004c01fe919e70282e80000000934975ad29e19a53 <|
  consChunk 288 0x800000000e868d0f612f7d398000000022440ae03ff6cf06800000002c752252aca68e6f <|
  consChunk 288 0x800000000530f984017fcf008000000007f6b7ccf8806fc980000000047176cbc37b7cbb <|
  consChunk 288 0x8000000005a7d5360a6e993e800000000014f683caeb22e38000000007d8fd76f2560d50 <|
  consChunk 288 0x80000000021b129b448473828000000003111eeccfe746e38000000001081a050459b603 <|
  consChunk 288 0x80000000000b7adc7dfe409e8000000002e542c0e073a67a8000000000448599ed67f708 <|
  consChunk 288 0x8000000000000050531d7a29800000000014b4da20343bcf8000000001a61ec853b6986b <|
  0x800000000010a98bc78e2009800000000010c1a96b4dc53580000000000000004e5ce3e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4714` pass. -/
theorem node4714_first : firstCheck 4714 node4714 = true := by
  cega

/-- The fields `13` to `24` of the node `4714` pass. -/
theorem node4714_second : fieldsCheck 13 12 4714 node4714 = true := by
  cega

/-- The stored value of the node `4715`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4715 : ℕ :=
  consChunk 288 0x7ffffffffffffb830afefa127fffffffffffe1b6a371270280000000000020489a84d32a <|
  consChunk 288 0x7ffffffffffffb2c872b1d9d800000000000058b691d228c7fffffffffffff912b199afa <|
  consChunk 288 0x80000000000001f86bb9a8f37fffffffffffff5c31c2a1cb7fffffffffffff65d0e29bee <|
  consChunk 288 0x80000000000001232bab338b8000000000000012596b37f27ffffffffffffd0c6a89e855 <|
  consChunk 288 0x8000000000000147b533d558800000000000005b76d0a0fb7ffffffffffffef3d18d7208 <|
  consChunk 288 0x7fffffffffffff46d65e533b7ffffffffffffed923c0e00180000000000000bd52120aaf <|
  consChunk 288 0x7fffffffffffff229f77b6b080000000000000543908e12780000000000000c0a8fd44ab <|
  consChunk 288 0x80000000000000f987d974957fffffffffffff863fa14325800000000000007787780d82 <|
  consChunk 288 0x80000004aa3e5a521fcd95ce800000030ce9be50e999f3117fffffffffffff0eae957814 <|
  consChunk 288 0x80000000b95f465145a3273a800000012b234ebeb5710a3f80000002ea06807d1644aaec <|
  consChunk 288 0x8000000006f2de4108b9ae58800000004c0e55d7035ac2158000000093c6f5264ea533f0 <|
  consChunk 288 0x800000000e82e669d81727ca80000000226667b7e390ef83800000002cb0e0d8e0228ef4 <|
  consChunk 288 0x800000000533eabff5586cd7800000000806523cd6b29b19800000000470be8bc0aebe97 <|
  consChunk 288 0x8000000005a9429c5c4d6005800000000014567bac51d6738000000007e4f1f06db1db4c <|
  consChunk 288 0x80000000021c3a4d4092d73e8000000003147bf167ba99d280000000010650221c32bfcb <|
  consChunk 288 0x80000000000af5de4a83649c8000000002ea6fadbb550cf8800000000044239a457d6a64 <|
  consChunk 288 0x800000000000005247cfdbeb800000000016051d13b12ad28000000001a5578937f45a0a <|
  0x800000000010bdc1423de4df800000000010d5ff56f46b6580000000000000004f896e98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4715` pass. -/
theorem node4715_first : firstCheck 4715 node4715 = true := by
  cega

/-- The fields `13` to `24` of the node `4715` pass. -/
theorem node4715_second : fieldsCheck 13 12 4715 node4715 = true := by
  cega

/-- The stored value of the node `4716`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4716 : ℕ :=
  consChunk 288 0x7ffffffffffffb69449108ae7fffffffffffe10ec6750c1f80000000000020bd3a09f7b6 <|
  consChunk 288 0x7ffffffffffffb1797ae49d680000000000005b9460d84527fffffffffffff9ea32d08eb <|
  consChunk 288 0x8000000000000212288a9dec7fffffffffffff51507800487fffffffffffff632f95d66b <|
  consChunk 288 0x8000000000000125287233fa800000000000000d153fa07c7ffffffffffffd00d93f5246 <|
  consChunk 288 0x8000000000000150dc11ff5a800000000000005d0936f7b77ffffffffffffee2b2d7fd76 <|
  consChunk 288 0x7fffffffffffff3cdbc700af7ffffffffffffed6ccb649f780000000000000bafa4a7a45 <|
  consChunk 288 0x7fffffffffffff19cc2cd7bf800000000000004ec4e9dc8580000000000000c16cd12c17 <|
  consChunk 288 0x80000000000000f8d906ff187fffffffffffff8a396bc7df800000000000008047c89c62 <|
  consChunk 288 0x80000004b2836d9adbe4aca48000000310106274d3ef74957fffffffffffff04ae08f9e0 <|
  consChunk 288 0x80000000ba4bb73c0630692a800000012b86763323c1746a80000002ebe0e57b3675bbc5 <|
  consChunk 288 0x8000000006f805dc1504ccf1800000004c1aab0b05ce425080000000944456dc297a32a7 <|
  consChunk 288 0x800000000e7f3da68049636f80000000228847ce53ef316c800000002cedd3e7d7052e08 <|
  consChunk 288 0x800000000536dfa716faa7078000000008167dd8ee2d833380000000047014dce22f40a7 <|
  consChunk 288 0x8000000005aa9ab6f947ab2e800000000013b3bf08fa91328000000007f0ad04be665ce2 <|
  consChunk 288 0x80000000021d966fb93d8b67800000000317d93a004f2ae1800000000104907e51e11047 <|
  consChunk 288 0x80000000000a6b6e8b36be788000000002ef8e62fb4f9252800000000043c6cdba653853 <|
  consChunk 288 0x80000000000000544a48e819800000000017627bf79e9a4e8000000001a4818e164cb7a0 <|
  0x800000000010d21535eae802800000000010ea72b5a76903800000000000000050b8d9bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4716` pass. -/
theorem node4716_first : firstCheck 4716 node4716 = true := by
  cega

/-- The fields `13` to `24` of the node `4716` pass. -/
theorem node4716_second : fieldsCheck 13 12 4716 node4716 = true := by
  cega

/-- The stored value of the node `4717`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4717 : ℕ :=
  consChunk 288 0x7ffffffffffffb4c35b912e27fffffffffffe05f6a74ff808000000000002136137ba41f <|
  consChunk 288 0x7ffffffffffffb013871053380000000000005e9cbfd55f77fffffffffffffae5a4bf1f0 <|
  consChunk 288 0x800000000000022d651ea3967fffffffffffff45a938103b7fffffffffffff6185768185 <|
  consChunk 288 0x8000000000000126b12351cb80000000000000082f7dda4b7ffffffffffffcf4d0861a46 <|
  consChunk 288 0x800000000000015a350e8c16800000000000005ee258ad757ffffffffffffed0a9642fc2 <|
  consChunk 288 0x7fffffffffffff32d88346027ffffffffffffed4472941ee80000000000000b853c136c9 <|
  consChunk 288 0x7fffffffffffff10e0bfab4880000000000000489c42d9d380000000000000c24ab04b88 <|
  consChunk 288 0x80000000000000f820ccfb777fffffffffffff8eaa848c3880000000000000893af8ddd8 <|
  consChunk 288 0x80000004baebacb4c0e70e13800000031347b6c229a0ed107ffffffffffffefa920b6bf8 <|
  consChunk 288 0x80000000bb3ba5ecfdd48dcf800000012bea8a876efd8e6580000002edbb815a9aa04190 <|
  consChunk 288 0x8000000006fd750802564dc4800000004c270752886d1f168000000094c1a8c1cb6d689a <|
  consChunk 288 0x800000000e7b95d5b6aab9818000000022a9acbbbf7683df800000002d2c05800c09188f <|
  consChunk 288 0x800000000539d8db048c82118000000008273dc305f6a03980000000046f7ac207a23810 <|
  consChunk 288 0x8000000005abdf8efd2bc1968000000000130edc2fd33eef8000000007fc2c6f98ef964b <|
  consChunk 288 0x80000000021f29976803ca0780000000031b36cb8139f206800000000102dafdc8d40adb <|
  consChunk 288 0x800000000009dc9f56ca66b08000000002f49c6f77eeb23d8000000000436f0f9c60d508 <|
  consChunk 288 0x80000000000000565af41570800000000018cbb2d167ea188000000001a39ed836827a82 <|
  0x800000000010e688917a4b42800000000010ff0467b7c809800000000000000051eb19c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4717` pass. -/
theorem node4717_first : firstCheck 4717 node4717 = true := by
  cega

/-- The fields `13` to `24` of the node `4717` pass. -/
theorem node4717_second : fieldsCheck 13 12 4717 node4717 = true := by
  cega

/-- The stored value of the node `4718`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4718 : ℕ :=
  consChunk 288 0x7ffffffffffffb2bad145d9b7fffffffffffdfa8370e1ba080000000000021b35eca0eeb <|
  consChunk 288 0x7ffffffffffffae954a2de39800000000000061d1d07851d7fffffffffffffc0723e41d9 <|
  consChunk 288 0x800000000000024a335fcc497fffffffffffff39327cd2227fffffffffffff60e4c547cc <|
  consChunk 288 0x8000000000000127bdd3a0f38000000000000003b25bf8a27ffffffffffffce849334945 <|
  consChunk 288 0x8000000000000163c17ca0608000000000000061068d26877ffffffffffffebdac81db6e <|
  consChunk 288 0x7fffffffffffff28d1ce9f137ffffffffffffed18e14f64d80000000000000b55bcf249c <|
  consChunk 288 0x7fffffffffffff07dfe83fe28000000000000041b738440780000000000000c344851fa8 <|
  consChunk 288 0x80000000000000f7633623bd7fffffffffffff939735328e80000000000000926042dab5 <|
  consChunk 288 0x80000004c3785acccc875c9d8000000316903cefd6a923787ffffffffffffef05ed51326 <|
  consChunk 288 0x80000000bc2f3bc7d4f0562e800000012c4fb2dc507922a780000002ef9697cf4543f176 <|
  consChunk 288 0x8000000007032ffb9a815770800000004c337504190674af80000000953ef9830f42ec35 <|
  consChunk 288 0x800000000e77f241977119ef8000000022ca982f1d062d50800000002d6b803be16ab524 <|
  consChunk 288 0x80000000053cd705775cae2d800000000838952108aa42ff80000000046ef17ae6260993 <|
  consChunk 288 0x8000000005ad133a7034de128000000000126860a76c941b8000000008076e07d4825eb2 <|
  consChunk 288 0x800000000220f67e8ace2fbf80000000031e94ae020b626d8000000001012f7bfeeae5d0 <|
  consChunk 288 0x8000000000094a9bbae3864c8000000002f9976c4b2b349f8000000000431c1f9d3d7cd2 <|
  consChunk 288 0x80000000000000587a404f2a80000000001a3f624b1c6db78000000001a2b16ab43e4ccf <|
  0x800000000010fb1c4cfd87e080000000001113b55622eee080000000000000005320222c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4718` pass. -/
theorem node4718_first : firstCheck 4718 node4718 = true := by
  cega

/-- The fields `13` to `24` of the node `4718` pass. -/
theorem node4718_second : fieldsCheck 13 12 4718 node4718 = true := by
  cega

/-- The stored value of the node `4719`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4719 : ℕ :=
  consChunk 288 0x7ffffffffffffb0778c8e0987fffffffffffdee8d20dcddc800000000000223554dd6723 <|
  consChunk 288 0x7ffffffffffffacfd7caf96280000000000006535b5ac3ab7fffffffffffffd50cd562de <|
  consChunk 288 0x8000000000000268a4e32e067fffffffffffff2be2caddb07fffffffffffff615f921aa8 <|
  consChunk 288 0x800000000000012846b7fff87fffffffffffffffa7eca7927ffffffffffffcdb3ca2e3f3 <|
  consChunk 288 0x800000000000016d824270cf80000000000000637a5d50e87ffffffffffffea9b3e51c18 <|
  consChunk 288 0x7fffffffffffff1ecce009a67ffffffffffffece9c6c225480000000000000b20f8e7474 <|
  consChunk 288 0x7ffffffffffffefecccba6a2800000000000003a0e28c36b80000000000000c45c53dce7 <|
  consChunk 288 0x80000000000000f6a48ed5677fffffffffffff9903f2af03800000000000009bb6a6139b <|
  consChunk 288 0x80000004cc2abc8c4b861db28000000319ea70ce37d286947ffffffffffffee618c3c221 <|
  consChunk 288 0x80000000bd26a27698153a51800000012cb617feb51ac8c780000002f1726eb2a657c177 <|
  consChunk 288 0x8000000007093b0dcf1c1fc5800000004c3fff051c88772b8000000095bc57358cc81b42 <|
  consChunk 288 0x800000000e745649f46cb4a08000000022eb0b7f25b4493a800000002dac4eb809c24b7f <|
  consChunk 288 0x80000000053fdad4d62166d780000000084a86f36fba8cb880000000046e7a799439df36 <|
  consChunk 288 0x8000000005ae37cdb72849f9800000000011c0d8d780f2738000000008126f9ee429c45c <|
  consChunk 288 0x800000000222fffa4f8493db800000000321f2e8f80564e18000000000ff8dcc46aa1d39 <|
  consChunk 288 0x800000000008b6a69895de718000000002fe7cf4d3503035800000000042cda050079a92 <|
  consChunk 288 0x800000000000005aa8a0107980000000001bbc1372b8dbde8000000001a1bb450e5ef0a0 <|
  0x8000000000110fd1695c419080000000001128867238e2e280000000000000005457e58a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4719` pass. -/
theorem node4719_first : firstCheck 4719 node4719 = true := by
  cega

/-- The fields `13` to `24` of the node `4719` pass. -/
theorem node4719_second : fieldsCheck 13 12 4719 node4719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
