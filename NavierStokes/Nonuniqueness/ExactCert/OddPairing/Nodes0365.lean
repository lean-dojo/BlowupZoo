/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0353
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2920` to `2927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2920` to `2927`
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

* `node2920` to `node2927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2920_first`, `_second` to `node2927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2920 : ℕ :=
  consChunk 288 0x7ffffffffffffeac0dcef88e7ffffffffffff91d5f3cd2f77fffffffffffffd8c1a93673 <|
  consChunk 288 0x7ffffffffffffdd84106f58080000000000000a53646b56680000000000003780b531a66 <|
  consChunk 288 0x80000000000000f414435a3e7ffffffffffffe8f84e20144800000000000003bd394ad21 <|
  consChunk 288 0x7ffffffffffffec9bcc83074800000000000001d44ca2a2c7fffffffffffff64fe59cea3 <|
  consChunk 288 0x8000000000000044244d0c238000000000000073d7f2e50a800000000000000e156ca7c6 <|
  consChunk 288 0x7fffffffffffffdd69dd65487fffffffffffff89daa6dc778000000000000070e1caadc2 <|
  consChunk 288 0x7fffffffffffffb60b3b34fe7fffffffffffffe1e7d84d6d800000000000004c89dd99a3 <|
  consChunk 288 0x800000000000001424d0d1f480000000000000547c9ed78c8000000000000045f2c82fd3 <|
  consChunk 288 0x800000001500f99d01b2c21f800000000a565f87f89162e6800000000000002d7ebdeb2d <|
  consChunk 288 0x80000000027fe98b2b3773f78000000003ab13442b0cf2028000000006d97d7e7da4e755 <|
  consChunk 288 0x80000000002c6c4652aea16d8000000000ea6b712a22fa6d800000000177691ac5fbb58b <|
  consChunk 288 0x800000000032ea6c80d3f53a800000000059ed26f215c04a80000000008aad6f71b80f5f <|
  consChunk 288 0x80000000000c9dbd97fb1257800000000027019109d5561d80000000000ee27fcfd86f21 <|
  consChunk 288 0x80000000001185db82225fb88000000000042d69e4a6816f800000000011f7bb503c0e45 <|
  consChunk 288 0x800000000005bd9fbaee3e7a80000000000674a0fee4d21780000000000699069b05601a <|
  consChunk 288 0x8000000000022a97591d922380000000000a4cb044f12ed080000000000318755c39534f <|
  consChunk 288 0x80000000000000c5837bb2678000000000025e2d3387b0198000000000033134d86d5feb <|
  0x800000000001c7f9b184dcd88000000000018ff540262f1c800000000000000089fb60ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2920` pass. -/
theorem node2920_first : firstCheck 2920 node2920 = true := by
  cega

/-- The fields `13` to `24` of the node `2920` pass. -/
theorem node2920_second : fieldsCheck 13 12 2920 node2920 = true := by
  cega

/-- The stored value of the node `2921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2921 : ℕ :=
  consChunk 288 0x7ffffffffffffec44f84206a7ffffffffffff92cd133bada7fffffffffffffbce52f04e2 <|
  consChunk 288 0x7ffffffffffffddb776d379480000000000000963f9339da8000000000000374cdeadd31 <|
  consChunk 288 0x80000000000000ef6740cb617ffffffffffffe8cb3967949800000000000003315585ef5 <|
  consChunk 288 0x7ffffffffffffec3e4041fa8800000000000001669c4d1d27fffffffffffff670dc8133f <|
  consChunk 288 0x800000000000004019ad20bc8000000000000074235f624f8000000000000011258865f9 <|
  consChunk 288 0x7fffffffffffffdc68aafe5f7fffffffffffff89559198818000000000000074a084c1e0 <|
  consChunk 288 0x7fffffffffffffb24c0f8c7b7fffffffffffffe53a563cd6800000000000004d0fe527fc <|
  consChunk 288 0x8000000000000012061041ca8000000000000056d36b413680000000000000467d9e7073 <|
  consChunk 288 0x800000001567695eabc7e3f1800000000a80f426e5fbde1b800000000000002e954d807b <|
  consChunk 288 0x80000000028e910de44559968000000003bb76bb1b72fdbc80000000070113bdcba28085 <|
  consChunk 288 0x80000000002cf414199bd87a8000000000efdc6e2e806acd80000000017e00cd14c6dad9 <|
  consChunk 288 0x8000000000340bc310073c4080000000005bdcf347b564ea80000000008d4dad65d26cac <|
  consChunk 288 0x80000000000cd6910ba7e86e800000000027ef3fec0a455380000000000f1d50948ad200 <|
  consChunk 288 0x800000000011de66499d6b338000000000044ef53588a9f28000000000124fbd665be209 <|
  consChunk 288 0x800000000005dd152ba840488000000000069060277a973a800000000006bf2fce21af6b <|
  consChunk 288 0x8000000000023cae32fef5fa80000000000a81b35f657ee680000000000339f154bbd8db <|
  consChunk 288 0x80000000000000caffce5f0a8000000000026f1ef2c84f6580000000000341f4f42f7256 <|
  0x800000000001caf9f881135480000000000195806bfa12b880000000000000008c29197c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2921` pass. -/
theorem node2921_first : firstCheck 2921 node2921 = true := by
  cega

/-- The fields `13` to `24` of the node `2921` pass. -/
theorem node2921_second : fieldsCheck 13 12 2921 node2921 = true := by
  cega

/-- The stored value of the node `2922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2922 : ℕ :=
  consChunk 288 0x7ffffffffffffede18a83e507ffffffffffff93e3fa9adb37fffffffffffff9f79601432 <|
  consChunk 288 0x7ffffffffffffddf36b3b49380000000000000865d64c0588000000000000370d1dee1f2 <|
  consChunk 288 0x80000000000000ea4f41c8137ffffffffffffe89f9fee7808000000000000029d4ad0aed <|
  consChunk 288 0x7ffffffffffffebdf2ea9f80800000000000000f2ac702337fffffffffffff695378543d <|
  consChunk 288 0x800000000000003bca5c67c580000000000000745f4c908780000000000000145b29ff34 <|
  consChunk 288 0x7fffffffffffffdb6247f2447fffffffffffff88de9496bb80000000000000787c9f665e <|
  consChunk 288 0x7fffffffffffffae6799365b7fffffffffffffe8c16c8743800000000000004d91567547 <|
  consChunk 288 0x800000000000000fc6e09c0780000000000000593a1d52a680000000000000470422c266 <|
  consChunk 288 0x8000000015d0baa98126548f800000000aacafe5083d3db2800000000000002fb0bfc26a <|
  consChunk 288 0x80000000029dacd171c7a81e8000000003cc45b2c02fac17800000000729e546f62ffbad <|
  consChunk 288 0x80000000002d7def449185468000000000f5771c32d7c992800000000184c4c0fe3c9599 <|
  consChunk 288 0x800000000035371797fcf26c80000000005dda244e2994be800000000090011757010d26 <|
  consChunk 288 0x80000000000d10d20c81baf2800000000028e374e84b7aa780000000000f58ae1f4d447b <|
  consChunk 288 0x800000000012390bd06a9171800000000004719514bc084e800000000012ab1af33d0c5c <|
  consChunk 288 0x800000000005fe184eb41ccf800000000006acc0e2926c66800000000006e631543ecc1b <|
  consChunk 288 0x8000000000024f53f835a4e580000000000ab7e71037d22e8000000000035ce218ac79f4 <|
  consChunk 288 0x80000000000000d0a9986dc7800000000002807e05d720a380000000000353765ca9622f <|
  0x800000000001ce051753640a8000000000019b295a38ee7180000000000000008e626f6c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2922` pass. -/
theorem node2922_first : firstCheck 2922 node2922 = true := by
  cega

/-- The fields `13` to `24` of the node `2922` pass. -/
theorem node2922_second : fieldsCheck 13 12 2922 node2922 = true := by
  cega

/-- The stored value of the node `2923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2923 : ℕ :=
  consChunk 288 0x7ffffffffffffef97c2cee1f7ffffffffffff951c6eda9457fffffffffffff806b310c91 <|
  consChunk 288 0x7ffffffffffffde386d503a3800000000000007584594fc1800000000000036c0bf2c5c6 <|
  consChunk 288 0x80000000000000e4c675ac077ffffffffffffe875a52dc8080000000000000200b646100 <|
  consChunk 288 0x7ffffffffffffeb7e97f7c9b800000000000000782fe52f17fffffffffffff6bd25c72a6 <|
  consChunk 288 0x800000000000003732dd087680000000000000748ab097038000000000000017b7e626ce <|
  consChunk 288 0x7fffffffffffffda56ada6777fffffffffffff8876c6752c800000000000007c76e596eb <|
  consChunk 288 0x7fffffffffffffaa5c90349e7fffffffffffffec7fae68cd800000000000004e0dccf6a6 <|
  consChunk 288 0x800000000000000d65c6f637800000000000005bb10802c3800000000000004785deea03 <|
  consChunk 288 0x80000000163d0a57ea630568800000000ad99e876d03b7d08000000000000030d0fdad4d <|
  consChunk 288 0x8000000002ad416cec54e47e8000000003dd8438b6be2acb800000000753fea6fa08924b <|
  consChunk 288 0x80000000002e09ebf131d6b78000000000fb3d08f3bcb6b280000000018bb6b2f726ce55 <|
  consChunk 288 0x8000000000366cdd4682847780000000005fe5304cbf9fc9800000000092c8774caeda83 <|
  consChunk 288 0x80000000000d4c8e1566f07e800000000029de64fd38582b80000000000f9494256a0c09 <|
  consChunk 288 0x80000000001295dcebea997a8000000000049551c53158e98000000000130a01ea015f0c <|
  consChunk 288 0x80000000000620c0f34dc338800000000006c9c848baac338000000000070e0fce8fd752 <|
  consChunk 288 0x800000000002628c5b0596f480000000000aef538738c49b8000000000038156d4b12228 <|
  consChunk 288 0x80000000000000d6828c4778800000000002924cb92b70d680000000000365c3b114d443 <|
  0x800000000001d11b55eda300800000000001a0f0f24e109c800000000000000090a7b04c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2923` pass. -/
theorem node2923_first : firstCheck 2923 node2923 = true := by
  cega

/-- The fields `13` to `24` of the node `2923` pass. -/
theorem node2923_second : fieldsCheck 13 12 2923 node2923 = true := by
  cega

/-- The stored value of the node `2924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2924 : ℕ :=
  consChunk 288 0x7fffffffffffff168d286c257ffffffffffff96783f1d62f7fffffffffffff5fa765d750 <|
  consChunk 288 0x7ffffffffffffde86f9d76078000000000000063a9274cf080000000000003667103c1c6 <|
  consChunk 288 0x80000000000000dec73fdb907ffffffffffffe84d6bbffbd8000000000000015b38dec76 <|
  consChunk 288 0x7ffffffffffffeb1c79ac6f07fffffffffffffff6dbb3ba17fffffffffffff6e8d1d0934 <|
  consChunk 288 0x80000000000000324fc92a378000000000000074a46eec10800000000000001b3d1566de <|
  consChunk 288 0x7fffffffffffffd94608739f7fffffffffffff881f2a65f1800000000000008090430b9a <|
  consChunk 288 0x7fffffffffffffa6298891777ffffffffffffff077a061b6800000000000004e84da226a <|
  consChunk 288 0x800000000000000ae141bc07800000000000005e386267188000000000000048026e444e <|
  consChunk 288 0x8000000016ac78ffe9ce0bd8800000000b07cd5e64ba87aa8000000000000031f6028d8d <|
  consChunk 288 0x8000000002bd544fb37e44e68000000003ef3773e394e36b80000000077f6e3f8f68971c <|
  consChunk 288 0x80000000002e982b6c22034a8000000001013027f3d9c53f800000000192d8f3f785357a <|
  consChunk 288 0x800000000037ada5c21f634c800000000061febf8356703f800000000095a4e0295b01bc <|
  consChunk 288 0x80000000000d89d2c2b2cebd80000000002ae059dca42f7280000000000fd105c0d0cb4e <|
  consChunk 288 0x800000000012f4f1a118223f800000000004ba3319301f3a8000000000136cae2908d553 <|
  consChunk 288 0x800000000006452c99c8344c800000000006e77b5946ea2880000000000736d4495ea2fc <|
  consChunk 288 0x800000000002765a8f7f2a7a80000000000b28048210dc75800000000003a75ecb2b4a84 <|
  consChunk 288 0x80000000000000dc8c6ecc01800000000002a48d0356716080000000000378e9049f8c73 <|
  0x800000000001d43ccdf1056f800000000001a6d7d82712a4800000000000000092f92c1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2924` pass. -/
theorem node2924_first : firstCheck 2924 node2924 = true := by
  cega

/-- The fields `13` to `24` of the node `2924` pass. -/
theorem node2924_second : fieldsCheck 13 12 2924 node2924 = true := by
  cega

/-- The stored value of the node `2925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2925 : ℕ :=
  consChunk 288 0x7fffffffffffff355ee9b2937ffffffffffff97f9469218a7fffffffffffff3d1a7db686 <|
  consChunk 288 0x7ffffffffffffdedf8b943d18000000000000050c08fa443800000000000035ff5f64af2 <|
  consChunk 288 0x80000000000000d84c2d7ba37ffffffffffffe827157fd33800000000000000ac76bc2d7 <|
  consChunk 288 0x7ffffffffffffeab8ced57ca7ffffffffffffff6e66b1c717fffffffffffff71862235ab <|
  consChunk 288 0x800000000000002d1dcdf74f8000000000000074ab5757bb800000000000001eebd9bb85 <|
  consChunk 288 0x7fffffffffffffd830b4ab267fffffffffffff87d8b278f18000000000000084c9c2a4f6 <|
  consChunk 288 0x7fffffffffffffa1ccf397297ffffffffffffff4abbc4939800000000000004ef604578e <|
  consChunk 288 0x800000000000000837c63c068000000000000060d048d1948000000000000048797cdd46 <|
  consChunk 288 0x80000000171f2abae997eae2800000000b374b20ea55983180000000000000331fda4cac <|
  consChunk 288 0x8000000002cdebad064056bf80000000040165869782c0b38000000007ac441d69a9599a <|
  consChunk 288 0x80000000002f28da9d1dbbb880000000010752c819cc07d380000000019a2e57f7ab3ec8 <|
  consChunk 288 0x800000000038fa1d53f6f6ae80000000006427a68d3f536980000000009897a4a993ba51 <|
  consChunk 288 0x80000000000dc8adea5c17d780000000002be9af97fd75168000000000100e0c7947fb42 <|
  consChunk 288 0x800000000013566855ca5d7d800000000004e0409ab49404800000000013d367bcf024ee <|
  consChunk 288 0x8000000000066b7dcfd4fef680000000000705df06e289dc800000000007608bab0a56b6 <|
  consChunk 288 0x8000000000028ac1520c01bb80000000000b6208e3e78a6c800000000003cf096ed65001 <|
  consChunk 288 0x80000000000000e2c918349f800000000002b7407d4ddce68000000000038cf3c04b34c7 <|
  0x800000000001d769d464fccd800000000001acdf0dcdc3a280000000000000009557356b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2925` pass. -/
theorem node2925_first : firstCheck 2925 node2925 = true := by
  cega

/-- The fields `13` to `24` of the node `2925` pass. -/
theorem node2925_second : fieldsCheck 13 12 2925 node2925 = true := by
  cega

/-- The stored value of the node `2926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2926 : ℕ :=
  consChunk 288 0x7fffffffffffff560531a50b7ffffffffffff99a170c1bb87fffffffffffff18b07c7014 <|
  consChunk 288 0x7ffffffffffffdf429e04b7b800000000000003cbf30ae3980000000000003588f81e829 <|
  consChunk 288 0x80000000000000d14fd25b977ffffffffffffe802c4429497fffffffffffffff414d3b04 <|
  consChunk 288 0x7ffffffffffffea5390fbd407fffffffffffffede87ffda97fffffffffffff74bfb1a4f9 <|
  consChunk 288 0x800000000000002799996f9b80000000000000749e25c63a8000000000000022c532e88b <|
  consChunk 288 0x7fffffffffffffd7173214457fffffffffffff87a448ee5d800000000000008924873818 <|
  consChunk 288 0x7fffffffffffff9d4525eeb87ffffffffffffff91e7e30c4800000000000004f60c6a61c <|
  consChunk 288 0x800000000000000567bc69eb800000000000006378c351388000000000000048eac184e6 <|
  consChunk 288 0x800000001795467d54cf6003800000000b68279b055ad49480000000000000344e9b6f6f <|
  consChunk 288 0x8000000002df0e498569895a8000000004141545c72bbafd8000000007da919364c9a366 <|
  consChunk 288 0x80000000002fbc2e43e537a280000000010da77986c5e2c78000000001a1ba0d1119e410 <|
  consChunk 288 0x80000000003a530291643ef280000000006660d857ffa3fd80000000009ba242d3f713a1 <|
  consChunk 288 0x80000000000e092dcd38a32680000000002cfacec52545558000000000104bb5d4b93e5f <|
  consChunk 288 0x800000000013ba63cac972398000000000050781d0cb919d8000000000143e7f15ca1087 <|
  consChunk 288 0x80000000000693dac4cddc8580000000000724f85338c0678000000000078b45528107ea <|
  consChunk 288 0x8000000000029fc308c93af580000000000b9d71afa84464800000000003f8669301d83a <|
  consChunk 288 0x80000000000000e93a750259800000000002ca686e330f2c800000000003a1f25bc1c6a5 <|
  0x800000000001daa2891a1aeb800000000001b307472fcdfb800000000000000097c2215a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2926` pass. -/
theorem node2926_first : firstCheck 2926 node2926 = true := by
  cega

/-- The fields `13` to `24` of the node `2926` pass. -/
theorem node2926_second : fieldsCheck 13 12 2926 node2926 = true := by
  cega

/-- The stored value of the node `2927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2927 : ℕ :=
  consChunk 288 0x7fffffffffffff789487c2ed7ffffffffffff9b72bfab5cb7ffffffffffffef2549990df <|
  consChunk 288 0x7ffffffffffffdfb0b17804e80000000000000279941c6c7800000000000035031e47237 <|
  consChunk 288 0x80000000000000c9cc9380187ffffffffffffe7e09b0ec287ffffffffffffff31b56b95a <|
  consChunk 288 0x7ffffffffffffe9ecb98a5cb7fffffffffffffe46f4a6be67fffffffffffff783c1c01b1 <|
  consChunk 288 0x8000000000000021bfbe5ae180000000000000747b82c9668000000000000026ca1d7078 <|
  consChunk 288 0x7fffffffffffffd5fa107f417fffffffffffff8782deda18800000000000008da1c035f6 <|
  consChunk 288 0x7fffffffffffff9890614c707ffffffffffffffdd277b6b6800000000000004fc4917587 <|
  consChunk 288 0x80000000000000026f79945f800000000000006631d0380a800000000000004955f3fe04 <|
  consChunk 288 0x80000000180ef52594be205e800000000b9a734238e20c4e8000000000000035825df4e5 <|
  consChunk 288 0x8000000002f0c335e10b9dd88000000004274dd54eb0346e80000000080a68b1961f1548 <|
  consChunk 288 0x800000000030525dd9bae53580000000011430e954f60f5b8000000001a97f643487c993 <|
  consChunk 288 0x80000000003bb91b607a7af7800000000068ab52b029d4ac80000000009ec6485ac27822 <|
  consChunk 288 0x80000000000e4b615914fd7080000000002e14245ae239768000000000108a0ff1a592b4 <|
  consChunk 288 0x80000000001421084dc6462c8000000000052ffe93b7b64c800000000014ae48080c8acf <|
  consChunk 288 0x800000000006be6b68c2c4ce80000000000744cc7471822a800000000007b7112fdd87d3 <|
  consChunk 288 0x800000000002b561f918a4cb80000000000bda509c66b38e8000000000042386a8751a62 <|
  consChunk 288 0x80000000000000efe286f944800000000002de05e8bb49fe800000000003b7f3fdaa32c3 <|
  0x800000000001dde72db32c2b800000000001b951682647ab80000000000000009a3a47cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2927` pass. -/
theorem node2927_first : firstCheck 2927 node2927 = true := by
  cega

/-- The fields `13` to `24` of the node `2927` pass. -/
theorem node2927_second : fieldsCheck 13 12 2927 node2927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
