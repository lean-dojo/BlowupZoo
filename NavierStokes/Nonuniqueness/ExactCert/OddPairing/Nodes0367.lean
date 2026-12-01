/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0355
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2936` to `2943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2936` to `2943`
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

* `node2936` to `node2943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2936_first`, `_second` to `node2943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2936 : ℕ :=
  consChunk 288 0x8000000000000115bb2a620a7ffffffffffffb49ae5d047a7ffffffffffffd314ba68dea <|
  consChunk 288 0x7ffffffffffffe5eb77cc3457fffffffffffff2c54ed3c6780000000000002cfba74bc09 <|
  consChunk 288 0x8000000000000069a2c0c0e37ffffffffffffe72ce0a62e97fffffffffffff64af82534c <|
  consChunk 288 0x7ffffffffffffe608461c33f7fffffffffffff75951b37077fffffffffffffa5a485dad1 <|
  consChunk 288 0x7fffffffffffffdb27b5a354800000000000006e7e6fd7c28000000000000053b547b681 <|
  consChunk 288 0x7fffffffffffffcb805c53ac7fffffffffffff8a94a6759180000000000000bcc513ac38 <|
  consChunk 288 0x7fffffffffffff652f89d3278000000000000035bd7116888000000000000051a20df01e <|
  consChunk 288 0x7fffffffffffffdf5a819dec8000000000000081b425a974800000000000004bb08f4fd2 <|
  consChunk 288 0x800000001d11fb9e701a8ba1800000000daa673a6215417a8000000000000041232daa34 <|
  consChunk 288 0x8000000003ae2102a7fa777d8000000004f04f57634014da800000000a09a616c06538fa <|
  consChunk 288 0x800000000036339a6a92736b800000000159c78fedd683038000000001fb4bd09d647f4d <|
  consChunk 288 0x80000000004b0f920f9c53ac800000000080cc1cb3fad76c8000000000c04b6d2b626729 <|
  consChunk 288 0x800000000010f7af6d3fa0618000000000399d73566f89ae800000000012d8fc9e5555f7 <|
  consChunk 288 0x80000000001845bd7675f230800000000006da5ca0ec97588000000000199d88c76ad9ca <|
  consChunk 288 0x800000000008b8437ed2b9488000000000088860e09df40b8000000000097682c1e121d8 <|
  consChunk 288 0x80000000000395ac99c65cd380000000000e47fe93c9962b80000000000603741706c445 <|
  consChunk 288 0x8000000000000136e2db0873800000000003a42db022d0f6800000000004b59254ffa0a7 <|
  0x800000000001fd8ecc8a91db800000000001f87be3ac287d8000000000000000b3055ea6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2936` pass. -/
theorem node2936_first : firstCheck 2936 node2936 = true := by
  cega

/-- The fields `13` to `24` of the node `2936` pass. -/
theorem node2936_second : fieldsCheck 13 12 2936 node2936 = true := by
  cega

/-- The stored value of the node `2937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2937 : ℕ :=
  consChunk 288 0x80000000000001511fee5b9e7ffffffffffffb895b48816a7ffffffffffffcf1b684e6fe <|
  consChunk 288 0x7ffffffffffffe6eef2d072f7fffffffffffff085c555a2c80000000000002ba368b8ebf <|
  consChunk 288 0x800000000000005b19296c0b7ffffffffffffe72b8ae23427fffffffffffff507e3f8b5e <|
  consChunk 288 0x7ffffffffffffe5926768d587fffffffffffff65e13c0e1d7fffffffffffffac96649c96 <|
  consChunk 288 0x7fffffffffffffd0eb80fadc800000000000006d2b83647f8000000000000059d6cf30c0 <|
  consChunk 288 0x7fffffffffffffca4a912b947fffffffffffff8b877c632980000000000000c2d290178d <|
  consChunk 288 0x7fffffffffffff5e593c5d7d800000000000003dc0e8646280000000000000519aea496a <|
  consChunk 288 0x7fffffffffffffda5c904aa380000000000000851cf8a18d800000000000004bbc307fcf <|
  consChunk 288 0x800000001db8a6dc2fb8d3b1800000000deeb91c57e9c77280000000000000427f22588c <|
  consChunk 288 0x8000000003c6fcbc1d29c6f680000000050a2cd627664e47800000000a4cc2546bc27554 <|
  consChunk 288 0x800000000036ee118a8ef21f800000000162dc87ab026c16800000000205e058dd2cd49d <|
  consChunk 288 0x80000000004d1dbb6efa8f19800000000083e8eb7d6bb0038000000000c4ae2203a04823 <|
  consChunk 288 0x8000000000114f244004002f80000000003b18ea342b29fa8000000000131ce9d17f8253 <|
  consChunk 288 0x800000000018cc53d5fc212a8000000000071175210bcd2a80000000001a4b636b48042b <|
  consChunk 288 0x80000000000900ca446121ca800000000008b1083d6e0665800000000009ae50bcaf8774 <|
  consChunk 288 0x800000000003b22f7bea958a80000000000e95f0cc153f6c8000000000064492b4185392 <|
  consChunk 288 0x800000000000014031d998e9800000000003bcbede1467c5800000000004d9233f298b7e <|
  0x80000000000202afcd56e418800000000002004e111ede2b8000000000000000b61755e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2937` pass. -/
theorem node2937_first : firstCheck 2937 node2937 = true := by
  cega

/-- The fields `13` to `24` of the node `2937` pass. -/
theorem node2937_second : fieldsCheck 13 12 2937 node2937 = true := by
  cega

/-- The stored value of the node `2938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2938 : ℕ :=
  consChunk 288 0x800000000000018fb29d20c97ffffffffffffbcd93c312077ffffffffffffcaee833dfab <|
  consChunk 288 0x7ffffffffffffe80649f4d077ffffffffffffee27e3660be80000000000002a2f2f8339d <|
  consChunk 288 0x800000000000004ba380b1857ffffffffffffe72ef61f35b7fffffffffffff3b46a4e097 <|
  consChunk 288 0x7ffffffffffffe51b45c61ba7fffffffffffff5561366b857fffffffffffffb3fc29874e <|
  consChunk 288 0x7fffffffffffffc61e2d70f3800000000000006baf296f6480000000000000603b69d96a <|
  consChunk 288 0x7fffffffffffffc9135c13b67fffffffffffff8ca140726280000000000000c90da1fe6d <|
  consChunk 288 0x7fffffffffffff5741ce89e5800000000000004630fd8c0680000000000000518491a336 <|
  consChunk 288 0x7fffffffffffffd51d273e6e80000000000000889863b686800000000000004bb962e58a <|
  consChunk 288 0x800000001e64ed78e651d091800000000e354ada3e2dbea78000000000000043dd38ef20 <|
  consChunk 288 0x8000000003e0bb13262dc132800000000524dbaf2ccb34e5800000000a9242a5f86a978b <|
  consChunk 288 0x800000000037ad1882cf512b80000000016c4105c3a068a1800000000210cdae1b9e95a6 <|
  consChunk 288 0x80000000004f4103387cb85f8000000000871efba9c3f47b8000000000c9385a6a8cca2c <|
  consChunk 288 0x800000000011a93e4a415b4a80000000003c9ff40a0625bf800000000013612a06fe433d <|
  consChunk 288 0x80000000001956b64292dbba8000000000074a438b287bc380000000001b014ac39b8e7a <|
  consChunk 288 0x8000000000094d492a94496c800000000008dac0bc555c33800000000009e7714a2d0724 <|
  consChunk 288 0x800000000003cf778b6dc3eb80000000000ee5dc4efd2b9f8000000000068865e840a9a0 <|
  consChunk 288 0x8000000000000149d470d350800000000003d5d94621ffbb800000000004fe7aa434d9ce <|
  0x8000000000020a6abeb1353f800000000002084d5bcca2e78000000000000000b93b22b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2938` pass. -/
theorem node2938_first : firstCheck 2938 node2938 = true := by
  cega

/-- The fields `13` to `24` of the node `2938` pass. -/
theorem node2938_second : fieldsCheck 13 12 2938 node2938 = true := by
  cega

/-- The stored value of the node `2939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2939 : ℕ :=
  consChunk 288 0x80000000000001d197b82a857ffffffffffffc16927b76b57ffffffffffffc68bbce429d <|
  consChunk 288 0x7ffffffffffffe9327807dfe7ffffffffffffebaa561ba938000000000000289d9346ead <|
  consChunk 288 0x800000000000003b36d4b8347ffffffffffffe7376f0f5687fffffffffffff24fe075515 <|
  consChunk 288 0x7ffffffffffffe4a2e9ba7187fffffffffffff440c5ffc757fffffffffffffbbda91dcd9 <|
  consChunk 288 0x7fffffffffffffbab950c639800000000000006a06e3eb3d8000000000000066e4fc1ad8 <|
  consChunk 288 0x7fffffffffffffc7db9064c07fffffffffffff8de418c81480000000000000cf77a708a6 <|
  consChunk 288 0x7fffffffffffff4fe6d0c367800000000000004f125a4bed80000000000000515df43b05 <|
  consChunk 288 0x7fffffffffffffcf99711b33800000000000008c26318282800000000000004ba74ff266 <|
  consChunk 288 0x800000001f17148743bf0680800000000e7e38724bad6a3580000000000000453d29f1e5 <|
  consChunk 288 0x8000000003fb6753153e8e508000000005406710361ce499800000000ada44787ecac276 <|
  consChunk 288 0x800000000038710767f67a06800000000175f9188c860cf080000000021c18ecefee866f <|
  consChunk 288 0x8000000000517aa01cef345880000000008a6fb7d011bf538000000000cdec75ebec7b24 <|
  consChunk 288 0x800000000012061979cb7c8780000000003e33268dfb7a3a800000000013a5c5465f47b8 <|
  consChunk 288 0x800000000019e518a4a4f93080000000000784d2dd03bee680000000001bbfc742678db3 <|
  consChunk 288 0x8000000000099e03d190e7a48000000000090593ba8049c780000000000a21f747b3945b <|
  consChunk 288 0x800000000003ed86f6f977cd80000000000f37d8b8f33b56800000000006cf077f0b07df <|
  consChunk 288 0x8000000000000153ce051972800000000003ef7d7c56689080000000000525b2d5722231 <|
  0x80000000000212529507649c800000000002107af1466f828000000000000000bc714725

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2939` pass. -/
theorem node2939_first : firstCheck 2939 node2939 = true := by
  cega

/-- The fields `13` to `24` of the node `2939` pass. -/
theorem node2939_second : fieldsCheck 13 12 2939 node2939 = true := by
  cega

/-- The stored value of the node `2940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2940 : ℕ :=
  consChunk 288 0x8000000000000216f5188c6f7ffffffffffffc6494b3b2927ffffffffffffc1f0b0fc8d8 <|
  consChunk 288 0x7ffffffffffffea7480b62187ffffffffffffe90bbfbc391800000000000026ed1dadf51 <|
  consChunk 288 0x8000000000000029c7dfa1b07ffffffffffffe745451971d7fffffffffffff0d997c4bb2 <|
  consChunk 288 0x7ffffffffffffe4295c1da2f7fffffffffffff31d9d551307fffffffffffffc436673757 <|
  consChunk 288 0x7fffffffffffffaeb65192828000000000000068300fb302800000000000006dd55ae10d <|
  consChunk 288 0x7fffffffffffffc6a42492907fffffffffffff8f5239ac5580000000000000d6120e956f <|
  consChunk 288 0x7fffffffffffff4845b626f4800000000000005869cc85e4800000000000005125ee36f8 <|
  consChunk 288 0x7fffffffffffffc9ce7986d5800000000000008fc6131a53800000000000004b852126af <|
  consChunk 288 0x800000001fcf652bb43b24b6800000000ec99f657b66d0f880000000000000469ea9c61b <|
  consChunk 288 0x8000000004170d6f6a5e345980000000055cdae16276f566800000000b24e6d13c16dd83 <|
  consChunk 288 0x8000000000393a3d9b271ff080000000018009103f32aa6e800000000227c7889f124512 <|
  consChunk 288 0x800000000053cbdab9ee038c80000000008ddca50643d3268000000000d2ccfbf3235a84 <|
  consChunk 288 0x80000000001265d31599360e80000000003fd321f6db63d2800000000013eac593b1592e <|
  consChunk 288 0x80000000001a77b2b0d5933e800000000007c12e5dfeba8380000000001c8769d9460a9b <|
  consChunk 288 0x800000000009f34205ac6919800000000009318af6c73e0780000000000a5df734a939d4 <|
  consChunk 288 0x8000000000040c5f8d162ab780000000000f8bff523f1c13800000000007189221ac7e10 <|
  consChunk 288 0x800000000000015e2223088e80000000000409aba2727f378000000000054ee7a6fa1271 <|
  0x8000000000021a688723237080000000000218d809db93028000000000000000bfba4999

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2940` pass. -/
theorem node2940_first : firstCheck 2940 node2940 = true := by
  cega

/-- The fields `13` to `24` of the node `2940` pass. -/
theorem node2940_second : fieldsCheck 13 12 2940 node2940 = true := by
  cega

/-- The stored value of the node `2941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2941 : ℕ :=
  consChunk 288 0x800000000000025ff25c653b7ffffffffffffcb7dac519307ffffffffffffbd1aded1bc8 <|
  consChunk 288 0x7ffffffffffffebcd75c57707ffffffffffffe64ab24da608000000000000251c4443650 <|
  consChunk 288 0x80000000000000174ac3869c7ffffffffffffe758cc001157ffffffffffffef50d9421d4 <|
  consChunk 288 0x7ffffffffffffe3aea7ddd867fffffffffffff1ec048e5057fffffffffffffcd14b72034 <|
  consChunk 288 0x7fffffffffffffa20e432adf800000000000006627e4a23c80000000000000750e70917e <|
  consChunk 288 0x7fffffffffffffc56e1b86ea7fffffffffffff90edf82eaa80000000000000dcde4b608e <|
  consChunk 288 0x7fffffffffffff405be0a78080000000000000623c5ecefb8000000000000050db4870e7 <|
  consChunk 288 0x7fffffffffffffc3b926d2fe800000000000009377abe378800000000000004b51f36faa <|
  consChunk 288 0x80000000208e2b9a5cdf3510800000000f179e483760cead8000000000000048015c88dc <|
  consChunk 288 0x800000000433b9b681b4d76880000000057a4356373fd051800000000b7249b85a589520 <|
  consChunk 288 0x80000000003a091c43dddf5480000000018a75553d0d5858800000000233df0de0c437ed <|
  consChunk 288 0x8000000000563601cca17d91800000000091674c42e25c148000000000d7dc7d46b619e7 <|
  consChunk 288 0x800000000012c88a17ac10d180000000004180875803ce208000000000143032fcbdb9e9 <|
  consChunk 288 0x80000000001b0ebcae23c362800000000007ff61f6ffebee80000000001d58c6af74e9a1 <|
  consChunk 288 0x80000000000a4d4dc6f93d428000000000095eb0c1921af880000000000a9b84e6d9ec2b <|
  consChunk 288 0x8000000000042c02f90cd01180000000000fe26968d7d6a88000000000076521966d81c4 <|
  consChunk 288 0x8000000000000168d48193c1800000000004246391f484918000000000057a360be35c3a <|
  0x80000000000222adbbce9d638000000000022165caefe65f8000000000000000c316b52c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2941` pass. -/
theorem node2941_first : firstCheck 2941 node2941 = true := by
  cega

/-- The fields `13` to `24` of the node `2941` pass. -/
theorem node2941_second : fieldsCheck 13 12 2941 node2941 = true := by
  cega

/-- The stored value of the node `2942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2942 : ℕ :=
  consChunk 288 0x80000000000002acb957f9f37ffffffffffffd10a8a6c2fa7ffffffffffffb807a281dbb <|
  consChunk 288 0x7ffffffffffffed3e7c6c8427ffffffffffffe365a9f82ea8000000000000232962321a3 <|
  consChunk 288 0x8000000000000003b2c478dc7ffffffffffffe7725db22807ffffffffffffedb4e13e437 <|
  consChunk 288 0x7ffffffffffffe332dbcbbd87fffffffffffff0ab5cfd11e7fffffffffffffd67b0b13f9 <|
  consChunk 288 0x7fffffffffffff94b9c042808000000000000063eb75db0c800000000000007c92621f3f <|
  consChunk 288 0x7fffffffffffffc43a6dd22e7fffffffffffff92b9ddb8f280000000000000e3ddc4adb5 <|
  consChunk 288 0x7fffffffffffff3826ad6e7c800000000000006c8f714fd080000000000000507cb9d95b <|
  consChunk 288 0x7fffffffffffffbd5634510680000000000000973a9dc42b800000000000004b0cc985bc <|
  consChunk 288 0x800000002153b62bbb23dc21800000000f68546559398b7d800000000000004964c9d3f2 <|
  consChunk 288 0x800000000451788c1d2df2b3800000000598ac892d49ecdd800000000bc28db5d479a7d4 <|
  consChunk 288 0x80000000003ade015c87e7b18000000001954241c063dc5e80000000024064ec06b00476 <|
  consChunk 288 0x800000000058ba5ff186513180000000009511257cdae8568000000000dd1d78dfc20d15 <|
  consChunk 288 0x8000000000132e5f84e6e0468000000000433befaf4c7768800000000014760fe8b21eeb <|
  consChunk 288 0x80000000001baa6c80806ebd8000000000083f7a786b005080000000001e34708960f067 <|
  consChunk 288 0x80000000000aac71910d63f68000000000098d102a816d3680000000000adab16b085d65 <|
  consChunk 288 0x8000000000044c730132ad118000000000103b2ecbb16f23800000000007b4d2f7b088fe <|
  consChunk 288 0x8000000000000173e9043dcd8000000000043fa50ed98440800000000005a7bbbe4b7ac2 <|
  0x8000000000022b23809f09b08000000000022a2582426c3f8000000000000000c68719cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2942` pass. -/
theorem node2942_first : firstCheck 2942 node2942 = true := by
  cega

/-- The fields `13` to `24` of the node `2942` pass. -/
theorem node2942_second : fieldsCheck 13 12 2942 node2942 = true := by
  cega

/-- The stored value of the node `2943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2943 : ℕ :=
  consChunk 288 0x80000000000002fd7676b7c57ffffffffffffd6f46618feb7ffffffffffffb2b42f3152d <|
  consChunk 288 0x7ffffffffffffeec8d1c7d737ffffffffffffe05b0845c9680000000000002112b311142 <|
  consChunk 288 0x7fffffffffffffeef20de3077ffffffffffffe7925bf2e237ffffffffffffec04dbc1db8 <|
  consChunk 288 0x7ffffffffffffe2b60c14fa57ffffffffffffef5afb606c37fffffffffffffe06f957c34 <|
  consChunk 288 0x7fffffffffffff86b0cb65df800000000000006177b1c0bb800000000000008463ac44ef <|
  consChunk 288 0x7fffffffffffffc309f7dd1d7fffffffffffff94b8b8cf8780000000000000eb11c9fce0 <|
  consChunk 288 0x7fffffffffffff2fa37ed95f800000000000007768ce314d800000000000005008e8f481 <|
  consChunk 288 0x7fffffffffffffb6a22e4667800000000000009b0e92b7ee800000000000004ab47ffa12 <|
  consChunk 288 0x80000000222054c640ea9f1b800000000fbbe18cb76072f0800000000000004ac852ba62 <|
  consChunk 288 0x800000000470563c8ae7b9498000000005b8223949bd4736800000000c15d381568fe28d <|
  consChunk 288 0x80000000003bb94477bc23448000000001a07407d504f9bf80000000024d5e513b8c96d5 <|
  consChunk 288 0x80000000005b5a3556dcf9e7800000000098db893eb0c9448000000000e2924a6007e187 <|
  consChunk 288 0x8000000000139776b53d3b0080000000004505e5a50c196e800000000014bc5676324218 <|
  consChunk 288 0x80000000001c4af3a46d32ba8000000000088185bdd95aad80000000001f1af5f5e9804f <|
  consChunk 288 0x80000000000b10f74c6656db800000000009bcb523b3b7d980000000000b1b8988b5a080 <|
  consChunk 288 0x8000000000046db1b7acc0ce8000000000109664bf17cdaf80000000000807c4d73d6e50 <|
  consChunk 288 0x800000000000017f63bd742f8000000000045b6ff71ff50d800000000005d7970a54dd85 <|
  0x80000000000233cb54c4eba2800000000002336c7eb47e268000000000000000ca0c0c74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2943` pass. -/
theorem node2943_first : firstCheck 2943 node2943 = true := by
  cega

/-- The fields `13` to `24` of the node `2943` pass. -/
theorem node2943_second : fieldsCheck 13 12 2943 node2943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
