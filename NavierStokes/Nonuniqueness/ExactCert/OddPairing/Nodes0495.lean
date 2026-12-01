/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0483
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3960` to `3967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3960` to `3967`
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

* `node3960` to `node3967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3960_first`, `_second` to `node3967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3960 : ℕ :=
  consChunk 288 0x7fffffffffffff0a944cc1b67ffffffffffffef6872c428580000000000001025359e4c0 <|
  consChunk 288 0x7fffffffffffff6aaf52c33480000000000000acdbf4700280000000000000cb1bc8143b <|
  consChunk 288 0x80000000000000659f590ccc7fffffffffffffd7130fc9ed800000000000007814827cfe <|
  consChunk 288 0x7fffffffffffffdcd110d560800000000000003c089dd5e47fffffffffffffaeeb213e36 <|
  consChunk 288 0x8000000000000028aef3ab27800000000000000fad10aa997fffffffffffffd188f1757b <|
  consChunk 288 0x8000000000000013150ec8b07fffffffffffffdf8c45d35b80000000000000023e70cebb <|
  consChunk 288 0x8000000000000001c981eea67fffffffffffffe6c456ffe78000000000000012f5089c6e <|
  consChunk 288 0x8000000000000013046b7b9a80000000000000009e5f1cb18000000000000018bea57825 <|
  consChunk 288 0x800000011a205252974bac17800000010af4a831d3b38ca77fffffffffffffff199ae188 <|
  consChunk 288 0x800000007831537f894bbc5380000000a58e10d909201fbe80000000f13702fff5c29a22 <|
  consChunk 288 0x8000000006cc3030ae163320800000003a66651385843ec48000000059f176ca32cf3eb2 <|
  consChunk 288 0x800000000ee3545e0e055505800000001af536af55a9c29e800000002a0c68c1a51186ea <|
  consChunk 288 0x8000000000f9502ee1e3905780000000090a31de5a684899800000000528d40db909d2a9 <|
  consChunk 288 0x80000000044ecdacf7f35b4480000000001a29db6092755c8000000006f160a9f7b9fb39 <|
  consChunk 288 0x8000000002c89f3defa70ff080000000016d17c015ab1dfd8000000001b33c073866485b <|
  consChunk 288 0x80000000001baa230b65f26680000000028d6e94534aea19800000000018f8cfab2ec148 <|
  consChunk 288 0x800000000000000003f903d280000000001721c5c30e671b800000000182a639a4591312 <|
  0x8000000000025deb99aac4fd8000000000025d9cd73acaaf80000000000000000084cc9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3960` pass. -/
theorem node3960_first : firstCheck 3960 node3960 = true := by
  cega

/-- The fields `13` to `24` of the node `3960` pass. -/
theorem node3960_second : fieldsCheck 13 12 3960 node3960 = true := by
  cega

/-- The stored value of the node `3961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3961 : ℕ :=
  consChunk 288 0x7fffffffffffff11d47ac5637ffffffffffffefe70f0800380000000000000fa97a131dc <|
  consChunk 288 0x7fffffffffffff6eead6e3c180000000000000a7e1ee6f8c80000000000000c52df59252 <|
  consChunk 288 0x8000000000000062da25e0f27fffffffffffffd834790d8f8000000000000074bcd4c201 <|
  consChunk 288 0x7fffffffffffffddb7c32e4f800000000000003a768027537fffffffffffffb11456051a <|
  consChunk 288 0x8000000000000027a22c72db800000000000000f2437ccbc7fffffffffffffd2b8aad02d <|
  consChunk 288 0x8000000000000012a98893857fffffffffffffe07441291a80000000000000024bd248bd <|
  consChunk 288 0x8000000000000001a460be5a7fffffffffffffe7687a21b7800000000000001258617cde <|
  consChunk 288 0x800000000000001276a90f008000000000000000856e403180000000000000180c443ee5 <|
  consChunk 288 0x800000011238de86007f4d8c80000001036afe34336562db7fffffffffffffff2e6405c2 <|
  consChunk 288 0x80000000750782fd5e1218a780000000a116bccadff2ada480000000ea90c51b18710abd <|
  consChunk 288 0x8000000006a188e3316e3d5f8000000038f33a61f348538f8000000057a3c98aeae51378 <|
  consChunk 288 0x800000000e8cf78c35f3a222800000001a551f61e004971680000000290a199d4d18cdec <|
  consChunk 288 0x8000000000f055fa5fd57bf28000000008d6e509f782520d80000000050ba6f4b396960a <|
  consChunk 288 0x800000000432be81d2684f02800000000018fcba266d01098000000006c8f1ba5eb00105 <|
  consChunk 288 0x8000000002b7870fcc7b55be80000000016137b7bab5988e8000000001a9dc0f199dc85a <|
  consChunk 288 0x800000000019aca9821c7a3a80000000027bf3b914056a5280000000001704739ede518c <|
  consChunk 288 0x800000000000000003d7e6b880000000001584dbe3a31e3880000000017796e2560599f2 <|
  0x8000000000025340aa0a063d80000000000252f33c6e9f0a8000000000000000008274e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3961` pass. -/
theorem node3961_first : firstCheck 3961 node3961 = true := by
  cega

/-- The fields `13` to `24` of the node `3961` pass. -/
theorem node3961_second : fieldsCheck 13 12 3961 node3961 = true := by
  cega

/-- The stored value of the node `3962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3962 : ℕ :=
  consChunk 288 0x7fffffffffffff1908b13f427fffffffffffff064c72e48980000000000000f2ea68e8bd <|
  consChunk 288 0x7fffffffffffff73224cbfc780000000000000a2edf55f6f80000000000000bf48b80fa8 <|
  consChunk 288 0x800000000000006015d7ae3d7fffffffffffffd955474ae58000000000000071675b85cf <|
  consChunk 288 0x7fffffffffffffde9f1060808000000000000038e3e229557fffffffffffffb33da00993 <|
  consChunk 288 0x800000000000002694ec7e74800000000000000e9d5e9bf97fffffffffffffd3e93309de <|
  consChunk 288 0x80000000000000123cabf6407fffffffffffffe15b79fdda800000000000000257646ea6 <|
  consChunk 288 0x800000000000000180b153d27fffffffffffffe80d00d8d88000000000000011bd6d2339 <|
  consChunk 288 0x8000000000000011e991082480000000000000006da29dd080000000000000175a81666a <|
  consChunk 288 0x800000010a5925f4e696044180000000fbe99f0fe9393c4d7fffffffffffffff42666db5 <|
  consChunk 288 0x8000000071ddd1e3befaac3c800000009ca13531adb0aa7380000000e3ef60c4c642c854 <|
  consChunk 288 0x800000000676b94b4518622280000000377eef8519455e108000000055554d61e2c2414d <|
  consChunk 288 0x800000000e36009573d7a41a8000000019b408fadb0f6097800000002806925cbac59d34 <|
  consChunk 288 0x8000000000e7834db6a9cf768000000008a33a76a29754098000000004ee3f4e6183f8e2 <|
  consChunk 288 0x800000000416abab0ed7036b800000000017e2f6cceaeb578000000006a04b1a5ae8b115 <|
  consChunk 288 0x8000000002a66b5d5593050a800000000155772eca9565a28000000001a0787f2d2be46b <|
  consChunk 288 0x800000000017c56b627a1ea980000000026a80e08ce94e8f80000000001528d047f31d3a <|
  consChunk 288 0x800000000000000003b735dc800000000013f7079cadfed280000000016c91d027d01335 <|
  0x80000000000248994bc0ab31800000000002484d3405913c800000000000000000801ce0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3962` pass. -/
theorem node3962_first : firstCheck 3962 node3962 = true := by
  cega

/-- The fields `13` to `24` of the node `3962` pass. -/
theorem node3962_second : fieldsCheck 13 12 3962 node3962 = true := by
  cega

/-- The stored value of the node `3963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3963 : ℕ :=
  consChunk 288 0x7fffffffffffff20303b41f87fffffffffffff0e18f6e97f80000000000000eb4c64b75a <|
  consChunk 288 0x7fffffffffffff7755381bb6800000000000009e0093face80000000000000b96cabfcb9 <|
  consChunk 288 0x800000000000005d52c79d4a7fffffffffffffda75570677800000000000006e147de63b <|
  consChunk 288 0x7fffffffffffffdf86d9411b800000000000003750f88ff57fffffffffffffb566b75dbe <|
  consChunk 288 0x8000000000000025875486a4800000000000000e188c9a547fffffffffffffd51a62882e <|
  consChunk 288 0x8000000000000011ce880e727fffffffffffffe241d846be8000000000000002612b40ee <|
  consChunk 288 0x80000000000000015e77561c7fffffffffffffe8b1d86e4e8000000000000011243aa6d4 <|
  consChunk 288 0x80000000000000115d364f0f800000000000000057000d9c8000000000000016a9715be6 <|
  consChunk 288 0x800000010281eec5fe38e36680000000f4714414fc9de24f7fffffffffffffff559e1e1f <|
  consChunk 288 0x800000006eb493f80c0875dc80000000982defa416edfcb880000000dd538125e7ac2cd9 <|
  consChunk 288 0x80000000064bc5604a4e584c800000003609a83d3e895cf68000000053063e3b8e5bb01f <|
  consChunk 288 0x800000000dde73e8a9b7eae4800000001911fe97308d30a9800000002701e91d6a52d052 <|
  consChunk 288 0x8000000000ded8aab1df289680000000086f336b4137fb0e8000000004d09e08f44e2df1 <|
  consChunk 288 0x8000000003fa976cbd5803d2800000000016dbaa2d99d2548000000006776e0417c7481c <|
  consChunk 288 0x8000000002954ccf4449e3ae800000000149d7b52d570cdd800000000197106492878c30 <|
  consChunk 288 0x800000000015f4f22d71c3078000000002591817aab4561e800000000013660d91a91c0f <|
  consChunk 288 0x80000000000000000396f3098000000000127908a8879e7780000000016198f4e0c5c849 <|
  0x8000000000023df40a5e674e8000000000023da94989e6f98000000000000000007dc499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3963` pass. -/
theorem node3963_first : firstCheck 3963 node3963 = true := by
  cega

/-- The fields `13` to `24` of the node `3963` pass. -/
theorem node3963_second : fieldsCheck 13 12 3963 node3963 = true := by
  cega

/-- The stored value of the node `3964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3964 : ℕ :=
  consChunk 288 0x7fffffffffffff274a6873567fffffffffffff15d5c4d47e80000000000000e3be43a8f0 <|
  consChunk 288 0x7fffffffffffff7b831fb3db80000000000000991a51983680000000000000b39a69e562 <|
  consChunk 288 0x800000000000005a914cd6f87fffffffffffffdb9485967b800000000000006ac4a09cc8 <|
  consChunk 288 0x7fffffffffffffe06eff46a98000000000000035bdf6f1cd7fffffffffffffb78f55a1de <|
  consChunk 288 0x800000000000002479848b8c800000000000000d95c8e8be7fffffffffffffd64c128696 <|
  consChunk 288 0x80000000000000115f2ba7bb7fffffffffffffe327449bfd8000000000000002692ac092 <|
  consChunk 288 0x80000000000000013db663337fffffffffffffe956eeb47480000000000000108cd8b915 <|
  consChunk 288 0x8000000000000010d1ab37c98000000000000000418a7e358000000000000015f927eeec <|
  consChunk 288 0x80000000fab3f718aad09f9180000000ed029f169f9589177fffffffffffffff6806f454 <|
  consChunk 288 0x800000006b8c18cc3a57cb768000000093bd5c5fae093d4b80000000d6bdca1f43766ead <|
  consChunk 288 0x800000000620b0cc4a8b293580000000349385d4111e3b7f8000000050b6d497589366d7 <|
  consChunk 288 0x800000000d8654fc2761094380000000186f09d1ef9993438000000025fc31f8aba695b2 <|
  consChunk 288 0x8000000000d656895936bc0680000000083ad06df84403198000000004b2c3af98e417a2 <|
  consChunk 288 0x8000000003de83cbdc29b4a1800000000015e5ccad5a432880000000064e5b18113b35d8 <|
  consChunk 288 0x8000000002842ba65ca3cb5680000000013e5ad24ad7b65780000000018da26a385d5fc8 <|
  consChunk 288 0x8000000000143b9e0a5602ad800000000247bb34cf5a9b0e800000000011bc30625d895c <|
  consChunk 288 0x8000000000000000037720098000000000110b7ef0840958800000000156ae20a685ca04 <|
  0x800000000002334e5b2846e18000000000023304f23b030d8000000000000000007b6c0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3964` pass. -/
theorem node3964_first : firstCheck 3964 node3964 = true := by
  cega

/-- The fields `13` to `24` of the node `3964` pass. -/
theorem node3964_second : fieldsCheck 13 12 3964 node3964 = true := by
  cega

/-- The stored value of the node `3965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3965 : ℕ :=
  consChunk 288 0x7fffffffffffff2e5685e18a7fffffffffffff1d8222327580000000000000dc40b76867 <|
  consChunk 288 0x7fffffffffffff7fab884e1b80000000000000943bb79ef180000000000000add28c9723 <|
  consChunk 288 0x8000000000000057d1c0436a7fffffffffffffdcb2afae478000000000000067782a2b3a <|
  consChunk 288 0x7fffffffffffffe1576300b780000000000000342b1244fa7fffffffffffffb9b732d60b <|
  consChunk 288 0x80000000000000236b9da738800000000000000d151a937f7fffffffffffffd77e1b0192 <|
  consChunk 288 0x8000000000000010eea668b17fffffffffffffe40ba6fb0980000000000000026f6772b8 <|
  consChunk 288 0x80000000000000011e71aa847fffffffffffffe9fc30c000800000000000000ff7560172 <|
  consChunk 288 0x800000000000001047022f1b80000000000000002d458099800000000000001549b949db <|
  consChunk 288 0x80000000f2effd9bb79fe44880000000e59e624710eea7c67fffffffffffffff799d05dd <|
  consChunk 288 0x800000006864b0f4f3f6ceed800000008f4fec995c3a7f2580000000d02ee07215b758c8 <|
  consChunk 288 0x8000000005f57f5274f100c180000000331caa60be09d61f800000004e6749f38668051f <|
  consChunk 288 0x800000000d2da775e458a4c08000000017cb34b288dee1aa8000000024f581b02324366c <|
  consChunk 288 0x8000000000cdfd57b7b7ec0c8000000008061209211168ff800000000494b0daabaa0320 <|
  consChunk 288 0x8000000003c272c6d98edfcd8000000000150040ebda322080000000062512e9eff064cb <|
  consChunk 288 0x80000000027307f46cb73fab800000000133020327f672078000000001842d0e69b86e96 <|
  consChunk 288 0x80000000001299a07adb33df8000000002366bf67de934a38000000000102b171e5bbeda <|
  consChunk 288 0x80000000000000000357bea680000000000faee419ff285580000000014bd30e4aabf103 <|
  0x80000000000228a54c6496c8800000000002285d3c597714800000000000000000791337

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3965` pass. -/
theorem node3965_first : firstCheck 3965 node3965 = true := by
  cega

/-- The fields `13` to `24` of the node `3965` pass. -/
theorem node3965_second : fieldsCheck 13 12 3965 node3965 = true := by
  cega

/-- The stored value of the node `3966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3966 : ℕ :=
  consChunk 288 0x7fffffffffffff3553d75bfc7fffffffffffff251d4ae67380000000000000d4d47aefe5 <|
  consChunk 288 0x7fffffffffffff83cdf00ca6800000000000008f6556aa7380000000000000a815b6e04a <|
  consChunk 288 0x80000000000000551480259e7fffffffffffffddcfaff8f080000000000000642f86d8e6 <|
  consChunk 288 0x7fffffffffffffe23fe29857800000000000003298834ba97fffffffffffffbbde02448b <|
  consChunk 288 0x80000000000000225dc3d37e800000000000000c9688d0157fffffffffffffd8b050ad3b <|
  consChunk 288 0x80000000000000107d09febc7fffffffffffffe4eee59a8f800000000000000273e6ed7a <|
  consChunk 288 0x800000000000000100ab7d917fffffffffffffeaa189ac50800000000000000f63c16558 <|
  consChunk 288 0x800000000000000fbd4e50ef80000000000000001a33cca980000000000000149b3ad533 <|
  consChunk 288 0x80000000eb36cb1f75aceb6980000000de4548faf1869fb77fffffffffffffff8a5d051c <|
  consChunk 288 0x80000000653eb3bae291115b800000008ae6196cd71762d480000000c9a772c525b23b29 <|
  consChunk 288 0x8000000005ca353ebe7698038000000031a53c55bbe5ae67800000004c17dd9e06d88238 <|
  consChunk 288 0x800000000cd47073396aa9218000000017268bcacb0a797e8000000023edf09864664339 <|
  consChunk 288 0x8000000000c5cd7a42ab79148000000007d0f9a8c50977aa80000000047666ac47076c87 <|
  consChunk 288 0x8000000003a66695d775d19080000000001429e1a011309f8000000005fb96a0dc9b1dca <|
  consChunk 288 0x800000000261e1e03ab0a9aa800000000127ceb932726c7380000000017aaee3741836d1 <|
  consChunk 288 0x8000000000110efbfb3a26a48000000002252c260ed6504580000000000eb27a442f2709 <|
  consChunk 288 0x80000000000000000338d0ab80000000000e6388f2ce5c728000000001410970e963eac3 <|
  0x8000000000021df62aed99338000000000021daf74b9e7ec80000000000000000076ba1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3966` pass. -/
theorem node3966_first : firstCheck 3966 node3966 = true := by
  cega

/-- The fields `13` to `24` of the node `3966` pass. -/
theorem node3966_second : fieldsCheck 13 12 3966 node3966 = true := by
  cega

/-- The stored value of the node `3967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3967 : ℕ :=
  consChunk 288 0x7fffffffffffff3c4192c0887fffffffffffff2ca66c4c1c80000000000000cd7a5733f8 <|
  consChunk 288 0x7fffffffffffff87e9cb0650800000000000008a97ca3e1180000000000000a26497a91d <|
  consChunk 288 0x800000000000005259f2ca017fffffffffffffdeeb5e110b8000000000000060eb2ba209 <|
  consChunk 288 0x7fffffffffffffe32858ad2a8000000000000031068868bd7fffffffffffffbe03703158 <|
  consChunk 288 0x8000000000000021501f40b3800000000000000c1a1b1fdf7fffffffffffffd9e28368da <|
  consChunk 288 0x80000000000000100a6b07ec7fffffffffffffe5d0e410f0800000000000000276b04ee6 <|
  consChunk 288 0x8000000000000000e464eec37fffffffffffffeb46e1aecf800000000000000ed22a2d14 <|
  consChunk 288 0x800000000000000f34a3c85f80000000000000000856d8ba8000000000000013edc3d599 <|
  consChunk 288 0x80000000e3893af611527fbf80000000d6f81f55854c074c7fffffffffffffff9a4495bc <|
  consChunk 288 0x80000000621a83ff025a602e80000000868069d9fcf4498e80000000c328417ae76f1a58 <|
  consChunk 288 0x80000000059ed7c5b32f5e2d80000000302d698cbaf7db3a8000000049c8d8d57a7c06f9 <|
  consChunk 288 0x800000000c7ab7a76d90b43d800000001681200c22c636838000000022e59d1b27e8ce80 <|
  consChunk 288 0x8000000000bdc74cba28955c80000000079b8a5fa60f172e800000000457e73da13b1779 <|
  consChunk 288 0x80000000038a61e45d5f27ad800000000013618f9ba762c38000000005d1e887d7c87de3 <|
  consChunk 288 0x800000000250b9e55a246ac380000000011cc259d3fabad780000000017126cd2e0beca7 <|
  consChunk 288 0x80000000000f9b8861d3f49c800000000213fdb6ae53e8dd80000000000d51f0d779de53 <|
  consChunk 288 0x8000000000000000031a57e180000000000d299706c2f73080000000013652ffbaf4ab8c <|
  0x800000000002133f16cceadc80000000000212f9bb609df88000000000000000007460b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3967` pass. -/
theorem node3967_first : firstCheck 3967 node3967 = true := by
  cega

/-- The fields `13` to `24` of the node `3967` pass. -/
theorem node3967_second : fieldsCheck 13 12 3967 node3967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
