/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0078
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `720` to `727` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `720` to `727`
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

* `node0720` to `node0727`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0720_first`, `_second` to `node0727_first`, `_second`: the two tests of a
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

/-- The stored value of the node `720`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0720 : ℕ :=
  consChunk 288 0x800000000000027c14c146c580000000000008acb831b513800000000000026d1457862a <|
  consChunk 288 0x80000000000001ce96be2c1a7ffffffffffffd0f1a5f06f7800000000000021935c456e6 <|
  consChunk 288 0x7ffffffffffffe9fef37b7fb7fffffffffffffb5dad616df8000000000000157abdabe47 <|
  consChunk 288 0x7fffffffffffffdfca4df842800000000000013dfc089db18000000000000168a1c03c60 <|
  consChunk 288 0x7ffffffffffffeb4ad4c222d7fffffffffffffdfb9c8fbfe800000000000008eef18048c <|
  consChunk 288 0x80000000000000b8edfec4a87fffffffffffff7fc4ad01557fffffffffffffe614a19552 <|
  consChunk 288 0x8000000000000058a749c0e88000000000000008311610457fffffffffffffa67e5b54c3 <|
  consChunk 288 0x8000000000000089b305475880000000000000734e7974367fffffffffffff422f8c5967 <|
  consChunk 288 0x8000000000edb1de9717d4f58000000003b7ccc313c91a2a8000000000000095880d7000 <|
  consChunk 288 0x800000000052434efc57d259800000000104325b66ea8ff780000000003309be30fd138d <|
  consChunk 288 0x80000000000e64e670b3f3b5800000000053d912edaba91680000000001b1fa4451c90b8 <|
  consChunk 288 0x800000000037c3e42cdc7d1e800000000017f56598c08efd80000000001ab14c3f69e147 <|
  consChunk 288 0x80000000000187b3630221b080000000000370ddcdc7160f80000000000990c55f92998b <|
  consChunk 288 0x80000000001ebd7c01d62a21800000000004759ccb42f474800000000022bce4a6ad862e <|
  consChunk 288 0x8000000000035b77099089d7800000000008c93a355da8e280000000000dd8adf427e8f3 <|
  consChunk 288 0x800000000004301c7f58764d80000000001164b6f6e5ff03800000000003550664bf0916 <|
  consChunk 288 0x800000000000008abdadff5b8000000000077a67e3cfcbbf800000000013e95cc996e369 <|
  0x8000000000013224016e9740800000000000915ab4d7fa9b8000000000000000b46c5b36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `720` pass. -/
theorem node0720_first : firstCheck 720 node0720 = true := by
  cega

/-- The fields `13` to `24` of the node `720` pass. -/
theorem node0720_second : fieldsCheck 13 12 720 node0720 = true := by
  cega

/-- The stored value of the node `721`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0721 : ℕ :=
  consChunk 288 0x800000000000027f50e7801780000000000008dc4d4d872b800000000000025e968965ee <|
  consChunk 288 0x80000000000001ccd93bdef37ffffffffffffcfbd2c7fe7a80000000000002165c7d1e6c <|
  consChunk 288 0x7ffffffffffffe91bd4910997fffffffffffffb9c05afa6280000000000001582c23cc58 <|
  consChunk 288 0x7fffffffffffffe4c27acb3c8000000000000141fa19b92980000000000001642c552902 <|
  consChunk 288 0x7ffffffffffffeb6ed102d9f7fffffffffffffdea0281c2e800000000000009aae5b4cd8 <|
  consChunk 288 0x80000000000000bcdc841ad37fffffffffffff7ac5d9d1a97fffffffffffffea1b0f9fae <|
  consChunk 288 0x800000000000005cde24035280000000000000137d44922d7fffffffffffffa47aed420f <|
  consChunk 288 0x800000000000008d834b0947800000000000006d6158545e7fffffffffffff4471b61557 <|
  consChunk 288 0x8000000000f0a9cada9dd6d68000000003b8fddfb8d3aab28000000000000099dc8b91e0 <|
  consChunk 288 0x800000000054f379f318f183800000000103d93b1f9895248000000000318261305cb8d9 <|
  consChunk 288 0x80000000000e243923b795988000000000540e3b35e455dc800000000019b9b40afe2e68 <|
  consChunk 288 0x80000000003868760bbbd06e8000000000169072c91a785f80000000001c3ad6e3e9b758 <|
  consChunk 288 0x80000000000189532813db87800000000003f7e2812c569c8000000000099ae0683e25c7 <|
  consChunk 288 0x80000000001f62de2c0d403b80000000000489ab236d439b800000000021862aff145e96 <|
  consChunk 288 0x80000000000350f2f0b3cfb5800000000008d97b0236998b80000000000e44309c740936 <|
  consChunk 288 0x800000000003bb7c5caaa477800000000010e831c6dbce898000000000038529e70b71c4 <|
  consChunk 288 0x800000000000008e5a87e0c2800000000007b60cd5a45eb58000000000144bedb2e4fa08 <|
  0x8000000000013289e07817df800000000000917003d6634b8000000000000000b773e4b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `721` pass. -/
theorem node0721_first : firstCheck 721 node0721 = true := by
  cega

/-- The fields `13` to `24` of the node `721` pass. -/
theorem node0721_second : fieldsCheck 13 12 721 node0721 = true := by
  cega

/-- The stored value of the node `722`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0722 : ℕ :=
  consChunk 288 0x8000000000000282a4f904a9800000000000090d087c0fb8800000000000024f45a402b7 <|
  consChunk 288 0x80000000000001cb0bd3d6ef7ffffffffffffce83ca2a09380000000000002132596ef48 <|
  consChunk 288 0x7ffffffffffffe836ccdafc37fffffffffffffbddb2be11a80000000000001585c8143ad <|
  consChunk 288 0x7fffffffffffffe9f983ad638000000000000145aa42ac74800000000000015f816491fd <|
  consChunk 288 0x7ffffffffffffeb988d0d7067fffffffffffffdd7647493980000000000000a67ea36f33 <|
  consChunk 288 0x80000000000000c07969a9137fffffffffffff75e881bcc97fffffffffffffee39365d0c <|
  consChunk 288 0x8000000000000060ea9d7849800000000000001f04db43587fffffffffffffa274526406 <|
  consChunk 288 0x8000000000000090ff67c92e8000000000000067346d7dbf7fffffffffffff471ab1d997 <|
  consChunk 288 0x8000000000f3ab403c8a2c038000000003ba39b84e1a17dc800000000000009de7c12402 <|
  consChunk 288 0x800000000057ace3bf9b620e800000000103749fc69e159c800000000030013d7b93c273 <|
  consChunk 288 0x80000000000de2770a58e5c2800000000054331ca97432d98000000000185e7aca36c49a <|
  consChunk 288 0x800000000038fb7f0edff2cd800000000015344db136e23180000000001dce143e429a1d <|
  consChunk 288 0x8000000000018ae13a56ddf38000000000048bd280fa6da3800000000009a805e8c4276b <|
  consChunk 288 0x80000000002005dc8c0fa00e800000000004a148694162908000000000204663301d499d <|
  consChunk 288 0x80000000000359b8515ae02f800000000008e9d0e133108d80000000000ea6b0be84bc5e <|
  consChunk 288 0x8000000000034cf5632f4468800000000010658f65abbebb800000000003b3ff05a43da3 <|
  consChunk 288 0x8000000000000092123a6cff800000000007eb02ef49a807800000000014a41aee0c2457 <|
  0x80000000000132f0261a55ef80000000000091855ada07ab8000000000000000ba83649a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `722` pass. -/
theorem node0722_first : firstCheck 722 node0722 = true := by
  cega

/-- The fields `13` to `24` of the node `722` pass. -/
theorem node0722_second : fieldsCheck 13 12 722 node0722 = true := by
  cega

/-- The stored value of the node `723`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0723 : ℕ :=
  consChunk 288 0x80000000000002860fb9c3a9800000000000093eef065c33800000000000023f1bef787b <|
  consChunk 288 0x80000000000001c92dad9fe97ffffffffffffcd459325e14800000000000020f8fe459a3 <|
  consChunk 288 0x7ffffffffffffe7500e717957fffffffffffffc22be3dcc480000000000001583c056498 <|
  consChunk 288 0x7fffffffffffffef6e919df080000000000001490a7ea353800000000000015aa0b976a3 <|
  consChunk 288 0x7ffffffffffffebc819580fc7fffffffffffffdc3bb3c02280000000000000b25bf6811c <|
  consChunk 288 0x80000000000000c3c22e43227fffffffffffff712fc541867ffffffffffffff26de1f5a7 <|
  consChunk 288 0x8000000000000064c9a81165800000000000002ac2f50ba67fffffffffffffa06aac0937 <|
  consChunk 288 0x8000000000000094225ae8958000000000000060ca2f76d87fffffffffffff4a2b169f86 <|
  consChunk 288 0x8000000000f6b5887ab5487d8000000003bb8241df2e2bed80000000000000a1a68ca03e <|
  consChunk 288 0x80000000005a6ee2fe6a8d638000000001030556cf7c5ea080000000002e85fd0cbcd988 <|
  consChunk 288 0x80000000000d9fc0cf19d38d80000000005447f57de6344c8000000000170e48bd4ef88f <|
  consChunk 288 0x8000000000397ca0b0b1acaf800000000013e1cbcfd6c0a580000000001f6a1d0f578f94 <|
  consChunk 288 0x8000000000018c5d9e2fe31c8000000000052bde790d53df800000000009b8a32e30aeb5 <|
  consChunk 288 0x800000000020a5e1e22ae19c800000000004bc7f375b738a80000000001efe9a5ebad12c <|
  consChunk 288 0x80000000000375ecbc9aa5bc800000000008fa3a7715b60c80000000000effc20b8a1368 <|
  consChunk 288 0x800000000002e531daadac5c80000000000fddc4e78d5bdc800000000003e11ff14673ee <|
  consChunk 288 0x8000000000000095e599b26080000000000818d3deda302f800000000014f11b013cecb5 <|
  0x8000000000013356d284486c800000000000919af74ceeb18000000000000000bd9adbd7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `723` pass. -/
theorem node0723_first : firstCheck 723 node0723 = true := by
  cega

/-- The fields `13` to `24` of the node `723` pass. -/
theorem node0723_second : fieldsCheck 13 12 723 node0723 = true := by
  cega

/-- The stored value of the node `724`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0724 : ℕ :=
  consChunk 288 0x80000000000002898f340194800000000000097205a9ecb0800000000000022e14367be5 <|
  consChunk 288 0x80000000000001c73d6e96f17ffffffffffffcc02a5e66e1800000000000020b9ac9504a <|
  consChunk 288 0x7ffffffffffffe667d41747f7fffffffffffffc6b2f196718000000000000157ca3fe435 <|
  consChunk 288 0x7ffffffffffffff5207d7cb2800000000000014c1924741d800000000000015589d2d9b2 <|
  consChunk 288 0x7ffffffffffffebfd87bd7567fffffffffffffdaeffac21680000000000000be42006ca6 <|
  consChunk 288 0x80000000000000c6b49af1127fffffffffffff6c9eae40e57ffffffffffffff6b7e7a118 <|
  consChunk 288 0x8000000000000068782b7aed8000000000000036b24bbce37fffffffffffff9e5e1cc52d <|
  consChunk 288 0x8000000000000096e74ac12a800000000000005a252f69187fffffffffffff4da34e4a03 <|
  consChunk 288 0x8000000000f9c7d253b5ddc88000000003bcd99fce0c689080000000000000a5160990ab <|
  consChunk 288 0x80000000005d38b8a295b9a98000000001028c43d87d205180000000002d1048619f1e18 <|
  consChunk 288 0x80000000000d5c374fad56cc8000000000544d154bea4610800000000015c96e8953789c <|
  consChunk 288 0x800000000039eb8db3fbe8af80000000001299bf92728f3d8000000000210dfa13d273d0 <|
  consChunk 288 0x8000000000018dc8a89d5df0800000000005d7264cd1e701800000000009cd25ae34c78a <|
  consChunk 288 0x80000000002142575f73d60d800000000004db55cefb27ae80000000001dafe77b13c03a <|
  consChunk 288 0x800000000003a593d5dcb4348000000000090ab7453d566280000000000f4f0ca38ac86e <|
  consChunk 288 0x80000000000284cf1b3f6c5380000000000f51d5cce148ba8000000000040c2b514a4882 <|
  consChunk 288 0x8000000000000099d58019d78000000000083f1ba5f2a47180000000001532362f2676d4 <|
  0x80000000000133bde505faf180000000000091b1142f085c8000000000000000c0b97550

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `724` pass. -/
theorem node0724_first : firstCheck 724 node0724 = true := by
  cega

/-- The fields `13` to `24` of the node `724` pass. -/
theorem node0724_second : fieldsCheck 13 12 724 node0724 = true := by
  cega

/-- The stored value of the node `725`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0725 : ℕ :=
  consChunk 288 0x800000000000028d215fdbbe80000000000009a6513da42e800000000000021c2920ec6d <|
  consChunk 288 0x80000000000001c539bd4d117ffffffffffffcabb227c656800000000000020745a76480 <|
  consChunk 288 0x7ffffffffffffe57e5a6facd7fffffffffffffcb70c14128800000000000015706cb4f65 <|
  consChunk 288 0x7ffffffffffffffb0e016270800000000000014ed49ba2f380000000000001503c44a86c <|
  consChunk 288 0x7ffffffffffffec38e7e89807fffffffffffffd992abbd6780000000000000ca2c55e3b7 <|
  consChunk 288 0x80000000000000c94e9ac6aa7fffffffffffff68384de87d7ffffffffffffffb160b8cec <|
  consChunk 288 0x800000000000006bf31e34d48000000000000042cd5f96b77fffffffffffff9c4eca1e6e <|
  consChunk 288 0x8000000000000099497ef2778000000000000053482f679a7fffffffffffff51837e8059 <|
  consChunk 288 0x8000000000fce1681c5291a78000000003be41b63f86b11c80000000000000a833825ebd <|
  consChunk 288 0x80000000006009ab01b1b3978000000001020a2d3079913080000000002b9fde3548d98c <|
  consChunk 288 0x80000000000d17fa05e8dc5280000000005442c5c486414180000000001490494705fc07 <|
  consChunk 288 0x80000000003a47ffeb0f3abb8000000000115cffc2c00b0e800000000022b8aeefc0062f <|
  consChunk 288 0x8000000000018f230453e8c28000000000068cbd5cc6c4fe800000000009e5f834283fa6 <|
  consChunk 288 0x800000000021daa301f4c179800000000004fdcdef07336e80000000001c5b6ff1e04e03 <|
  consChunk 288 0x800000000003e88ec0862a4d8000000000091b47be66caee80000000000f944a9a80d435 <|
  consChunk 288 0x8000000000022c5d18f3e51f80000000000ec2d3883d89ec80000000000434c633c7a9b7 <|
  consChunk 288 0x800000000000009de2ce8d848000000000085d887a6222f080000000001566c7d93995a4 <|
  0x80000000000134255c468fbf80000000000092b8f5865e1d8000000000000000c29cd26b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `725` pass. -/
theorem node0725_first : firstCheck 725 node0725 = true := by
  cega

/-- The fields `13` to `24` of the node `725` pass. -/
theorem node0725_second : fieldsCheck 13 12 725 node0725 = true := by
  cega

/-- The stored value of the node `726`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0726 : ℕ :=
  consChunk 288 0x8000000000000290c4d7bd6e80000000000009dbd761cb018000000000000209547ff0ee <|
  consChunk 288 0x80000000000001c321cdff0c7ffffffffffffc96f21547f280000000000002028f3febf4 <|
  consChunk 288 0x7ffffffffffffe493d8b6b5d7fffffffffffffd065e94d748000000000000155f0d28871 <|
  consChunk 288 0x800000000000000135ed628080000000000001513b0bbace800000000000014ab81ea381 <|
  consChunk 288 0x7ffffffffffffec7a438181c7fffffffffffffd8235a751b80000000000000d616bb6346 <|
  consChunk 288 0x80000000000000cb8e1018877fffffffffffff63ffdceded7fffffffffffffff86e50006 <|
  consChunk 288 0x800000000000006f37a04443800000000000004f0ea162237fffffffffffff9a3cde2e6b <|
  consChunk 288 0x800000000000009b445a2d49800000000000004c3639e20e7fffffffffffff55cb6fc9be <|
  consChunk 288 0x80000000010001e084f305fb8000000003bfbbcaa4d2069680000000000000aafc60f7ff <|
  consChunk 288 0x800000000062e11fef1399328000000001017f8f1eac8bf780000000002a34a557c61ac4 <|
  consChunk 288 0x80000000000cd325f4006eac800000000054293619bcc3e3800000000013634aa54f97c6 <|
  consChunk 288 0x80000000003a91af0ce16e098000000000102c6c2b576b7980000000002469459569e0db <|
  consChunk 288 0x800000000001906dae171e6b8000000000074baf8bc9129280000000000a0380a854dc92 <|
  consChunk 288 0x8000000000226e2647668c7080000000000523e46f18fecc80000000001b026ac75b9e2f <|
  consChunk 288 0x8000000000043e9c838b24fa8000000000092bed2952432b80000000000fcf459c25648b <|
  consChunk 288 0x800000000001dc5d8d973d4780000000000e31dc8eb694a78000000000045a9e0d19daca <|
  consChunk 288 0x80000000000000a20e6c9f5280000000000873daa481e3fa8000000000158e3fd5337d12 <|
  0x800000000001348d3693bfd280000000000093c3f65b2a208000000000000000c47d69b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `726` pass. -/
theorem node0726_first : firstCheck 726 node0726 = true := by
  cega

/-- The fields `13` to `24` of the node `726` pass. -/
theorem node0726_second : fieldsCheck 13 12 726 node0726 = true := by
  cega

/-- The stored value of the node `727`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0727 : ℕ :=
  consChunk 288 0x80000000000002947972d40f8000000000000a129f153e0c80000000000001f58eb213cb <|
  consChunk 288 0x80000000000001c0f5d9e9f67ffffffffffffc81eab5409a80000000000001fd752e1bc3 <|
  consChunk 288 0x7ffffffffffffe3a87a8ec3a7fffffffffffffd5935021ef800000000000015486a8f9b7 <|
  consChunk 288 0x80000000000000079754203780000000000001534a17b2c78000000000000144fe432f5e <|
  consChunk 288 0x7ffffffffffffecc19aea2ae7fffffffffffffd6a1a0b8b580000000000000e1fd611cf6 <|
  consChunk 288 0x80000000000000cd70b0e7ef7fffffffffffff5ff8d6db49800000000000000408c6d361 <|
  consChunk 288 0x800000000000007243123691800000000000005b709655877fffffffffffff982888dca5 <|
  consChunk 288 0x800000000000009cd355e1478000000000000044f2b4e8567fffffffffffff5a7a77c907 <|
  consChunk 288 0x800000000103293ed8a1cd878000000003c1484736a1b71380000000000000ad6e225f21 <|
  consChunk 288 0x800000000065beb0092f9ac5800000000100ec7fc034cc52800000000028ceb508b053d1 <|
  consChunk 288 0x80000000000c8dd54cd48322800000000054006dbb8c6e2680000000001242fb98d76d32 <|
  consChunk 288 0x80000000003ac84ace175ca180000000000f08ee79ca03118000000000261ed78c75797e <|
  consChunk 288 0x80000000000191a9e974891f8000000000081305f67191d980000000000a261ed2343111 <|
  consChunk 288 0x800000000022fc3db13d858a8000000000054d90b39d160c800000000019a62133fb83cc <|
  consChunk 288 0x800000000004a75b2b34a13e8000000000093ca957f6ac9580000000000fffd565d2e787 <|
  consChunk 288 0x8000000000019542bbbf639e80000000000da01ac27b470c8000000000047d6a7638c120 <|
  consChunk 288 0x80000000000000a65948af8c80000000000881e49735e038800000000015a823d7661230 <|
  0x80000000000134f57244dafe80000000000094cd97856b598000000000000000c66109cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `727` pass. -/
theorem node0727_first : firstCheck 727 node0727 = true := by
  cega

/-- The fields `13` to `24` of the node `727` pass. -/
theorem node0727_second : fieldsCheck 13 12 727 node0727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
