/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0314
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2608` to `2615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2608` to `2615`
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

* `node2608` to `node2615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2608_first`, `_second` to `node2615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2608 : ℕ :=
  consChunk 288 0x7fffffffffffffe58f893a217fffffffffffffcf3d90e21380000000000000101f1b83d2 <|
  consChunk 288 0x7ffffffffffffff1a234201b800000000000000f3226d49c800000000000001644bc6ded <|
  consChunk 288 0x80000000000000089c113a987ffffffffffffffb1c04da428000000000000008d1910a3e <|
  consChunk 288 0x7ffffffffffffffdc676a8388000000000000005324adfe77ffffffffffffffa58d7fc3b <|
  consChunk 288 0x80000000000000038f04bc25800000000000000277f35e0a7ffffffffffffffcf3457755 <|
  consChunk 288 0x8000000000000000ebcbf9297ffffffffffffffd78916d2f7fffffffffffffff995dc71f <|
  consChunk 288 0x8000000000000000888e6a697ffffffffffffffde5ea88658000000000000001ca2187f8 <|
  consChunk 288 0x80000000000000018a3e8cbe800000000000000041b916f58000000000000001c6e8be35 <|
  consChunk 288 0x800000000057842bd4a5fbfd8000000000a6a13c13b74e6b7ffffffffffffffff913a7f5 <|
  consChunk 288 0x8000000000085950ad772c28800000000010d2414e6427f58000000000181112f168c7a4 <|
  consChunk 288 0x800000000000dff61764c9c0800000000002d62fa6b16988800000000006d7c8ff75d0a6 <|
  consChunk 288 0x800000000000e1bc1ffbfb9a8000000000012ab2707140e380000000000276e31b42d26b <|
  consChunk 288 0x8000000000003633ff679d5f8000000000005b04882258ae8000000000002bbd4f6e756f <|
  consChunk 288 0x8000000000003b337a357df4800000000000018f213007d080000000000067db531e4961 <|
  consChunk 288 0x8000000000002420b1fb7e198000000000001ca58ff0f2338000000000000926039d89c6 <|
  consChunk 288 0x80000000000000a319fb11a78000000000001dce12cc12f3800000000000024d0bc025ff <|
  consChunk 288 0x80000000000000009971464e800000000000000eecc22c5c80000000000013d5fceb41bb <|
  0x800000000000a26658c0e96280000000000030a4ba79f0238000000000000000207d715f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2608` pass. -/
theorem node2608_first : firstCheck 2608 node2608 = true := by
  cega

/-- The fields `13` to `24` of the node `2608` pass. -/
theorem node2608_second : fieldsCheck 13 12 2608 node2608 = true := by
  cega

/-- The stored value of the node `2609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2609 : ℕ :=
  consChunk 288 0x7fffffffffffffe535162a1a7fffffffffffffce943335d880000000000000105856bf04 <|
  consChunk 288 0x7ffffffffffffff170107906800000000000000f6636a9578000000000000016922a0dfd <|
  consChunk 288 0x8000000000000008ba1a5fbc7ffffffffffffffb0a5c32da8000000000000008ef98cd00 <|
  consChunk 288 0x7ffffffffffffffdbe6a5e958000000000000005447ad55c7ffffffffffffffa4560c6db <|
  consChunk 288 0x80000000000000039bac04a38000000000000002806ced0a7ffffffffffffffce8fcb42a <|
  consChunk 288 0x8000000000000000eed5b5597ffffffffffffffd6fde69eb7fffffffffffffff98283eb2 <|
  consChunk 288 0x80000000000000008a69efc07ffffffffffffffdde5ac39c8000000000000001d0330c5e <|
  consChunk 288 0x80000000000000018faa13328000000000000000428a49f18000000000000001ccef2cf8 <|
  consChunk 288 0x800000000058a73b21b237578000000000a7c7b9bd1e5a947ffffffffffffffff91c10bd <|
  consChunk 288 0x80000000000875a732e029928000000000110b59e7d7f10c8000000000186228280bcc06 <|
  consChunk 288 0x800000000000e2ee95cda354800000000002dfdd09d960e0800000000006ef25fba7873e <|
  consChunk 288 0x800000000000e4c575dde7608000000000012eb4d59f9e4d8000000000027f54c384e985 <|
  consChunk 288 0x80000000000036e99e8e6e068000000000005c3f456491a38000000000002c58892af70e <|
  consChunk 288 0x8000000000003bfdad4dd6c88000000000000194030d1bb98000000000006944a12ac941 <|
  consChunk 288 0x800000000000249fd2c335688000000000001d050d25224480000000000009472f17d8f2 <|
  consChunk 288 0x80000000000000a4f140daea8000000000001e339e6be5da800000000000025476382a67 <|
  consChunk 288 0x80000000000000009bc137ff800000000000000f376718f78000000000001419cfdb3b67 <|
  0x800000000000a2c08712b87080000000000030d92a33c4da800000000000000020996299

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2609` pass. -/
theorem node2609_first : firstCheck 2609 node2609 = true := by
  cega

/-- The fields `13` to `24` of the node `2609` pass. -/
theorem node2609_second : fieldsCheck 13 12 2609 node2609 = true := by
  cega

/-- The stored value of the node `2610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2610 : ℕ :=
  consChunk 288 0x7fffffffffffffe4d92e20c37fffffffffffffcde84d475f8000000000000010929c429a <|
  consChunk 288 0x7ffffffffffffff13d0510ea800000000000000f9b32602c8000000000000016e0e2a5f5 <|
  consChunk 288 0x8000000000000008d8bd076a7ffffffffffffffaf86142ba80000000000000090e392a2d <|
  consChunk 288 0x7ffffffffffffffdb62a21fe8000000000000005570dcaeb7ffffffffffffffa317b6c82 <|
  consChunk 288 0x8000000000000003a89a8b5680000000000000028900e8d67ffffffffffffffcde737b45 <|
  consChunk 288 0x8000000000000000f1fd3c9e7ffffffffffffffd66fff8c37fffffffffffffff96fc3a98 <|
  consChunk 288 0x80000000000000008c4097fb7ffffffffffffffdd69d98498000000000000001d656de5c <|
  consChunk 288 0x8000000000000001952ccc8680000000000000004352b78c8000000000000001d312ed96 <|
  consChunk 288 0x800000000059cf05501e8a078000000000a8f1090da270427ffffffffffffffff92e9221 <|
  consChunk 288 0x80000000000892a233e3abe28000000000114599a18e4502800000000018b4d48c92c6ec <|
  consChunk 288 0x800000000000e5f794e0920d800000000002e9cdd63dc51c800000000007070d0344929b <|
  consChunk 288 0x800000000000e7e60d093d6f80000000000132d76ebd24c980000000000288011dd162b9 <|
  consChunk 288 0x80000000000037a142f8cdd68000000000005d856babc58d8000000000002cf9699b3837 <|
  consChunk 288 0x8000000000003ccd2d7ad4fd800000000000019894a789938000000000006ab925376ec5 <|
  consChunk 288 0x80000000000025233d5610408000000000001d6594736d7b800000000000096a51e2d688 <|
  consChunk 288 0x80000000000000a697dfa0ef8000000000001e9bc511f360800000000000025b971b1d71 <|
  consChunk 288 0x80000000000000009e1a3afd800000000000000f7c1255c4800000000000145f000f4213 <|
  0x800000000000a31aeee6b3c0800000000000310dd73f8caa800000000000000020b56f24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2610` pass. -/
theorem node2610_first : firstCheck 2610 node2610 = true := by
  cega

/-- The fields `13` to `24` of the node `2610` pass. -/
theorem node2610_second : fieldsCheck 13 12 2610 node2610 = true := by
  cega

/-- The stored value of the node `2611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2611 : ℕ :=
  consChunk 288 0x7fffffffffffffe47bf7cfde7fffffffffffffcd3a02f4318000000000000010cdc614fb <|
  consChunk 288 0x7ffffffffffffff1093149c2800000000000000fd0f8baa4800000000000001730c35c58 <|
  consChunk 288 0x8000000000000008f7de87087ffffffffffffffae61d96b180000000000000092d559e7c <|
  consChunk 288 0x7ffffffffffffffdadc1fb09800000000000000569f09fa57ffffffffffffffa1d3fb1e8 <|
  consChunk 288 0x8000000000000003b5c25e06800000000000000291b053e77ffffffffffffffcd3ba65f1 <|
  consChunk 288 0x8000000000000000f537b0e27ffffffffffffffd5dfdac807fffffffffffffff95d31438 <|
  consChunk 288 0x80000000000000008e1851757ffffffffffffffdcebc9b6b8000000000000001dc8dc367 <|
  consChunk 288 0x80000000000000019ac4612b8000000000000000441852108000000000000001d94ee050 <|
  consChunk 288 0x80000000005afb06d5b4bb158000000000aa1cf8c2e0972a7ffffffffffffffff94659c8 <|
  consChunk 288 0x800000000008b01e22fe2ecd80000000001180ca85a2b0fc80000000001908d0edca5289 <|
  consChunk 288 0x800000000000e90de967a021800000000002f3f0617dcf618000000000071f5f8974bc92 <|
  consChunk 288 0x800000000000eb1752d484c28000000000013710da77165380000000000290d8c318ba14 <|
  consChunk 288 0x800000000000385b0f21e1138000000000005ed3613875448000000000002d9e28369c76 <|
  consChunk 288 0x8000000000003da0a34dba30800000000000019d05e378ac8000000000006c35a4087a0d <|
  consChunk 288 0x80000000000025a9a546a8688000000000001dc739f73b20800000000000098eb03a7def <|
  consChunk 288 0x80000000000000a82981edbc8000000000001f05e23802a280000000000002629fe1b555 <|
  consChunk 288 0x8000000000000000a07c74dd800000000000000fbf07d4d080000000000014a54e4e36a8 <|
  0x800000000000a375851f5ba08000000000003142bc4b4c9e800000000000000020d19b03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2611` pass. -/
theorem node2611_first : firstCheck 2611 node2611 = true := by
  cega

/-- The fields `13` to `24` of the node `2611` pass. -/
theorem node2611_second : fieldsCheck 13 12 2611 node2611 = true := by
  cega

/-- The stored value of the node `2612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2612 : ℕ :=
  consChunk 288 0x7fffffffffffffe41da340f67fffffffffffffcc8981b95b800000000000001109a56d59 <|
  consChunk 288 0x7ffffffffffffff0d4bc03d880000000000000100760939d800000000000001781a0d39e <|
  consChunk 288 0x8000000000000009175ded557ffffffffffffffad39d123d80000000000000094ccaf691 <|
  consChunk 288 0x7ffffffffffffffda540b71e80000000000000057d0baf687ffffffffffffffa08cae775 <|
  consChunk 288 0x8000000000000003c312428680000000000000029a7c61d87ffffffffffffffcc8e5e812 <|
  consChunk 288 0x8000000000000000f877b4dc7ffffffffffffffd54e0df7c7fffffffffffffff94a4a252 <|
  consChunk 288 0x80000000000000008ff8644d7ffffffffffffffdc6c39ec98000000000000001e2d8ab84 <|
  consChunk 288 0x8000000000000001a06df0cd800000000000000044e266228000000000000001df9cb055 <|
  consChunk 288 0x80000000005c2a9993ea2cd28000000000ab4b42829fd67e7ffffffffffffffff95d74f6 <|
  consChunk 288 0x800000000008cdee413894dd800000000011bca8cf5bffd48000000000195dc37350f750 <|
  consChunk 288 0x800000000000ec2d93b32cc6800000000002fe2e79edb95c80000000000737f7412e4513 <|
  consChunk 288 0x800000000000ee510a7d5f738000000000013b555057e72680000000000299c868df74ff <|
  consChunk 288 0x80000000000039172c9643b180000000000060249e679b3a8000000000002e448a91ae21 <|
  consChunk 288 0x8000000000003e765f85cf4d80000000000001a1921e41bd8000000000006db6121267a8 <|
  consChunk 288 0x80000000000026316ae28fbb8000000000001e2a1602651180000000000009b35cbecb0c <|
  consChunk 288 0x80000000000000a9c808bc2b8000000000001f7126ea06348000000000000269cd867a5a <|
  consChunk 288 0x8000000000000000a2e80be58000000000000010054bd7fd80000000000014ec6bb40dd8 <|
  0x800000000000a3d04961efd98000000000003177d86d988d800000000000000020ede74d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2612` pass. -/
theorem node2612_first : firstCheck 2612 node2612 = true := by
  cega

/-- The fields `13` to `24` of the node `2612` pass. -/
theorem node2612_second : fieldsCheck 13 12 2612 node2612 = true := by
  cega

/-- The stored value of the node `2613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2613 : ℕ :=
  consChunk 288 0x7fffffffffffffe3be5ea7ca7fffffffffffffcbd6f540c78000000000000011460d57a0 <|
  consChunk 288 0x7ffffffffffffff09fcabac880000000000000103e4239258000000000000017d35146d8 <|
  consChunk 288 0x8000000000000009371b6ab77ffffffffffffffac0eb2bf680000000000000096c772bc4 <|
  consChunk 288 0x7ffffffffffffffd9cb49e55800000000000000590481ba17ffffffffffffff9f43966fa <|
  consChunk 288 0x8000000000000003d07991598000000000000002a36648df7ffffffffffffffcbe09d010 <|
  consChunk 288 0x8000000000000000fbb054447ffffffffffffffd4bb29a317fffffffffffffff9368fb75 <|
  consChunk 288 0x800000000000000091e7e46b7ffffffffffffffdbebe0dff8000000000000001e9388ae8 <|
  consChunk 288 0x8000000000000001a626bfb6800000000000000045b808ad8000000000000001e5f63ebf <|
  consChunk 288 0x80000000005d5d1b1ac06dae8000000000ac7b9b19b2fe847ffffffffffffffff96e1af4 <|
  consChunk 288 0x800000000008ebe678234969800000000011f8f1fa0326eb800000000019b3539a4f0e96 <|
  consChunk 288 0x800000000000ef52a2f10fe680000000000308723efaa65180000000000750ae8bae3113 <|
  consChunk 288 0x800000000000f18b189d4d338000000000013f9930a13bc2800000000002a2bd1855ced4 <|
  consChunk 288 0x80000000000039d5c466dea08000000000006174a8ffe7ff8000000000002eea601524e0 <|
  consChunk 288 0x8000000000003f4cb942cb9580000000000001a67340654e8000000000006f3674f54ce4 <|
  consChunk 288 0x80000000000026b8f57e7d048000000000001e8e408960cf80000000000009d76b6d4b63 <|
  consChunk 288 0x80000000000000ab941ee0158000000000001fdcc6ec91de80000000000002715b4c9240 <|
  consChunk 288 0x8000000000000000a55d27108000000000000010537cdff380000000000015340b1fb831 <|
  0x800000000000a42b45736d3980000000000031ad31b514088000000000000000210a507a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2613` pass. -/
theorem node2613_first : firstCheck 2613 node2613 = true := by
  cega

/-- The fields `13` to `24` of the node `2613` pass. -/
theorem node2613_second : fieldsCheck 13 12 2613 node2613 = true := by
  cega

/-- The stored value of the node `2614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2614 : ℕ :=
  consChunk 288 0x7fffffffffffffe35e4b72ee7fffffffffffffcb227c27ea800000000000001182dd17af <|
  consChunk 288 0x7ffffffffffffff06a78d06e800000000000001075809678800000000000001825b67223 <|
  consChunk 288 0x800000000000000956ff94907ffffffffffffffaae10379480000000000000098c411acd <|
  consChunk 288 0x7ffffffffffffffd94283b018000000000000005a394fba07ffffffffffffff9dfa0309f <|
  consChunk 288 0x8000000000000003ddebfdef8000000000000002ac6f12527ffffffffffffffcb334db58 <|
  consChunk 288 0x8000000000000000fed7def97ffffffffffffffd427984587fffffffffffffff921a3078 <|
  consChunk 288 0x800000000000000093ec29b17ffffffffffffffdb6b458898000000000000001efae325c <|
  consChunk 288 0x8000000000000001abecdeba8000000000000000469e8b958000000000000001ec5706c2 <|
  consChunk 288 0x80000000005e9212b93461208000000000adadc40fa132f77ffffffffffffffff973f2bc <|
  consChunk 288 0x80000000000909e53c73487f8000000000123573cb9f45b580000000001a093e3d5e0a4e <|
  consChunk 288 0x800000000000f27a195a652f80000000000312ab00a28fda8000000000076968e858b814 <|
  consChunk 288 0x800000000000f4bf512e881f80000000000143d399a4d1b5800000000002aba868dea69f <|
  consChunk 288 0x8000000000003a96f79fded880000000000062c012a0deb58000000000002f8dfea3ca36 <|
  consChunk 288 0x80000000000040226ca7ea6d80000000000001abd55fc46a80000000000070b3c631dfaf <|
  consChunk 288 0x800000000000273f0e57ceb38000000000001ef3cc93fedc80000000000009fa261e40d1 <|
  consChunk 288 0x80000000000000ada64b54198000000000002048262665848000000000000279760db439 <|
  consChunk 288 0x8000000000000000a7dbee128000000000000010acf8f39d800000000000157bf286e065 <|
  0x800000000000a486901a75c380000000000031e2d78166fa80000000000000002126ccd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2614` pass. -/
theorem node2614_first : firstCheck 2614 node2614 = true := by
  cega

/-- The fields `13` to `24` of the node `2614` pass. -/
theorem node2614_second : fieldsCheck 13 12 2614 node2614 = true := by
  cega

/-- The stored value of the node `2615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2615 : ℕ :=
  consChunk 288 0x7fffffffffffffe2fd7600447fffffffffffffca6c1f75788000000000000011c00804c4 <|
  consChunk 288 0x7ffffffffffffff034d0ee538000000000000010ad102bf4800000000000001878c51af3 <|
  consChunk 288 0x80000000000000097700ec077ffffffffffffffa9b0f55c38000000000000009ac1e6370 <|
  consChunk 288 0x7ffffffffffffffd8b9fe7908000000000000005b6eb51557ffffffffffffff9cb080d55 <|
  consChunk 288 0x8000000000000003eb6478548000000000000002b59774957ffffffffffffffca86d5775 <|
  consChunk 288 0x800000000000000101ea16f07ffffffffffffffd393853fb7fffffffffffffff90b59e14 <|
  consChunk 288 0x80000000000000009607a4377ffffffffffffffdaea9f9e08000000000000001f63a2ef1 <|
  consChunk 288 0x8000000000000001b1bfa8c5800000000000000047984ff18000000000000001f2bd2cff <|
  consChunk 288 0x80000000005fc94f0dcf743d8000000000aee19abee5f3777ffffffffffffffff96d0c9c <|
  consChunk 288 0x80000000000927db513584a380000000001272181415d72380000000001a5f654b629f84 <|
  consChunk 288 0x800000000000f5a29f3a1bf58000000000031cd114d9d34d80000000000782198de0dcf9 <|
  consChunk 288 0x800000000000f7eae2529d538000000000014800710d2012800000000002b483d06d0e33 <|
  consChunk 288 0x8000000000003b5ad979bbac8000000000006405420f9431800000000000302ea496e950 <|
  consChunk 288 0x80000000000040f6e551ca5680000000000001b1cd70c50d800000000000722ca51917fe <|
  consChunk 288 0x80000000000027c327fd06098000000000001f5ac4c86e888000000000000a1b36a38f74 <|
  consChunk 288 0x80000000000000b009dac05880000000000020b2fc807578800000000000028232a9e69e <|
  consChunk 288 0x8000000000000000aa64895180000000000000111360681280000000000015c408878324 <|
  0x800000000000a4e2333e40fa8000000000003218d03145608000000000000000214358a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2615` pass. -/
theorem node2615_first : firstCheck 2615 node2615 = true := by
  cega

/-- The fields `13` to `24` of the node `2615` pass. -/
theorem node2615_second : fieldsCheck 13 12 2615 node2615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
