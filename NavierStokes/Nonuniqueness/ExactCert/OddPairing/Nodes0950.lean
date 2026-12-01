/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0938
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7600` to `7607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7600` to `7607`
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

* `node7600` to `node7607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7600_first`, `_second` to `node7607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7600 : ℕ :=
  consChunk 288 0x7fffffffffffffc540125fa27ffffffffffffff89ca17a3a7fffffffffffffb3af3abfec <|
  consChunk 288 0x7ffffffffffffffa9c0909a280000000000000220861df7b8000000000000041f4853887 <|
  consChunk 288 0x800000000000001633f2e7977ffffffffffffffabfa57c7380000000000000057a7172e7 <|
  consChunk 288 0x7ffffffffffffffd405523e4800000000000000b4737311d7fffffffffffffe56b44adc1 <|
  consChunk 288 0x7ffffffffffffffe45433c0f800000000000000726c3e9038000000000000004b2c925ca <|
  consChunk 288 0x80000000000000066882fa9c7ffffffffffffffa5ac9ab537ffffffffffffff7c209766f <|
  consChunk 288 0x7ffffffffffffff7da07850d7ffffffffffffff49086b1f1800000000000000375f3d512 <|
  consChunk 288 0x7fffffffffffffff9dcdf5fe8000000000000000698577db80000000000000054975bba6 <|
  consChunk 288 0x80000005e330ee31401bdac480000006686dc205f87a876a7ffffffffffffff984d2295c <|
  consChunk 288 0x8000000121745ff5e194c30f800000021bb7c431a89ec0cb800000041bf691ca316ad243 <|
  consChunk 288 0x800000000bc871b88312d29a8000000067da4616f486f5a580000000ae377099c9ee2be4 <|
  consChunk 288 0x800000001724053590958aca800000002e95f8caa5bd5e88800000004c8cfb579ea2d0dc <|
  consChunk 288 0x80000000082c6e661fc6eb8d800000000ba5b47a904f90c180000000068c41459e75aee5 <|
  consChunk 288 0x800000000895d51128086b6e8000000000908a686a3cb022800000000a61c4d7be7ab24f <|
  consChunk 288 0x8000000003f5788e45996ea580000000029a51454a3ca6398000000001b368f09f2df3ef <|
  consChunk 288 0x80000000001d37bf3f505cec8000000003e801395809914580000000001d879b5ecd50ce <|
  consChunk 288 0x800000000000000076bf0a898000000000371ff4feffe86380000000028b865f1b4ea33d <|
  0x80000000000a25bd0f68763b80000000000a24f3ac69f2558000000000000000040af641

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7600` pass. -/
theorem node7600_first : firstCheck 7600 node7600 = true := by
  cega

/-- The fields `13` to `24` of the node `7600` pass. -/
theorem node7600_second : fieldsCheck 13 12 7600 node7600 = true := by
  cega

/-- The stored value of the node `7601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7601 : ℕ :=
  consChunk 288 0x7fffffffffffffce7b5e12b98000000000000002726294fe7fffffffffffffab3b0d8d1b <|
  consChunk 288 0x7ffffffffffffffe04a36b7f800000000000001d59b21f19800000000000003b0fae1b2c <|
  consChunk 288 0x80000000000000135ba81c9e7ffffffffffffffbd9a0333380000000000000028f4e1db5 <|
  consChunk 288 0x7ffffffffffffffdbab2f1b6800000000000000a25cfd2227fffffffffffffe77fc2ee16 <|
  consChunk 288 0x7ffffffffffffffd52e21a5f80000000000000064f88a3648000000000000005652617e9 <|
  consChunk 288 0x8000000000000005adf0ad5b7ffffffffffffffb54258a277ffffffffffffff7d146ffa5 <|
  consChunk 288 0x7ffffffffffffff7c61e66227ffffffffffffff549d0dba480000000000000030e1f021f <|
  consChunk 288 0x7fffffffffffffff57c0c8d08000000000000000028c323a8000000000000004e1ee335d <|
  consChunk 288 0x80000005e521056d8764bea880000006691940d0cf91b6297ffffffffffffff9dfb07fbf <|
  consChunk 288 0x8000000122df55f3eecc6f08800000021de05ecc72eed3e1800000041e95ac60948fa888 <|
  consChunk 288 0x800000000bcd8561415b02fc8000000068122776e8ba595380000000aeeb8cd86a804ef4 <|
  consChunk 288 0x800000001745c765f2b2bbd7800000002ec0395b1754c2ab800000004ca920e6d98e805e <|
  consChunk 288 0x80000000083139c0cdcaefb2800000000bb494d05f57400b8000000006975f7e3570e772 <|
  consChunk 288 0x80000000089e99d41543c587800000000092d5e8690d1bc8800000000a684c9f4b026f64 <|
  consChunk 288 0x8000000003f7775e044e417280000000029f29c3454f590e8000000001b0088ecf919461 <|
  consChunk 288 0x80000000001beda3ec63a1da8000000003eb4e7c6fc9c3db80000000001d6f89c931c266 <|
  consChunk 288 0x800000000000000074c9db8b8000000000361d0425c1ac1280000000028d1f8cbfa0c81f <|
  0x80000000000a286b0656c8c380000000000a27a40ffcdabb800000000000000003fe3d5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7601` pass. -/
theorem node7601_first : firstCheck 7601 node7601 = true := by
  cega

/-- The fields `13` to `24` of the node `7601` pass. -/
theorem node7601_second : fieldsCheck 13 12 7601 node7601 = true := by
  cega

/-- The stored value of the node `7602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7602 : ℕ :=
  consChunk 288 0x7fffffffffffffd78f751866800000000000000c1781fba07fffffffffffffa2f696f164 <|
  consChunk 288 0x80000000000000015f9ec76b8000000000000018b9f577c8800000000000003442e2beee <|
  consChunk 288 0x80000000000000108f83a0c87ffffffffffffffcee62a45c7fffffffffffffffb272aabf <|
  consChunk 288 0x7ffffffffffffffe33e32c338000000000000009066a20887fffffffffffffe98ebc4f16 <|
  consChunk 288 0x7ffffffffffffffc674fc99a80000000000000057b2ba99980000000000000061366cb52 <|
  consChunk 288 0x8000000000000004f6e0fafb7ffffffffffffffc4902be7b7ffffffffffffff7e248de29 <|
  consChunk 288 0x7ffffffffffffff7b59933917ffffffffffffff603321c698000000000000002a7fcdcee <|
  consChunk 288 0x7fffffffffffffff1407705e7fffffffffffffff9f1cd4c880000000000000047a2e2154 <|
  consChunk 288 0x80000005e703c52470d479488000000669b6616bee489b127ffffffffffffffa3af8688f <|
  consChunk 288 0x80000001244999714cc007de80000002200592d9b50058a180000004212c1e364eced8d0 <|
  consChunk 288 0x800000000bd28eba7b20e008800000006849fae89204154c80000000af9fd10d6cf134fb <|
  consChunk 288 0x8000000017675811cbf31f49800000002ee98ee60fb16ce9800000004cc4624226f38798 <|
  consChunk 288 0x800000000835e4c5adfeb17a800000000bc39d219b3c16a98000000006a284044046ca76 <|
  consChunk 288 0x8000000008a76700de400fe080000000009522a55c4cb084800000000a6efe0f7fe35449 <|
  consChunk 288 0x8000000003f93847ab4312858000000002a4199da79b9ba88000000001aca24ccd3b17e5 <|
  consChunk 288 0x80000000001ab32461a629158000000003ee82a4369d91e380000000001d5d1d78750680 <|
  consChunk 288 0x800000000000000072deda278000000000350b48d873d1e580000000028ebe9b0d45c591 <|
  0x80000000000a2b01276f1e1980000000000a2a3c919ff488800000000000000003f19c50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7602` pass. -/
theorem node7602_first : firstCheck 7602 node7602 = true := by
  cega

/-- The fields `13` to `24` of the node `7602` pass. -/
theorem node7602_second : fieldsCheck 13 12 7602 node7602 = true := by
  cega

/-- The stored value of the node `7603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7603 : ℕ :=
  consChunk 288 0x7fffffffffffffe07c2553ab80000000000000158bf66cc27fffffffffffff9ae1c5bb3b <|
  consChunk 288 0x8000000000000004ace05017800000000000001429674d8d800000000000002d8e6b8520 <|
  consChunk 288 0x800000000000000dcfb12a3e7ffffffffffffffdfde4c56f7ffffffffffffffce3eeab0f <|
  consChunk 288 0x7ffffffffffffffeabdf90088000000000000007e924bb5e7fffffffffffffeb97f4e4fc <|
  consChunk 288 0x7ffffffffffffffb828391bc8000000000000004a9b0ba0d8000000000000006bd97ffa1 <|
  consChunk 288 0x80000000000000044377933d7ffffffffffffffd394e79b77ffffffffffffff7f50d14e5 <|
  consChunk 288 0x7ffffffffffffff7a85c97507ffffffffffffff6bc72666e80000000000000024389e169 <|
  consChunk 288 0x7ffffffffffffffed283265c7fffffffffffffff3f429b0a8000000000000004123cb88f <|
  consChunk 288 0x80000005e8d90a2b16453a4c800000066a450c9f72c8a04a7ffffffffffffffa967dd20a <|
  consChunk 288 0x8000000125b31e48d569907c80000002222748654f975e7c8000000423b9c2c0c7115b10 <|
  consChunk 288 0x800000000bd78de779bb7421800000006881c074d6d0ccd280000000b054394180b22677 <|
  consChunk 288 0x800000001788b377ca727123800000002f11f5c1867121b7800000004cdec09270079a1d <|
  consChunk 288 0x80000000083a6f0da07fb8b8800000000bd2ccb1743de37c8000000006adadf4afa8e2a1 <|
  consChunk 288 0x8000000008b03d693eaeba13800000000097700b406ab7a2800000000a75d92a2769cbdc <|
  consChunk 288 0x8000000003fabbea6986d56d8000000002a920e0c2e1a0a08000000001a937e5a17aa4f8 <|
  consChunk 288 0x80000000001988df0210d3148000000003f19bf114fff2e780000000001d4fb867d46fdd <|
  consChunk 288 0x800000000000000070fdd790800000000033ebde43505eb7800000000290630cbb64ab60 <|
  0x80000000000a2d7f7ba6c47880000000000a2cbd3a7105ab800000000000000003e512fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7603` pass. -/
theorem node7603_first : firstCheck 7603 node7603 = true := by
  cega

/-- The fields `13` to `24` of the node `7603` pass. -/
theorem node7603_second : fieldsCheck 13 12 7603 node7603 = true := by
  cega

/-- The stored value of the node `7604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7604 : ℕ :=
  consChunk 288 0x7fffffffffffffe941717613800000000000001ecfeee3797fffffffffffff92fc535e7b <|
  consChunk 288 0x8000000000000007ec6e2269800000000000000fa81d50f98000000000000026f2648822 <|
  consChunk 288 0x800000000000000b1c43d0967fffffffffffffff08282aaf7ffffffffffffffa23b61abe <|
  consChunk 288 0x7fffffffffffffff22a9ff698000000000000006ce10315b7fffffffffffffed9b4482f8 <|
  consChunk 288 0x7ffffffffffffffaa46941168000000000000003db17df61800000000000000763d1d851 <|
  consChunk 288 0x800000000000000393d0d1fe7ffffffffffffffe24ff75647ffffffffffffff8098fa3ec <|
  consChunk 288 0x7ffffffffffffff79e4cd2d97ffffffffffffff7756158a38000000000000001e0be6c5d <|
  consChunk 288 0x7ffffffffffffffe931069147ffffffffffffffee307b6e88000000000000003aa1bcb3c <|
  consChunk 288 0x80000005eaa0d6f687344f0e800000066ac54d9fbe533b497ffffffffffffffaf214b387 <|
  consChunk 288 0x80000001271be557b728f01b8000000224457c3aff7e5f7f80000004263e960ebcf17c21 <|
  consChunk 288 0x800000000bdc83ca42d90d0d8000000068b97e3fee86853e80000000b108ca5421514c0c <|
  consChunk 288 0x8000000017a9d795cf02cff0800000002f396dee98b13982800000004cf8424594390351 <|
  consChunk 288 0x80000000083ed84b027475c9800000000be2239ee964d5a08000000006b8dcebec309785 <|
  consChunk 288 0x8000000008b91e54660032e7800000000099bd77ea8425fe800000000a7cdea02eb3bf07 <|
  consChunk 288 0x8000000003fc0382008235758000000002ae3fabc4e139298000000001a5cb5323fd3955 <|
  consChunk 288 0x8000000000186f4de0a89fec8000000003f498ffc5a2d55980000000001d46b833e36bd7 <|
  consChunk 288 0x80000000000000006f26a5c9800000000032bfdf8c25dd6f8000000002920c7be73a9ba3 <|
  0x80000000000a2fe610e6a08d80000000000a2f261880f80d800000000000000003d8a138

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7604` pass. -/
theorem node7604_first : firstCheck 7604 node7604 = true := by
  cega

/-- The fields `13` to `24` of the node `7604` pass. -/
theorem node7604_second : fieldsCheck 13 12 7604 node7604 = true := by
  cega

/-- The stored value of the node `7605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7605 : ℕ :=
  consChunk 288 0x7ffffffffffffff1df94c6888000000000000027e3d63b4f7fffffffffffff8b45c0a44b <|
  consChunk 288 0x800000000000000b1e72c44a800000000000000b3603f74f80000000000000206eba0400 <|
  consChunk 288 0x80000000000000087532dd8180000000000000000d392fc87ffffffffffffff7719e26d7 <|
  consChunk 288 0x7fffffffffffffff984e0c628000000000000005b52c932b7fffffffffffffef9899a6ed <|
  consChunk 288 0x7ffffffffffffff9ccdf785b80000000000000030f5dcaab80000000000000080639ebe2 <|
  consChunk 288 0x8000000000000002e8003ded7fffffffffffffff0c16bb807ffffffffffffff81fc98101 <|
  consChunk 288 0x7ffffffffffffff7974ec99e7ffffffffffffff82dd7868f80000000000000017f8f1df3 <|
  consChunk 288 0x7ffffffffffffffe5586fe107ffffffffffffffe8a76472c800000000000000341c749a6 <|
  consChunk 288 0x80000005ec5b4e198dcfdb9f800000066b374d248dbedd567ffffffffffffffb4d905e13 <|
  consChunk 288 0x800000012883fa18a6fce8df8000000226603ca487a2028d8000000428bab0187bef2fad <|
  consChunk 288 0x800000000be171e205e8cd8e8000000068f13f5a1059ca8380000000b1bd9025d24c176c <|
  consChunk 288 0x8000000017cac3e1eb8cef1c800000002f5ffaa112d8f7b0800000004d10f243d007045f <|
  consChunk 288 0x80000000084320491f3ed378800000000bf1a2ab337a06738000000006c410e9d1759d61 <|
  consChunk 288 0x8000000008c20b64213dd75280000000009c0a3dcef4099a800000000a840f9d41490d12 <|
  consChunk 288 0x8000000003fd10d7aa86d69f8000000002b37630019b746d8000000001a25ebed2f8b54c <|
  consChunk 288 0x80000000001766c7a48f2de68000000003f778c43ae082a180000000001d417965e98ea0 <|
  consChunk 288 0x80000000000000006d59179f80000000003188659e83f236800000000293ba9633c0e97d <|
  0x80000000000a3234f32a45ac80000000000a317737f2f403800000000000000003cc46e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7605` pass. -/
theorem node7605_first : firstCheck 7605 node7605 = true := by
  cega

/-- The fields `13` to `24` of the node `7605` pass. -/
theorem node7605_second : fieldsCheck 13 12 7605 node7605 = true := by
  cega

/-- The stored value of the node `7606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7606 : ℕ :=
  consChunk 288 0x7ffffffffffffffa56fab9fd8000000000000030c849dec27fffffffffffff83bd5eb7b4 <|
  consChunk 288 0x800000000000000e433894768000000000000006d2e3feb2800000000000001a032f18d0 <|
  consChunk 288 0x8000000000000005da5c89eb80000000000000010d2dcd287ffffffffffffff4cd60aa0c <|
  consChunk 288 0x80000000000000000ce0361c80000000000000049e6ad7ea7ffffffffffffff18ff7740f <|
  consChunk 288 0x7ffffffffffffff8fbb8bc858000000000000002467ce0dc8000000000000008a5022f9d <|
  consChunk 288 0x80000000000000024010a85a7fffffffffffffffee9e64ec7ffffffffffffff837b01db3 <|
  consChunk 288 0x7ffffffffffffff79348b55c7ffffffffffffff8e5b5d16980000000000000011fee10b3 <|
  consChunk 288 0x7ffffffffffffffe19bb30f07ffffffffffffffe3598dbc58000000000000002d936668b <|
  consChunk 288 0x80000005ee08a5c6b4ea07d8800000066b9b461312fcc2627ffffffffffffffba8c32b91 <|
  consChunk 288 0x8000000129eb6de441b7cf93800000022877a24e78b06e19800000042b2e39f6b758593b <|
  consChunk 288 0x800000000be65a06c2aec1cd8000000069291178648099ca80000000b2729a342cda3026 <|
  consChunk 288 0x8000000017eb78afd162b046800000002f85a119f07ee4aa800000004d28de2bc19bb9d4 <|
  consChunk 288 0x80000000084746e6c7c399a5800000000c014adbba4029658000000006cf4a1e9cc05871 <|
  consChunk 288 0x8000000008cb0663c606b7db80000000009e55a8b6d22321800000000a8b6d75de84d758 <|
  consChunk 288 0x8000000003fde61b6fe4ee698000000002b8c4abc5e30e0f80000000019ef465be3a1874 <|
  consChunk 288 0x8000000000166f83857ef0c88000000003fa3a73f8448d4880000000001d3f5b21d35926 <|
  consChunk 288 0x80000000000000006b9500a8800000000030468834298bba8000000002956d11cce244fc <|
  0x80000000000a346c371b937d80000000000a33b0ad97fdf1800000000000000003c003d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7606` pass. -/
theorem node7606_first : firstCheck 7606 node7606 = true := by
  cega

/-- The fields `13` to `24` of the node `7606` pass. -/
theorem node7606_second : fieldsCheck 13 12 7606 node7606 = true := by
  cega

/-- The stored value of the node `7607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7607 : ℕ :=
  consChunk 288 0x8000000000000002a82c218680000000000000397e0576747fffffffffffff7c6262a75a <|
  consChunk 288 0x80000000000000115b1e1ce780000000000000027e6fd7d48000000000000013af6d7c7a <|
  consChunk 288 0x80000000000000034b8e192b80000000000000020822570a7ffffffffffffff236a5a9a0 <|
  consChunk 288 0x8000000000000000807aff2e800000000000000389b1cbd37ffffffffffffff3816f25a4 <|
  consChunk 288 0x7ffffffffffffff830bf1b068000000000000001806ec03080000000000000094064f461 <|
  consChunk 288 0x80000000000000019c05ea8f8000000000000000cca690637ffffffffffffff85135992f <|
  consChunk 288 0x7ffffffffffffff792225e3c7ffffffffffffff99ce2f7d68000000000000000c1cca185 <|
  consChunk 288 0x7ffffffffffffffddf800e367ffffffffffffffde47a69a68000000000000002705e206c <|
  consChunk 288 0x80000005efa9170c352e5cda800000066bf176312e533eb87ffffffffffffffc037ea473 <|
  consChunk 288 0x800000012b5251dbfcb7d2ec800000022a8bc6db583c0a3b800000042d995f556ba10cd6 <|
  consChunk 288 0x800000000beb3e1125b290a180000000696102162dc2873480000000b327f763e3d3adf8 <|
  consChunk 288 0x80000000180bf663448773f0800000002faa6713e107254c800000004d4013f7e18b62fe <|
  consChunk 288 0x80000000084b4c0d3296b283800000000c111d0b9352b1808000000006da88ab8410ea19 <|
  consChunk 288 0x8000000008d4110baada44fe8000000000a09f039af64a1f800000000a92f94a43d60f88 <|
  consChunk 288 0x8000000003fe85ae423ab1878000000002be2b61c05850d980000000019b8e75e0073feb <|
  consChunk 288 0x800000000015899f3ebe0ac68000000003fcdd64c1f0bdd180000000001d3fc26fd66f5e <|
  consChunk 288 0x800000000000000069da353980000000002efb617ad63128800000000297239d755942d6 <|
  0x80000000000a368bef83fee180000000000a35d28c6041d5800000000000000003b3d7e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7607` pass. -/
theorem node7607_first : firstCheck 7607 node7607 = true := by
  cega

/-- The fields `13` to `24` of the node `7607` pass. -/
theorem node7607_second : fieldsCheck 13 12 7607 node7607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
