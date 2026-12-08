# WO-2 packed 落地说明（landing gate，2026-12-08）

> 本目录（`lean/scripts/m05/wo2/`）是车道 `lp-wo2-packed-landing-w1` 的
> WO-2 packed 接线/探针生成器与清单。上游底料 =
> `lp-termb-concrete-keys-w1` S2（判词 `CONCRETE-KEYS-PACKED-GO`）。
> 本车道 S0 对账 **PASS**、探针 rc=0（25 面 axioms：22 面零公理 +
> 3 面恰标准三、零 sorryAx）、负控 rc=1（decide 直接证伪被翻字节）。
> 基线 main `9bed0caf7`。

## 信任口径（用户 2026-12-07 明批，本包不变更）

A′-packed：`pin.packedC/B/M = LlC/B/LlM`（含 Y/mults）字节级数据等值；
LP 语义由落库 pin 解码 + `dual_check` 承担；行→列装配由生成器 SELFCHECK
承担（42,889/42,889 行逐位 + 载荷 sha）。`lean/LpPackedEq.lean` 把该
口径接进 Phase A 终端层：`payload_of_packedEq` 把 `TermB.ofPin` 的
payload 槽分解为 decode 面（rfl）+ packed 面（decide）+ 装配面（显式
`hasm` 槽，不静默）+ `litRowB_spec` 链（复用，未重写）。

## 补丁内容（`patch.diff`，基线 `9bed0caf7`，纯新增）

- **新增** `lean/LpPackedEq.lean`（总装：`pinLpOf`/`pinYOf` 通用解码、
  `payload_of_packedEq`、`TermB.ofPinPacked`、`TermBound.sound_packed`）；
- **新增** `lean/LpPackedEqProbe.lean`（验收探针：4 个抽样批 A0070/B0111/
  C0112/D0145——A–D 全 shard、批内 p3–p7 全精度；4 条批级 64 记录合取 +
  8 记录 × 4 面 decode/theorems + 25 条 `#print axioms`）；
- **新增** `lean/scripts/m05/wo2/`（本说明 + `gen_wo2.py` 探针/负控
  发射器 + `verify_landed.py` 落地后对账 + `manifest_packed.tsv`
  42,889 行信任面副本）；
- **修改** `.gitignore`：新增 `lean/Kepler/LP/M05/Packed/` 规则
  （672 批模块 1.30 GB 不进 git，协议同 M-05 pin）。

**packed 数据不进 git**：`packed-wo2-artifact.tar.gz`（672 个
`Packed*.lean` 批模块 + 672 oleans + manifest + 编译证据 + 探针源/日志 +
负控模块）只进快照；sha256 见 SHA256SUMS，逐条 sha 见 manifest_packed.tsv。

## 落库步骤（编排者）

1. `git apply --check patch.diff`（基线 `9bed0caf7`）→ `git apply patch.diff`。
2. 物化 packed 批数据（推荐，sha 已钉）：解开快照
   `packed-wo2-artifact.tar.gz` 的 `src/Kepler/LP/M05/Packed/*.lean`
   到 `lean/Kepler/LP/M05/Packed/`（672 文件）。
   对账：`python3 -I lean/scripts/m05/wo2/verify_landed.py`（期望全 PASS，
   并打印 672 行逐批 sha256 与 SHA256SUMS 比对）。
   （备选再生路径 = 上游 `gen_packed.py` batch 模式，同目录存 verbatim
   副本；依赖 `lp-m05-pin-fleet-w1` spool meta 与 `.dat` 语料，协议见
   S2-PACKED-REPORT §3——不推荐，untar + verify_landed 已足。）
3. 编译（单文件直编协议，逐个串行；shard/重件护栏不适用——本批是
   `decide`-Nat 模块，实测 5.65 GB RSS/批、13–15 s user/批）：
   ```
   for B in $(cat 批清单); do
     lake env lean -o .lake/build/lib/lean/Kepler/LP/M05/Packed/$B.olean \
       lean/Kepler/LP/M05/Packed/$B.lean
   done
   ```
   （或装 tar 的 `lib/Kepler/LP/M05/Packed/*.olean`——与 S2 上游冻结池
   同源；本车道 4 个抽样批已用源码重编验证与主池 pin 自洽。）
   然后两件：
   ```
   lake env lean lean/LpPackedEq.lean
   lake env lean lean/LpPackedEqProbe.lean
   ```
   （实测 rc=0；探针 4.4 s wall / 2.8 user，RSS 5.75 GB；Lean 4.32.2。）
4. 验收（编排者亲跑，25 面全量见探针文件 §0/§5）：
   ```
   #print axioms Kepler.Text.LP.G5.payload_of_packedEq
   #print axioms Kepler.Text.LP.G5.TermB.ofPinPacked
   #print axioms Kepler.Text.LP.G5.TermBound.sound_packed
   #print axioms packedEq_all_PackedA0070        -- +B0111/C0112/D0145
   #print axioms decodeEq_223336279535t2870      -- 等 8 记录面
   ```
   期望：22 面 `does not depend on any axioms`；
   `payload_of_packedEq` / `TermB.ofPinPacked` / `TermBound.sound_packed`
   = `[propext, Classical.choice, Quot.sound]`；**零 `sorryAx`**。
   （本车道已亲测全量，见 `logs/LpPackedEqProbe.log`。）
5. 负控（可选闸步）：`lake env lean lean/Kepler/LP/M05/Packed/PackedNegCtl.lean`
   期望 rc=1（decide 证伪被翻 hex digit 的记录合取；其余 63 记录
   axiom-free 不受影响）。**负控模块不落库**，物化仅作闸步。

## 范围与边界

- 未触 Phase 2 叶/master（`LPLeaf*`/`LPAllBound` 消费 M-05 pin，已闭合）；
  未触 `LpTerminalPin` 定义；未跑 M-05 fleet；零新增
  axiom/sorry/admit/native_decide；`litRowB` tie 不做（已知限制，
  `.ineq107` 行内 term 次序差异，CONCRETE-KEYS-REPORT §2.6）。
- `hasm`（装配面）是显式假设槽：kernel 侧逐记录闭合需 A′-LPCM 级
  decide（≈2 s/条、≈60 CPU·h 语料投影）或生成器 SELFCHECK（现口径，
  42,889/42,889 PASS）。WO-3 消费点：`TermB.ofPinPacked` /
  `TermBound.sound_packed` 即终端层入口，WO-3 供给 `hasm` 即可。
- 压缩选项 a/b（去注释 −20% / 内联 −53%）用户未裁，本轮不实施。
