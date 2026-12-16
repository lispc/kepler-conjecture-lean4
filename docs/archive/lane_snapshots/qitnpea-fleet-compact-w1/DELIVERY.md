# DELIVERY — qitnpea-fleet-compact-w1

车道 `qitnpea-fleet-compact-w1`，2026-12-05。工作目录
`/tmp/qitnpea-fleet-compact-w1/`；快照
`~/c17_backup/lane_snapshots/qitnpea-fleet-compact-w1`（**0 symlink**）。
基线 commit **`85f2a96de`**；Lean **4.32.2**（toolchain
`leanprover/lean4:v4.32.2`）；车道 ≤1 lean；主仓 tracked **零改动**。

## 0. 结论（一句话）

**COMPACT-OK**：两套 fleet 合计 **501,838 → 73,072 行（14.6%）**
（GO ≤150k、STRETCH ≤80k 同达），陈述/公开名/信任零变化；每叶仍是一次
`decide +kernel` 的 packed 终端；**268/268 模块岛编 RC=0**；
`#print axioms merge_bank_QITNPEA1_1_2` 与 `nliRestQITNPEA1_1_2` 仍标准三。

## 1. 三个杠杆

1. **TermFleet 共享 408 行节点表**（新 `Kepler/Text/TaylorCert/QitnpeaG4Common.lean`）：
   413 行 g4 节点表中只有 7 行（0-based 48/83/107/127/173/198/226，全 `op=6`）
   随叶变，其余 408 行 513 叶逐字节相同。落 `g4Node6` + `G4C` +
   `g4Pre0..g4Pre7`（8 个不变 chunk）+ `g4Nodes` + `mkG4Cert`；每叶发射 7 个
   `L<i>C0..C6` 与 `Cert`。`Cert.nodes` 与旧 inline 列表 **rfl 定义相等**
   （4 叶采样 R0000/R0099/L0000/L0462；另对 513 叶做逐字节重建断言）。
2. **Rad2Fleet 收口 + 共享 Shape**：公开面 = `Lo/Hi/Cq/Wq/Cert/Ctx/Bank`；
   `W/W_le/W_nonneg/Shape/Hlo/Hhi/Hwlo/Hwhi/Term/TermPos` 全部删除（只被
   fleet 内部消费；全仓 grep 无外部引用）。`rad2Shape` 一次 `decide +kernel`
   替代 3,757 个逐叶 shape decide；`mkCtxOf` 一次 `boxOkB` 决定替代 4 个
   endpoint 定理；`Ctx.D` 仍是 `certBox cert`（defeq 未变）。
3. **通用 leaf-bank 引理**：`rad2LeafBank`（内部 `pCheckTerm_sound` +
   `f91_eq_target` + `linarith`）与 `g4LeafBank`（内部 `pCheckTermH_bank`）
   各证一次；每叶 `Bank`/`TermBank` = 一次应用 + `boxOkB`/终端两个
   `decide +kernel`。

## 2. 数字（实测，2026-12-05）

| fleet | 文件 | 行 before | 行 after | 比例 | decl before | decl after |
|---|---:|---:|---:|---:|---:|---:|
| Rad2Fleet | 235 | 254,542 | 60,118 | 23.6% | 63,869 | 26,299 |
| TermFleet | 33 | 247,296 | 12,954 | 5.2% | 9,234 | 7,182 |
| **合计** | **268** | **501,838** | **73,072** | **14.6%** | **73,103** | **33,481** |

A/B（16 叶/模块，同机）：

| 模块 | 基线 wall | 压缩后 | olean 基线 | olean 后 |
|---|---:|---:|---:|---:|
| `FleetR2_000` | 43.63 s | 41.17 s | 3.36 MB | 0.49 MB |
| `FleetR_00` | 185.27 s | 178.03 s | 10.93 MB | 1.56 MB |

## 3. 陈述/信任/公开名

* `L<i>Cert` / `L<i>Ctx`（类型 `NLCtx L<i>Cert`）/ `L<i>Bank` /
  `L<i>TermBank` 的陈述逐字未变（3,757+513 叶文本比对 0 diff）；
  `mergeTree` / `g4Leaves` / `merge_bank_QITNPEA1_1_2` / `Nli.lean:1408`
  未改一行。
* 新代码零 `axiom` / `sorry` / `admit` / `native_decide`；全部
  `decide +kernel` 或真证。抽样与合并层 `#print axioms` 均
  `[propext, Classical.choice, Quot.sound]`。
* 公开面新增：term 每叶 `L<i>C0..C6`（7 个 `G4C` 常量；`Cert` 与 `TermBank`
  共用同一数据源所必需）。删除的只有 fleet 内部辅助声明。

## 4. 生成器

`lean/scripts/qitnpeaemit/emit_fleet_compact.py`（in patch）。整批重生成，
不手改任何行；replay 命令在文件头（`git archive 85f2a96de` 两个 fleet 目录 →
`python3 … <orig>/lean <out>`）。确定性：两次重生成 268 文件逐字节一致。

## 5. 全量编译（268 模块，串行 1 lean，island 协议）

| 项 | 值 |
|---|---|
| 结果 | **268/268 RC=0**（266 重编 + 2 个 A/B 已编同源模块）；**0 FAIL**，0 error 文件；全部 olean 新于源 |
| rad2 | 235 模块，10,044 s 合计，avg **42.9 s**（16 叶/模块） |
| term | 33 模块，5,934 s 合计，avg **185.4 s** |
| 合计 | **15,978 s ≈ 4.44 h** 串行 island 墙钟（基线 A/B 单价投影 16,367 s ≈ 4.55 h；rad2 历史实测 10,615 s → 本 10,085 s，−5.0%） |

## 6. 下游（重建 + axioms）

| 模块 / 命令 | 结果 |
|---|---|
| `QitnpeaTermCover` | RC=0，6.10 s，max RSS 5.87 GB |
| `QitnpeaTermMerge` | RC=0 |
| `QitnpeaTermMergeTree` | RC=0，76.97 s，max RSS 16.76 GB |
| `#print axioms merge_bank_QITNPEA1_1_2` | `[propext, Classical.choice, Quot.sound]`；`#check` = `bank_QITNPEA1tmpl 1 2`（逐字不变） |
| `#print axioms nliRestQITNPEA1_1_2` | `[propext, Classical.choice, Quot.sound]`（`Nli.lean` 未动，未重建 Assembly；见 Evidence §7） |

## 7. patch / 纪律

* patch `patch.diff`：271 文件 = 268 fleet + `QitnpeaRad2Common.lean`（+55）+
  `QitnpeaG4Common.lean`（新）+ 生成器；相对 `85f2a96de`；
  对 `85f2a96de` 与当前 HEAD `74f560efa` 均 `git apply --check` PASS；
  应用后与编译工作树逐字节一致；仅动 `lean/`。
* 主仓 `.lake` 只读（15 GB APFS clone 到 `/tmp/.../pool`，0 symlink）；
  无 `lake build` / `auto_gate.sh` / 地图仪器；主仓 tracked 零改动。
* 无超时设置；编译前 guard（lean ≤3 ∧ pressure <2）；driver 被 harness
  kill 一次后按 olean 新鲜度 SKIP 续跑，0 模块重编（见 ERRATA）。

## 8. 判词

**COMPACT-OK**（在不改陈述/信任前提下，两套 fleet 压到 14.6%，
GO 与 STRETCH 双达；全量 268/268 编译通过；合并层 axioms 仍标准三）。
