# DELIVERY — lp-packed-single-leaf-w2（packed 单叶解码/发射性能优化 bounded 实验）

- 日期：2026-11-19；主仓 HEAD `4f9e12cd`（tracked 文件零改动；**构建池事故见 INCIDENT.md，需编排者处置**）。
- 范围：`T114084514923t0000` 单叶；起点 = w1 编排者修复版（1.42× UNRESOLVED）。
  未动 LP/D 证书层、无车队化、无全量重放、无 `lake build`/`auto_gate`/地图仪器；
  全部实验在 `/tmp/lp-packed-single-leaf-w2/`。
- 硬约束自查：零新增 axiom/sorry/admit/native_decide（含探针，精确 grep 0 命中）；
  六声明公理面与 A0 逐字节相同；0 error。

## 0. 判定：GO（单叶 bounded 实验口径）—— 候选 = 臂 2（b2）

| 门槛 | 预注册 | b2 实测 | 判定 |
|---|---|---|---|
| wall/A0 | ≤ 1.30× | 两轮均值 **1.213×**；同窗对照 1.093–1.165× | PASS |
| 字段级等价 | cs/b/certY 内核 decide 等 | 两轮全过、无公理；python 对账五元组全等 | PASS |
| 六声明 | #check/#print axioms 与 A0 逐字节同 | r1/r2 两轮剥 time diff 为空 | PASS |
| olean | （参考）≤50% | 2.04%（49.0×） | PASS |
| RC/error | 0/0 | 全绿 | PASS |
| RSS | <20 GB 护栏 | 峰值 7.67 GB | PASS |

对照链：原 A0 35.91 s → w1 修复版 50.66 s（1.411×，超阈）→ 臂 1（单趟解码）52.79 s
（r2 离群，无增益定论）→ **臂 2（双流条目打包 + hex 发射 + 单趟解码）43.57 s（1.213×）**。

## 1. 瓶颈定位（本实验的核心发现，先于优化）

litprobe（无定理 Data）分解（E3）：
- A0：19 MB 字面量 elaboration ≈ 19.2 s ≈ A0 Data 的全部成本（base_check decide 仅 ~2.4 s）。
- fixed：~500k 十进制 digit 的 3 个 giant-Nat 字面量 elaboration ≈ 26.4 s（Data 31.3 s 的主项）；
  hex 只省 10%（→23.9 s）⇒ 成本 ≈ 0.05 ms/源字符、近线性。
- DecodeCost 探针：cs/b/certY **全解码 < 1 s**。
⇒ 杠杆 = 砍**源字符数**与**取位次数**，不是抠解码器循环。臂 2 两者都砍：
cs 流 12,458 digit（24,916 取位）→ 双流 6,893+5,565（12,458 取位，isg 流仅 13 bit/digit）；
源 505 KB → 335 KB（hex）。

## 2. 臂 2（候选）技术规格（gen_arm2.py）

- `csData`（base 2^64 幅度流）：每列 `[cjd, len, |a₀|, …]`（cjd=sm(cj)≤3，|a|<2^53 生成器断言）。
- `csIS`（base 2^64 索引符号流）：每条目 `i + 4096·sign`（i<2767<4096）。
- `bData`/`certYData`：与 w1 修复版同容器（hex 发射；生成器内断言 hex==十进制；
  olean 存二进制 bignum，值与十进制源逐位相同）。
- 解码器 `dz/takeCol2/regroupCs2/bDecode/cyDecode`：单趟直接 Nat→结构，全部结构性递归、
  无债；`cs := regroupCs2 664 csData csIS` 等 def 与 A0 defeq（Equiv decide 证）。
- Assembly.lean 与 A0 **逐字节一致**（cmp）；六声明探针输出逐字节一致。
- olean 确定性：r2/r3 逐字节一致除偏移 88 的 8 字节字段（嵌入时间戳类）。

## 3. 负结果 / 勘误

- **b2 v1（单流 base 2^66）夭折**：takeColP 把单 digit 余量 `x1` 误当 `r.2` 返回 →
  列错位 → len 垃圾 → 燃料爆炸（3 min+ 被杀）。与 2^66 无关：微探针实测 2^64/2^66
  单趟解码同速（`logs/b64vs66_*.out`）。v2 改双流 2^64 并修正 rest。
- 臂 1（同编码纯解码结构重组）增益小（48.83 r1 vs fixed 50.68；r2 离群 56.75）——
  结构不是瓶颈的佐证。
- hex 单独仅 −10%；条目打包是主项。
- b1 r2 Data 38.55 s 离群值记为噪声（r1 30.49；同机漂移见 E6 注）。

## 4. 交付物索引（快照 `~/c17_backup/lane_snapshots/lp-packed-single-leaf-w2/`）

- `START.md`（HEAD/时间/范围/臂预算）、`INCIDENT.md`（主仓 LP 池事故，**需编排者重建**）、
  本文件、`Evidence.md`（E1–E7 全数据表）。
- 生成器：`gen_fixed.py`（w1 修复版路径改写）、`gen_arm1.py`、`gen_arm2.py`（候选）、
  `gen_litprobe.py`。
- 源：`lean/`（A0 臂 + Cert/ColMajor/A0Data 基座）、`fixed/`（w1 修复版）、
  `b1/`、`b2/`（候选）；`litprobe/`（a0/fixed/fixedhex）。
- 探针：`probes/`（ProbeAxioms/Equiv/Count/Inspect/DecodeCost/B64vs66_a/b）。
- `scripts/`（with_lock/compile_one/run_probe/batch_arm/summarize/sync_snapshot）、
  `logs/`（全量编译与探针日志 + olean.saved 对照件）、`mainpath.txt`。

## 5. 边界与未决

- **目标文件不在主仓**：`T114084514923t0000` 源未 tracked（`git ls-files` 无），
  故**无可落 patch.diff**——本交付只含实验源与生成器；车队化需用户另批生成器车道。
- 外推纪律同 w1：单叶结论； Lean 计数 cs 条目 5,565 与元数据 3202 nnz 口径差异未解，
  不按 3202 外推。
- 主仓 Kepler/LP 构建池 969 件自指符号链接待重建（INCIDENT.md）；在重建前任何触
  Kepler.LP.* 的 repo 级构建（含 e2e 验收）会缺 olean。
- 机器漂移：A0 Data 自身 21.6→26.1 s（r1→r3）。比率判定用同轮次对 + 两轮均值双口径，均 <1.30×。
