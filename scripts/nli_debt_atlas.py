#!/usr/bin/env python3
"""nli_debt_atlas.py — NLI `:= sorry` 桩的机读台账生成器（零 Lean、纯标准库）。

来源（按工单 nli-debt-atlas-w1，用户 2026-11-30 批「发」）：
1. `lean/Kepler/Nli/Assembly/Nli.lean` 的 `:= sorry` 普查（声明名 / 行号 /
   所在 `/-! #### 分量 N/6` 块注释标注）；
2. `lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean` 的 30 条 Kc 原子；
3. `~/c17_backup/lane_snapshots/direct-split-w1/gen/out/split_map.tsv`
   （496 行：front / subdebt / registry_id / note；**只读引用，不复制进库**；
   路径可用 `--split-map` 覆盖）；
4. 已闭清单：46 条 Ox 线性（`nliOx3q1h_n0_i*`，`6ed400a5`）+
   5 条 T11（`c25ef645`）+ 19 条 T11 ENGINE-LEAF（`t11-engine-leaf-w1`，legacy
   T11Glue 粘合内联）+ 5 条 T11 切片 A（`t11-fastwin-fleet-w1`，`9d9fc63a`）+
   1 条 LP（`nliLp_5490182221`，`c549-g5-assembly-w1`，`7a948d74`）
   ——按 SPLIT_MAP.md §1–§4 的族分类归族；
5. 闭合路线标签：SPLIT_MAP 注记列 + campaign 路由表（`docs/nli-campaign.md`
   §1.9 TerminalV11 census 的 ENGINE-LEAF/FARM-EMIT/MATH-REDUCE 分布、
   §1.1 的 `*Ids` 影子 VACUOUS 判定、§9.5 逐债卡位、`NLI52_MAP.tsv` 的
   rest/tsk route_tag）。无法继承的一律显式写 `UNKNOWN`，不猜。

产物 `docs/nli-debt-atlas.tsv`（默认只写 open 行 = 当前 `:= sorry`）：
    declaration  family  subdebt_seq  registry_id  status  file_line  engine_tag

口径注意（2026-12-03 `qitnpea-rad2-terminal-close-w1` 后，文件桩数比验收锥少 3）：
- 本台账 = 34 `nliRest*` + 2 `nliTsk*` + 2 条真实 `*Ids` 桩 + 256 未闭子债
  = **294**；三条 VACUOUS 影子（Ox/Main/Pack）已退役，不再入帐；rest 22
  `nliRestFHBVYXZa` 已由 rest 23 派生真证（`52002892`），不再是桩；
  `nliRestQITNPEA1_1_2` 已真证并接线（`c9b00f80c`）；
- pq 文件头 **297** = 34 rest + 2 tsk + **4 直挂** + 256 未闭子债 + **1 hLP**。
  4 直挂与 hLP 的证明体不是 `:= sorry`（直挂由子债装配；hLP 是 `:= by sorry`），
  不在文件直挂桩普查内；两条真实 `*Ids`（LP/Kc）是桩。
  因此 `文件桩数 + 3 = pq SORRIED`，成员集合不同、总额也不应再强行相等。

自检刹车（任一失败：打印差值、**不写文件**、退出码 1）：
- open 行数 == 两个源文件内 `:= sorry` 桩数（当前 294 = Nli.lean 291 +
  KcSplit 3）；
- open 行数 + 3 == `docs/priority-queue.md` 文件头当前声明级 SORRIED 数（当前 297；
  正则取 `SORRIED <n>（...声明级`，不硬编码）；
- split_map 行数 == 496，且 496 = 256 open 子债 + 240 closed 子债；
- 240 closed 必须精确等于「46 Ox 线性 + 5 Ox 包含派生 + 72 Ox 派生 + 1 Ox n1_i30 + 1 Ox n3_i30 + 1 Ox n2_i44 + 1 Ox n1_i7 + 49 T11 具名（含 W3-B、cayleytr、6762、1x、5546、5691615370、Box B 9）+ 34 LP（含 829 W1/W23、5735、BatchA 4、γ23 零叶 3、v10 残差 11）+ 27 Kc（含 AzimTriLo、BatchA 8、Q3 13）」且这些声明
  在源文件里已不是 `:= sorry`；任何一个已闭件回退成 sorry、或新增未登记闭件
  都会触发刹车；
- 每个 split_map 子债名都能在两个源文件中找到同名声明（防改名/搬移漂移）。

用法：
    python3 scripts/nli_debt_atlas.py             # 校验 + 写 docs/nli-debt-atlas.tsv
    python3 scripts/nli_debt_atlas.py --check     # 只校验，不写
    python3 scripts/nli_debt_atlas.py --include-closed   # 具名件全表（256 open + 240 closed）
    python3 scripts/nli_debt_atlas.py --summary   # 打印族/状态/引擎标签分布

本脚本只读 Lean 源与外部 split_map；除 `--out` 指定的 TSV 外不写任何文件。
不编译、不调用 lake、不联网。
"""
from __future__ import annotations

import argparse
import bisect
import os
import re
import sys
import tempfile
from collections import Counter, OrderedDict
from dataclasses import dataclass
from pathlib import Path

# ---------------------------------------------------------------- constants

NLI_REL = "lean/Kepler/Nli/Assembly/Nli.lean"
KC_SPLIT_REL = "lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean"
PQ_REL = "docs/priority-queue.md"
OUT_REL = "docs/nli-debt-atlas.tsv"
# 验收锥比文件桩多出的非 `:= sorry` 项：4 个直挂父债 + 1 条 hLP，减去
# 仍在文件中的 2 条真实 *Ids 影子。
CONE_ONLY_COUNT = 3

DEFAULT_SPLIT_MAP = (
    Path.home()
    / "c17_backup/lane_snapshots/direct-split-w1/gen/out/split_map.tsv"
)

# SPLIT_MAP.md §1–§4：front -> 族（也是本脚本的族分类正本）。
FRONT_FAMILY = OrderedDict(
    [
        ("nliOx3q1h", "Ox"),
        ("nliLpIneqs", "LP"),
        ("nliMainNonlinearTerminalV11", "T11"),
        ("nliKcblrqcIneqDef", "Kc"),
    ]
)
# 496 行的四族行数（direct-split-w1 gen/out/split_map.tsv，2026-11-30）。
EXPECTED_FRONT_COUNTS = {
    "nliOx3q1h": 230,
    "nliLpIneqs": 127,
    "nliMainNonlinearTerminalV11": 109,
    "nliKcblrqcIneqDef": 30,
}

# 已闭 70 件（SPLIT_MAP.md §1/§3；commit 见 docs/priority-queue.md 文件头）：
# - 46 Ox 线性：`ox3q1h-linarith-w1`（2026-11-30 `6ed400a5`），SPLIT_MAP 注记
#   `linear-linarith`，名字前缀 `nliOx3q1h_n0_i`；
# - 5 T11：`terminalv11-close-w1`（2026-11-30 `c25ef645`），2 GLUE + 3 MATH；
# - 19 T11 ENGINE-LEAF：`t11-engine-leaf-w1`（2026-11-30），见下方 `CLOSED_T11_ENGINE_LEAF`。
CLOSED_OX_LINEAR_NOTE = "linear-linarith"
CLOSED_OX_LINEAR_PREFIX = "nliOx3q1h_n0_i"
CLOSED_T11 = (
    "nliT11_4717061266",  # GLUE：在库证书 C4717061266 + legacy T11Glue 内联
    "nliT11_8405387449",  # GLUE：在库证书 C8405387449（40,785 叶 / 498 分片）
    "nliT11_4828966562",  # MATH：e-线性四分支精确有理分离
    "nliT11_6459846571",  # MATH：deltaY = x4·P − 4(x2−x3)²，P ≤ −3/100
    "nliT11_6843920790",  # MATH：legacy 真证内联
)
CLOSED_T11_GLUE = {CLOSED_T11[0], CLOSED_T11[1]}

# TerminalV11 census（`terminal11-census-w1/TERMINAL11_CENSUS.tsv`，109 行；
# campaign §1.9 route_tag = ENGINE-LEAF 21 / FARM-EMIT 85 / MATH-REDUCE 3）。
# 名字 = `nliT11_` + branch_id，空格/连字符 -> 下划线（与 SPLIT_MAP §3 一致）。
T11_ENGINE_LEAF = frozenset(
    "nliT11_" + s
    for s in (
        "2125338128",
        "8495326405",
        "2171548893",
        "4680581274_delta_top_issue",
        "4680581274_delta_issue_cayleytr0",
        "5550839403_delta",
        "8405387449",
        "9368433105",
        "5557288534_delta",
        "1348932091_delta",
        "2073661826",
        "6184614449",
        "8631418063",
        "8346775862",
        "3078028960",
        "2485876245b",
        "2485876245a",
        "4559601669b",
        "4559601669",
        "1117202051",
        "4717061266",
    )
)
T11_MATH_REDUCE = frozenset(
    "nliT11_" + s for s in ("6459846571", "6843920790", "4828966562")
)

# 19 条 T11 ENGINE-LEAF（`t11-engine-leaf-w1`，2026-11-30）：legacy T11Glue 粘合内联
# + 在树 `Kepler.Interval.Cases.C*` 证书（campaign §1.9「20 支已粘未进锥」）。
# 恰为 census `T11_ENGINE_LEAF`（21）减 terminalv11-close-w1 先闭的 2 支 GLUE。
CLOSED_T11_ENGINE_LEAF = (
    "nliT11_2125338128",  # C2125338128M（单叶 Bernstein + 桥，x 空间）
    "nliT11_8495326405",  # C8495326405
    "nliT11_2171548893",  # C2171548893
    "nliT11_4680581274_delta_top_issue",  # C4680581274deltatopissue
    "nliT11_4680581274_delta_issue_cayleytr0",  # C4680581274deltacayleytr0（析取）
    "nliT11_5550839403_delta",  # C5550839403delta
    "nliT11_9368433105",  # C9368433105
    "nliT11_5557288534_delta",  # C5557288534delta
    "nliT11_1348932091_delta",  # C1348932091delta
    "nliT11_2073661826",  # C2073661826
    "nliT11_6184614449",  # C6184614449
    "nliT11_8631418063",  # C8631418063
    "nliT11_8346775862",  # C8346775862（析取）
    "nliT11_3078028960",  # C3078028960（析取）
    "nliT11_2485876245b",  # C2485876245b（析取）
    "nliT11_2485876245a",  # C2485876245a
    "nliT11_4559601669b",  # C4559601669b
    "nliT11_4559601669",  # C4559601669
    "nliT11_1117202051",  # C1117202051
)
# 5 条 T11 切片 A（`t11-fastwin-fleet-w1`，2026-12-01 `9d9fc63a`）：fleet 发射叶
# 全链闭合（发射 → 4.32 叶 kernel 验证 → 装配 → 接线）。这 5 支在 campaign §1.9
# census 口径是 FARM-EMIT（7881254908 = t11-bfarm-pilot-w1 pilot 110 叶原条目，
# 切片 A 只补接线 0 新叶）；闭合 engine 归 ENGINE-LEAF。
CLOSED_T11_SLICE_A = (
    "nliT11_1348932091",
    "nliT11_4821120729",
    "nliT11_4887115291",
    "nliT11_5557288534",
    "nliT11_7881254908",
)
# 1 条 LP（`c549-g5-assembly-w1`，2026-12-01 `7a948d74`）：C549 全盒 `hleaf549`
# （1,983 叶 fleet 装配）闭合；split_map 注记 lp-table 是 registry 共享维度，
# 闭合 engine 归 ENGINE-LEAF。
CLOSED_LP_G5 = ("nliLp_5490182221",)
# 1 条 T11 切片 B（`t11-fastwin-sliceB-w1`，2026-12-01 `86446ef9`）：471 叶
# （切片 A 遗留发射件重生成——修 AlignP 双 pattern `ps{j}` 未命名空间化冲突；
# `mem_root` recipe v2 kernel-`have` 桥接，12.22 s/叶）。
CLOSED_T11_SLICE_B = ("nliT11_6789182745",)
# 2 条 T11 纯代数免费件（`t11-poly-math2-w1`，2026-12-01 `686e353b`）：
# Gram 恒等式 + trichotomy 单调性分解（~170 行，0 证书）。
CLOSED_T11_POLYMATH2 = ("nliT11_5744538693", "nliT11_1834976363")
# 1 条 T11（`sharp-exact-pilot-w1`，2026-12-01）：OMKYNLT `3336871894` 精确角点
# + 全域单调 + 1 张导数符号 TM-hull 证书（144 叶）。
CLOSED_T11_SHARP_EXACT = ("nliT11_OMKYNLT_3336871894",)
# 1 条 T11 main-only（`t11-mainonly-emitter-w1`，2026-12-03）：`5550839403` DIH，
# `dihY < 2`，83 叶（11.24 s/叶），RT 标准三；`Nli.lean` 接线 `:= sorry` → `:= RT…proved`。
CLOSED_T11_MAINONLY = ("nliT11_5550839403",)
# 3 条 LP 债经 T11 同 id 共享证明（2026-12-01 义务图 `existing_proof_candidate`
# 落地；`nliLp_6184614449` 同款支-形桥）：盒与结论逐字同 `mainEstimate_<id>`。
CLOSED_LP_T11_SHARED = ("nliLp_4821120729", "nliLp_8631418063", "nliLp_8346775862")
# 3 条 LP 181212899 反演对派生（2026-12-01 义务对称轮 2，落库 `4e2837be2`）：
# `mk_iqd` rev 显式对称（swap y2/y3,y5/y6，dihY_sym23P25 回写）。
CLOSED_LP_SYM_REV = ("nliLp_181212899_0", "nliLp_181212899_2", "nliLp_181212899_4")
# 5691615370 LP 行（`nli-5691615370-plemma-w1`，2026-12-08 落库 `44ae25e10`）：与 T11 行同证双闭
CLOSED_LP_569 = ("nliLp_5691615370",)
# 5 条 Ox n=3 严格包含派生（同批）：small ⊆ large，盒包含实例化。
CLOSED_OX_SUBSUMPTION = (
    "nliOx3q1h_n3_i18",
    "nliOx3q1h_n3_i38",
    "nliOx3q1h_n3_i13",
    "nliOx3q1h_n3_i10",
    "nliOx3q1h_n3_i2",
)
# 1 条 Ox γ4 全量真证（`ox-n1_i30-full-w1`，2026-12-05 `4fd7a3876`）：
# 660 叶 x-space cover，`nliOx3q1h_n1_i30` `:= sorry` → `OxN1I30Full.Main`。
CLOSED_OX_N1I30 = ("nliOx3q1h_n1_i30",)
# 1 条 Ox γ4 全量真证（`ox-v4-n3i30-close-w1`，2026-12-09 `be705a171`）：
# 952 叶 M4b 树 + Tree/Main，`nliOx3q1h_n3_i30` `:= sorry` → `Oxn3i30.Main`。
CLOSED_OX_N3I30 = ("nliOx3q1h_n3_i30",)
# F1 波第 1–2 切片（`ox-v4-fleet-f1-w1`）：
# 第 1 切片 `7f5dd1593`（2026-12-10）：`nliOx3q1h_n2_i44` `:= sorry` → `Oxn2_i44.Main`（665 cert 叶 + mirror，197 模块）；
# 第 2 切片 `c7dd5ed09`（2026-12-10）：`nliOx3q1h_n1_i7` `:= sorry` → `Oxn1_i7.Main`（Leaf 108/108 + NegCtl 13/13 + Tree/Main/Audit，152 模块；atan op-11 域缺口修复）。
CLOSED_OX_F1 = ("nliOx3q1h_n2_i44", "nliOx3q1h_n1_i7")
# 72 条 Ox declaration 级派生（`ox-derive-72-w1`，2026-12-02）：
# 39 EXACT-TWIN + 1 EXACT-CLOSED + 13 BOX-INCL + 2 DOM-SLACK + 17 DOM-BOUND。
# 其中 28 条为 alias-only（上游 representative 仍 `:= sorry`，axioms 带 sorryAx），
# 按用户 2026-12-02 裁决计入账本；逐名清单见车道 DELIVERY §1。
CLOSED_OX_W1 = (
    "nliOx3q1h_n1_i18", "nliOx3q1h_n2_i12", "nliOx3q1h_n2_i17", "nliOx3q1h_n2_i23",
    "nliOx3q1h_n2_i40", "nliOx3q1h_n3_i17", "nliOx3q1h_n3_i23", "nliOx3q1h_n3_i40",
    "nliOx3q1h_n4_i0", "nliOx3q1h_n4_i13", "nliOx3q1h_n4_i16", "nliOx3q1h_n4_i17",
    "nliOx3q1h_n4_i18", "nliOx3q1h_n4_i23", "nliOx3q1h_n4_i33", "nliOx3q1h_n4_i35",
    "nliOx3q1h_n4_i36", "nliOx3q1h_n4_i38", "nliOx3q1h_n4_i40", "nliOx3q1h_n4_i42",
    "nliOx3q1h_n4_i45", "nliOx3q1h_n4_i7", "nliOx3q1h_n4_i9", "nliOx3q1h_n3_i19",
    "nliOx3q1h_n3_i32", "nliOx3q1h_n3_i43", "nliOx3q1h_n4_i19", "nliOx3q1h_n4_i20",
    "nliOx3q1h_n4_i25", "nliOx3q1h_n4_i29", "nliOx3q1h_n4_i3", "nliOx3q1h_n4_i30",
    "nliOx3q1h_n4_i31", "nliOx3q1h_n4_i39", "nliOx3q1h_n4_i43", "nliOx3q1h_n4_i44",
    "nliOx3q1h_n1_i2", "nliOx3q1h_n1_i8", "nliOx3q1h_n1_i37", "nliOx3q1h_n1_i38",
    "nliOx3q1h_n3_i24", "nliOx3q1h_n3_i28", "nliOx3q1h_n3_i35", "nliOx3q1h_n3_i42",
    "nliOx3q1h_n4_i1", "nliOx3q1h_n4_i10", "nliOx3q1h_n4_i12", "nliOx3q1h_n4_i2",
    "nliOx3q1h_n4_i24", "nliOx3q1h_n4_i34", "nliOx3q1h_n4_i37", "nliOx3q1h_n4_i41",
    "nliOx3q1h_n4_i5", "nliOx3q1h_n2_i28", "nliOx3q1h_n2_i5", "nliOx3q1h_n2_i27",
    "nliOx3q1h_n2_i33", "nliOx3q1h_n2_i42", "nliOx3q1h_n2_i7", "nliOx3q1h_n3_i12",
    "nliOx3q1h_n3_i16", "nliOx3q1h_n3_i34", "nliOx3q1h_n3_i36", "nliOx3q1h_n3_i37",
    "nliOx3q1h_n3_i6", "nliOx3q1h_n3_i7", "nliOx3q1h_n3_i9", "nliOx3q1h_n4_i26",
    "nliOx3q1h_n4_i27", "nliOx3q1h_n2_i21", "nliOx3q1h_n3_i29", "nliOx3q1h_n4_i32",
)
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_ENGINE_LEAF + CLOSED_T11_SLICE_A + CLOSED_T11_SLICE_B + CLOSED_T11_POLYMATH2 + CLOSED_T11_SHARP_EXACT + CLOSED_T11_MAINONLY
# W3-B（`t11-222-land-w1` 全栈 + perfopt/perfopt2，2026-12-07 `015f71cf5`）：
# `nliT11_7550003505_2_2_2` 真证接线（8,530 叶 P2 链经
# `P2Top.mainEstimate_7550003505_2_2_2_proved`，编排者亲跑 axioms 标准三零 sorryAx；
# 端到端 3.45–3.50× HOL，perfopt2 口径）。
CLOSED_T11_W3B = (
    "nliT11_7550003505_2_2_2",
)
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_W3B
# cayleytr（`t11-cayley-geom-land-w1`，2026-12-07 落库）：`nliT11_4680581274_delta_issue_cayleytr`
# 真证接线（search 4 叶 = HOL pass；编排者亲跑 axioms 标准三零 sorryAx）。
CLOSED_T11_CAYLEYTR = (
    "nliT11_4680581274_delta_issue_cayleytr",
)
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_CAYLEYTR
# 6762（`t11-cayley-geom-land-w1`，2026-12-07 落库）：`nliT11_6762190381` 真证接线
# （352 叶 = 187 δ + 165 taum+guard，1.04× HOL；编排者亲跑 axioms 标准三零 sorryAx；
# 实测 21.87 s/叶 CPU、STRUCTURAL-DIFF 常数带内）。
CLOSED_T11_6762 = (
    "nliT11_6762190381",
)

CLOSED_T11 = CLOSED_T11 + CLOSED_T11_6762
# 1x（`t11-cayley-geom-land-w1`，2026-12-08 落库）：`nliT11_4680581274_1x` 真证接线
# （1,241 叶 = 883 taudx + 358 δ，1.0016× HOL；实测 9.30 s/叶 CPU；拷贝式入池
# 1,246 olean、锚 4/4 MATCH、RT 主池重编 rc=0；编排者亲跑 axioms 标准三零 sorryAx）。
CLOSED_T11_4680581274_1X = (
    "nliT11_4680581274_1x",
)
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_4680581274_1X
# 5546（`t11-5546-land-w1`，2026-12-08 落库 `34347e56c`）：`nliT11_5546286427` 真证接线
# （391 叶 atan-bracket fleet RT5546286427 + CT/F/SB/AlignP + NLI6/TaylorCert 支持件共 415 文件；
# depsweep stale=0/missing=0、Nli 岛编 rc=0、编排者亲跑 axioms 标准三零 sorryAx、根面 589 不变）。
CLOSED_T11_5546 = (
    "nliT11_5546286427",
)
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_5546
# 5691615370 双债（`nli-5691615370-plemma-w1`，2026-12-08 落库 `44ae25e10`）：纯代数 LemmaA
# （精确锐界 ≈ −0.04864 @ (2,559/250,2,559/250)，多项式分解恒等式零采样零新 axiom）
# + 双行 glue 同闭 T11/LP 两行（scout SCOUT569-GO 先行；编排者亲跑双 axioms 标准三、根面 589 不变）。
CLOSED_569_DUAL = (
    "nliT11_5691615370",
    "nliLp_5691615370",
)
CLOSED_T11 = CLOSED_T11 + ("nliT11_5691615370",)
# 2026-12-10 `e43311785`（另一会话落库）：T11 782 S3 + 755 S3 收线（+2 closed）。
CLOSED_T11_782_755 = ("nliT11_7823243247", "nliT11_7550003505_1_1_1")
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_782_755

# 5735 + AzimTriLo（`lp-5735-packed-close-w1`，2026-12-08 落库 `cd3f70021`）：双接线同闭
# `nliLp_5735387903`（534 认证叶 = 0.092× HOL，`dih_y_mono_p22` 5D 降维 + V4 对称）
# 与 `nliKcblrqcAzimTriLo`（Kc azim 几何桥）；编排者亲跑双 axioms 标准三、根面 589 不变。
CLOSED_LP_5735 = (
    "nliLp_5735387903",
)
CLOSED_KC_AZIM_5735 = (
    "nliKcblrqcAzimTriLo",
)
# Batch A 收官（`lp-batchA-close-w2`，2026-12-09 落库）：LP 4（8519146937 / 3296257235 /
# 4652969746_1/_2）+ Kc 8（R0_{4,5,6,7}_0、False_{3_0_3,4_0_2,6_0_1}、Tausum501，
# 经 `Kepler.Nli.Certs.Kc.BatchAPBridge`）；编排者亲跑 12 条 axioms 标准三、根面 589 不变。
CLOSED_LP_BATCHA = (
    "nliLp_8519146937",
    "nliLp_3296257235",
    "nliLp_4652969746_1",
    "nliLp_4652969746_2",
)
CLOSED_KC_BATCHA = (
    "nliKcblrqcR0_4_0",
    "nliKcblrqcR0_5_0",
    "nliKcblrqcR0_6_0",
    "nliKcblrqcR0_7_0",
    "nliKcblrqcFalse_3_0_3",
    "nliKcblrqcFalse_4_0_2",
    "nliKcblrqcFalse_6_0_1",
    "nliKcblrqcTausum501",
)
# Q3 切片（`kc-16-q3-wiring-w1`，2026-12-10 落库 `d0efab176`）：13 条 Kc Q3 行经
# no-hlpineq 管线真证（`LpKcQ3NoHlpineq` + `KcQ3PerDartNoLp`；13/13 标准三零 sorryAx；
# 陈述字节冻结）；Q4 3 行仍等 `3862621143 side`（#98）/p3。
CLOSED_KC_Q3 = (
    "nliKcblrqcR0_0_4",
    "nliKcblrqcR0_0_5",
    "nliKcblrqcR0_1_4",
    "nliKcblrqcR0_2_3",
    "nliKcblrqcR0_3_2",
    "nliKcblrqcR0_3_3",
    "nliKcblrqcR0_4_1",
    "nliKcblrqcR0_4_2",
    "nliKcblrqcR0_5_1",
    "nliKcblrqcR0_6_1",
    "nliKcblrqcFalse_3_1_2",
    "nliKcblrqcFalse_3_2_1",
    "nliKcblrqcFalse_4_1_1",
)
# γ23 零叶三件（`g23sweep-close-w1`，2026-12-09 落库）：`nliLp_6762190381`（T11 同 id
# 5 行桥接）+ `nliLp_8673686234_c`（广义 5 项 ring 恒等式 + 全有理链，
# `Nli8673686234.lean` 526 行）+ `nliLp_8673686234_b`（由 _c 广义定理覆盖）；
# `nliOx3q1h_n1_i17` BLOCKED（上游 n1_i18 = alias(n1_i16 := sorry) 传递 sorryAx；
# ERRATA-4：scout L0「无条件 −2」应记 −1）。编排者亲跑 3 条 axioms 标准三、根面 589 不变。
CLOSED_LP_G23SWEEP = (
    "nliLp_6762190381",
    "nliLp_8673686234_c",
    "nliLp_8673686234_b",
)
# 8293089898（`lp-829-wave1-close-w2`，2026-12-09 落库 `724af2b32`）：35 模块 1,356 张 5D 叶
# （23.79 min vs HOL 598.31 h / 279 万叶）；`Nli.lean:5439` 接线；编排者亲跑 axioms
# 标准三、根面 589 不变。
CLOSED_LP_829_W1 = (
    "nliLp_8293089898",
)
# 829 wave2/3 四兄弟（`lp-829-wave23-close-w1`，2026-12-09 落库 `0afb084b0`）：83 模块
# 3,522 叶（640/1,076、196/890、672/783、251/773；1.42 CPU·h = 0.0063× RECOST
# 223.59 h）；4 处 Nli 接线同闭；编排者亲跑 4 条 axioms 标准三、根面 589 不变。
CLOSED_LP_829_W23 = (
    "nliLp_6404645741",
    "nliLp_1968758929",
    "nliLp_6723997360",
    "nliLp_2513405547",
)
# v10 残差波 1–2 + gate 三件（`lp-v10-residual-w1`，2026-12-09 落库 `12bafd82f`）：
# `nliLp_6078657299`（纯多项式 5D 归约：sign 12 + main 713 叶）+ `nliLp_3253650737`
# （5D 双证书：sign 6 + main 509 叶）+ `nliLp_3287695934`（gate：单叶 sign + main 24 叶）；
# 波 4/5 三件（同日落库 `e46905396`）：`nliLp_8384429938`（1556 叶 A529+B1027 双条件
# 6D 空性树）+ `nliLp_2327525027`（179 叶 A140+B39）+ `nliLp_8425800388`（859 叶单目标
# 简化）；6 处 `Nli.lean` 接线；编排者亲跑 6 条 axioms 标准三、根面 589 不变。
# taum-kit-b 三原子中 161/260 两件（`taum-kit-b-goref-w1`，2026-12-10 落库 `13ec4ca28`）：
# `nliLp_1611600345x`（halfatn 4D 证书 2,387 F + 190 free，num1 y5/y6 20+20 叶）+
# `nliLp_2608321088x`（3,406 F + 225 free，num1 y4 10 叶）；350 `nliLp_3508342905`
# 仍 BLOCKED（6D 57,389 叶 = 4.78× 帽），未计入 closed。
CLOSED_LP_V10RES = (
    "nliLp_6078657299",
    "nliLp_3253650737",
    "nliLp_3287695934",
    "nliLp_8384429938",
    "nliLp_2327525027",
    "nliLp_8425800388",
    "nliLp_5429228381",
    "nliLp_9893763499",
    "nliLp_1611600345x",
    "nliLp_2608321088x",
    "nliLp_3508342905",
)
# Box B Batch A（`t11-boxb-batchA-fleet-w1`，2026-12-09 落库 `957432b1e`）：313 模块
# 13,203 叶（实测 11.22 h vs D5 投影 18.85 h）+ 9 处 Nli 接线；编排者亲跑 9 条
# axioms 标准三、根面 589 不变。
CLOSED_T11_BOXB = (
    "nliT11_1008824382",
    "nliT11_1948775510",
    "nliT11_2320951108",
    "nliT11_2468307358",
    "nliT11_2565248885",
    "nliT11_3665919985",
    "nliT11_7903347843",
    "nliT11_7997589055",
    "nliT11_8875146520",
)
CLOSED_T11 = CLOSED_T11 + CLOSED_T11_BOXB

# 3 条 Kc wave A（`kc-wave-a-w1`，2026-12-01 `b418312e`）：`6184614449`（T11 真证支-形桥）
# + `2570626711`（646 叶 C257 舰队）+ `JNTEFVP 1`（43-shard CJNTEFVP 装配桥）。
CLOSED_KC_WAVE_A = (
    "nliLp_6184614449",
    "nliLp_JNTEFVP_1",
    "nliLp_2570626711",
)
# 3 条 Kc T0 原子（`kc-t0-atoms-w1`，2026-12-01）：`typeOfNode` 按定义折算路线
# （`T0Atoms.lean` 175 行），G1–G7 零需求。
CLOSED_KC_T0 = (
    "nliKcblrqcR0_0_3",
    "nliKcblrqcR0_1_3",
    "nliKcblrqcR0_2_2",
)
# 2 条 Kc azim 几何桥（`kc-geom-bridge-w1`，2026-12-01）：`AzimBridge.lean` 454 行；
# `5490182221`/`2570626711` 的 LP 已真证，只差 azimDart→dihY 几何桥。
CLOSED_KC_AZIM = (
    "nliKcblrqcAzimTriHi",
    "nliKcblrqcAzimNontri",
)

# SPLIT_MAP 注记 -> campaign ENGINE 标签。注记本身是 direct-split-w1 的路由
# 标签；这里按 campaign 统一词表归并。`farm/engine` 由上面的 T11 census 逐名
# 细分（默认 FARM-EMIT），不在此表。
NOTE_TO_ENGINE = {
    "linear-linarith": "MATH-REDUCE",
    "gamma4-corner": "CORNER-TABLE",
    "lp-table": "LP-GATED",
    "LP-shared": "LP-GATED",
    "row-LP-pool-shared": "LP-GATED",
    "false-row-LP-pool-shared": "LP-GATED",
    "tausum-row-LP-pool-shared": "LP-GATED",
    "GLUE": "GLUE",
    "MATH-REDUCE": "MATH-REDUCE",
    "azim-tri-lo": "KC-GEOM-BRIDGE",
    "azim-tri-hi": "KC-GEOM-BRIDGE",
    "azim-nontri-GLUE-CANDIDATE": "GLUE-CANDIDATE",
}

# 2 条真实 `*Ids` 桩（LP 127/127、Kc 28/28）。三条 VACUOUS 影子
# （Ox/Main/Pack）已随 2026-12-01 non-LP fallback DEF-FIX 退役；不得恢复。
IDS_ENGINE = {
    "nliLpIneqsIds": "LP-GATED",
    "nliKcblrqcIneqDefIds": "LP-GATED",
}

# NLI52_MAP.tsv（nli-map52-w1，2026-11-16）的 route_tag：
# - rest 默认 CERTTM2-ENGINE；`nliRestZTGIJCF4_*` = ZTGIJCF4-KIT；
# - tsk 默认 CERTTM2-ENGINE；`nliTskIYOUOBFsharpv2` = MATH-REDUCE（§1.6）。
REST_TSK_DEFAULT_ENGINE = "CERTTM2-ENGINE"
REST_ZTG_PREFIX = "nliRestZTGIJCF4_"
REST_ZTG_ENGINE = "ZTGIJCF4-KIT"
TSK_EXCEPTIONS = {"nliTskIYOUOBFsharpv2": "MATH-REDUCE"}

FAMILY_ORDER = ["Ox", "LP", "T11", "Kc", "rest", "Tsk", "Pack"]

# ---------------------------------------------------------------- lexing

DECL_RE = re.compile(
    r"^(?P<indent>[ \t]*)"
    r"(?P<attrs>@\[[^\n]*\][ \t]*)?"
    r"(?P<mods>(?:private|protected|noncomputable|partial|unsafe|scoped|local|rec)[ \t]+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|example|axiom|opaque|class|structure|inductive)"
    r"(?:[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_'!]*))?",
    re.M,
)
STUB_RE = re.compile(r":=[ \t]*sorry[ \t]*$", re.M)
COMPONENT_RE = re.compile(r"^分量\s*(\d+)/6")
BLOCK_START_RE = re.compile(r"/-!")


def strip_comments(text: str) -> str:
    """移除 Lean 块注释（可嵌套）与行注释，保持字符偏移/行号不变。

    双引号字符串按原样复制，避免把字符串里的 `--` / `/-` 误当注释。
    `-/` 只出现在注释里；未闭合块注释按到文件尾处理。
    """
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        if depth == 0 and in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            out.append(" ")
            out.append(" ")
            i += 2
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append(" ")
                out.append(" ")
                i += 2
                continue
            if text.startswith("-/", i):
                depth -= 1
                out.append(" ")
                out.append(" ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                out.append(" " * (n - i))
                i = n
            else:
                out.append(" " * (j - i))
                i = j
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def line_starts(text: str) -> list[int]:
    starts = [0]
    for m in re.finditer("\n", text):
        starts.append(m.end())
    return starts


def pos_to_line(starts: list[int], pos: int) -> int:
    return bisect.bisect_right(starts, pos)


@dataclass
class Decl:
    name: str
    kind: str
    line: int          # 声明头（theorem/lemma/...）所在行，1-based
    stub: bool         # 证明体恰为 `:= sorry`（允许其前换行）
    stub_line: int     # `:= sorry` 所在行（非 stub 为 0）
    block: str         # 最近的前置 `/-!` 注释块标注（首行摘要）


def block_annotations(text: str) -> list[tuple[int, str]]:
    """返回 (line, first-line-summary) 的前置 `/-! ###` 标题块列表。

    只收标题块（`/-!` 后紧跟 `#` 的块）；`/-! **...` 这类过程注记由外层
    标题块统辖，不单独作为「所在块」标注。
    """
    starts = line_starts(text)
    blocks: list[tuple[int, str]] = []
    for m in BLOCK_START_RE.finditer(text):
        end = text.find("-/", m.end())
        body = text[m.end(): end if end != -1 else len(text)]
        head = body.lstrip()
        if not head.startswith("#"):
            continue
        first = ""
        for raw in head.splitlines():
            s = raw.strip().lstrip("#").strip()
            if s:
                first = s
                break
        blocks.append((pos_to_line(starts, m.start()), first[:120]))
    return blocks


def scan_lean(path: Path, default_block: str = "") -> list[Decl]:
    text = path.read_text(encoding="utf-8")
    clean = strip_comments(text)
    starts = line_starts(clean)
    blocks = block_annotations(text)
    block_lines = [b[0] for b in blocks]

    matches = list(DECL_RE.finditer(clean))
    decls: list[Decl] = []
    for idx, m in enumerate(matches):
        name = m.group("name")
        if not name:
            continue
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        chunk = clean[m.start():end]
        stub_m = STUB_RE.search(chunk)
        line = pos_to_line(starts, m.start())
        stub_line = pos_to_line(starts, m.start() + stub_m.start()) if stub_m else 0
        bpos = bisect.bisect_right(block_lines, line) - 1
        block = blocks[bpos][1] if bpos >= 0 else default_block
        decls.append(
            Decl(
                name=name,
                kind=m.group("kind"),
                line=line,
                stub=stub_m is not None,
                stub_line=stub_line,
                block=block,
            )
        )
    return decls


# ---------------------------------------------------------------- sources


@dataclass(frozen=True)
class SplitRow:
    front: str
    subdebt: str
    registry_id: str
    note: str
    seq: int  # split_map 数据行 1-based 全序（1..496）


def parse_split_map(path: Path) -> list[SplitRow]:
    rows: list[SplitRow] = []
    with path.open(encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        if header != ["front", "subdebt", "registry_id", "note"]:
            raise SystemExit(
                f"ERROR: split_map 表头不符：{header}（期望 front/subdebt/registry_id/note）"
            )
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            parts = line.split("\t")
            if len(parts) != 4:
                raise SystemExit(
                    f"ERROR: split_map 第 {len(rows) + 2} 行列数 {len(parts)} != 4：{line!r}"
                )
            front, subdebt, registry_id, note = parts
            rows.append(SplitRow(front, subdebt, registry_id, note, len(rows) + 1))
    return rows


PQ_RE = re.compile(r"SORRIED\s+(\d+)\s*（[^）]*声明级")


def parse_pq_sorried(path: Path) -> int:
    text = path.read_text(encoding="utf-8")
    # 只在文件头（`## 0. 当前里程碑` 之前）取数，避免匹配 §8 历史日志里的旧数字。
    head = text.split("\n## 0.", 1)[0]
    m = PQ_RE.search(head)
    if not m:
        raise SystemExit(
            "ERROR: 无法从 pq 文件头解析声明级 SORRIED 数"
            "（期望形如 `SORRIED 445（2026-12-01 声明级，...`）"
        )
    return int(m.group(1))


# ---------------------------------------------------------------- classify


def family_of(name: str) -> str:
    if name.startswith("nliOx3q1h"):
        return "Ox"
    if name.startswith("nliLp") or name.startswith("lpIneqs_") or name.startswith(
        "certifiedIneqHolds"
    ):
        return "LP"
    if name.startswith("nliT11_") or name.startswith("nliMainNonlinearTerminalV11"):
        return "T11"
    # T11 `DeltaSupply` 桥 helper（2026-12-10 `e43311785` 的 782/755 真证引入；
    # 名字不带 `nliT11_` 前缀，但位于 T11 分量块内）。
    if name.startswith("deltaSupply"):
        return "T11"
    if name.startswith("nliKcblrqc"):
        return "Kc"
    if name.startswith("nliRest"):
        return "rest"
    if name.startswith("nliTsk"):
        return "Tsk"
    if name.startswith("nliPack"):
        return "Pack"
    return "UNKNOWN"


def engine_tag(name: str, row: SplitRow | None, status: str) -> str:
    fam = family_of(name)
    if row is not None:
        note = row.note
        if fam == "T11":
            # T11 的闭合路线以 campaign §1.9 census 的逐 branch route_tag 为准
            # （ENGINE-LEAF 21 / FARM-EMIT 85 / MATH-REDUCE 3）；split_map 的
            # `LP-shared` 注记是 registry 共享维度的第二条信息，不覆盖路线。
            if status == "closed":
                if name in CLOSED_T11_GLUE:
                    return "GLUE"
                if name in CLOSED_T11_ENGINE_LEAF or name in CLOSED_T11_SLICE_A:
                    return "ENGINE-LEAF"
                return "MATH-REDUCE"
            if name in T11_ENGINE_LEAF:
                return "ENGINE-LEAF"
            if name in T11_MATH_REDUCE:
                return "MATH-REDUCE"
            return "FARM-EMIT"
        if fam == "Ox":
            if status == "closed":
                return "MATH-REDUCE"
            if note == "gamma4-corner":
                return "CORNER-TABLE"
            return NOTE_TO_ENGINE.get(note, "UNKNOWN")
        if fam == "LP" and status == "closed":
            # 现仅 1 件（CLOSED_LP_G5，G5 全盒 hleaf 闭合）；后续 LP 闭合件
            # 若走别的 engine，须先扩此分支再入账。
            return "ENGINE-LEAF"
        return NOTE_TO_ENGINE.get(note, "UNKNOWN")
    if name in IDS_ENGINE:
        return IDS_ENGINE[name]
    if fam == "rest":
        if name.startswith(REST_ZTG_PREFIX):
            return REST_ZTG_ENGINE
        return REST_TSK_DEFAULT_ENGINE
    if fam == "Tsk":
        return TSK_EXCEPTIONS.get(name, REST_TSK_DEFAULT_ENGINE)
    return "UNKNOWN"


# ---------------------------------------------------------------- build


@dataclass
class AtlasRow:
    name: str
    family: str
    subdebt_seq: str
    registry_id: str
    status: str
    file_line: str
    engine_tag: str


def build(repo: Path, split_map_path: Path, include_closed: bool, pq_path: Path):
    nli_decls = scan_lean(repo / NLI_REL)
    kc_decls = scan_lean(
        repo / KC_SPLIT_REL,
        default_block="NliKcblrqcSplit 模块头（direct-split-w1，30 条 Kc 原子）",
    )
    all_decls: list[tuple[str, Decl]] = [(NLI_REL, d) for d in nli_decls] + [
        (KC_SPLIT_REL, d) for d in kc_decls
    ]

    by_name: dict[str, Decl] = {}
    rel_by_name: dict[str, str] = {}
    dupes = []
    for rel, d in all_decls:
        if d.name in by_name:
            dupes.append(d.name)
        by_name[d.name] = d
        rel_by_name[d.name] = rel
    if dupes:
        raise SystemExit(f"ERROR: 源文件内声明重名：{sorted(set(dupes))}")

    # 块注释族标注交叉核对（Nli.lean 的六个 `/-! #### 分量 N/6` 块）：
    # 2=Ox / 3=T11 / 4=LP / 5=Pack / 6=Kc；1=混合装配块按名字前缀归族。
    block_expect = {2: "Ox", 3: "T11", 4: "LP", 5: "Pack", 6: "Kc"}
    bad_blocks: list[str] = []
    for d in nli_decls:
        m = COMPONENT_RE.match(d.block)
        if not m:
            continue
        expect = block_expect.get(int(m.group(1)))
        if expect is not None and family_of(d.name) != expect:
            bad_blocks.append(
                f"{NLI_REL}:{d.line} {d.name} 在分量 {m.group(1)}/6"
                f"（期望 {expect}）但名前缀归为 {family_of(d.name)}"
            )
    if bad_blocks:
        raise SystemExit(
            "ERROR: 声明名与所在 `分量 N/6` 块注释族标注不一致"
            f"（{len(bad_blocks)} 条）：\n  " + "\n  ".join(bad_blocks[:10])
        )
    kc_bad = [d.name for d in kc_decls if family_of(d.name) != "Kc"]
    if kc_bad:
        raise SystemExit(
            f"ERROR: NliKcblrqcSplit 出现非 Kc 声明（{len(kc_bad)}）：{kc_bad[:10]}"
        )

    stubs = [d for _, d in all_decls if d.stub]
    stub_names = {d.name for d in stubs}

    split_rows = parse_split_map(split_map_path)
    if len(split_rows) != 496:
        raise SystemExit(
            f"ERROR: split_map 行数 {len(split_rows)} != 496（direct-split-w1 冻结口径）"
        )
    front_counts = Counter(r.front for r in split_rows)
    if dict(front_counts) != EXPECTED_FRONT_COUNTS:
        raise SystemExit(
            "ERROR: split_map 族行数漂移："
            f"{dict(front_counts)} != {EXPECTED_FRONT_COUNTS}"
        )
    # SPLIT_MAP.md §1–§4 的 front -> 族分类必须与子债名前缀一致。
    bad_front = [
        f"{r.subdebt}（front {r.front}）"
        for r in split_rows
        if family_of(r.subdebt) != FRONT_FAMILY[r.front]
    ]
    if bad_front:
        raise SystemExit(
            f"ERROR: {len(bad_front)} 个 split_map 子债名前缀与 SPLIT_MAP 族分类不符："
            f"{bad_front[:10]}"
        )
    split_names = [r.subdebt for r in split_rows]
    if len(set(split_names)) != len(split_names):
        bad = [n for n, c in Counter(split_names).items() if c > 1]
        raise SystemExit(f"ERROR: split_map 子债名重复：{bad}")

    # ---- 已闭件：46 Ox 线性（注记+前缀双条件）+ 29 T11 具名（5 GLUE/MATH +
    # 19 ENGINE-LEAF + 5 切片 A）+ 1 LP（G5）----
    ox_linear = [
        r
        for r in split_rows
        if r.note == CLOSED_OX_LINEAR_NOTE
        and r.subdebt.startswith(CLOSED_OX_LINEAR_PREFIX)
    ]
    if len(ox_linear) != 46:
        raise SystemExit(
            f"ERROR: Ox 线性已闭件 {len(ox_linear)} != 46"
            "（split_map 注记 linear-linarith 与 n0_i 前缀对不上）"
        )
    t11_closed = [r for r in split_rows if r.subdebt in CLOSED_T11]
    if {r.subdebt for r in t11_closed} != set(CLOSED_T11):
        missing = set(CLOSED_T11) - {r.subdebt for r in t11_closed}
        raise SystemExit(f"ERROR: split_map 缺已闭 T11 件：{sorted(missing)}")
    lp_closed = [r for r in split_rows if r.subdebt in set(CLOSED_LP_G5) | set(CLOSED_KC_WAVE_A) | set(CLOSED_KC_T0) | set(CLOSED_KC_AZIM) | set(CLOSED_LP_T11_SHARED) | set(CLOSED_LP_SYM_REV) | set(CLOSED_LP_569) | set(CLOSED_LP_BATCHA) | set(CLOSED_KC_BATCHA) | set(CLOSED_KC_Q3)]
    if {r.subdebt for r in lp_closed} != set(CLOSED_LP_G5) | set(CLOSED_KC_WAVE_A) | set(CLOSED_KC_T0) | set(CLOSED_KC_AZIM) | set(CLOSED_LP_T11_SHARED) | set(CLOSED_LP_SYM_REV) | set(CLOSED_LP_569) | set(CLOSED_LP_BATCHA) | set(CLOSED_KC_BATCHA) | set(CLOSED_KC_Q3):
        missing = (set(CLOSED_KC_WAVE_A) | set(CLOSED_KC_T0) | set(CLOSED_KC_AZIM) | set(CLOSED_LP_T11_SHARED) | set(CLOSED_LP_SYM_REV) | set(CLOSED_LP_569) | set(CLOSED_LP_BATCHA) | set(CLOSED_KC_BATCHA) | set(CLOSED_KC_Q3)) - {r.subdebt for r in lp_closed}
        raise SystemExit(f"ERROR: split_map 缺已闭 LP 件：{sorted(missing)}")
    closed_expected = (
        {r.subdebt for r in ox_linear}
        | set(CLOSED_T11)
        | set(CLOSED_LP_G5)
        | set(CLOSED_KC_WAVE_A)
        | set(CLOSED_KC_T0)
        | set(CLOSED_KC_AZIM)
        | set(CLOSED_LP_T11_SHARED)
        | set(CLOSED_LP_SYM_REV)
        | set(CLOSED_LP_569)
        | set(CLOSED_LP_5735)
        | set(CLOSED_KC_AZIM_5735)
        | set(CLOSED_LP_829_W1)
        | set(CLOSED_LP_829_W23)
        | set(CLOSED_LP_BATCHA)
        | set(CLOSED_KC_BATCHA)
        | set(CLOSED_KC_Q3)
        | set(CLOSED_LP_G23SWEEP)
        | set(CLOSED_LP_V10RES)
        | set(CLOSED_OX_SUBSUMPTION)
        | set(CLOSED_OX_N1I30)
        | set(CLOSED_OX_N3I30)
        | set(CLOSED_OX_F1)
        | set(CLOSED_OX_W1)
    )
    if len(closed_expected) != 240:
        raise SystemExit(f"ERROR: 已闭清单 {len(closed_expected)} != 240")

    missing_decls = [r.subdebt for r in split_rows if r.subdebt not in by_name]
    if missing_decls:
        raise SystemExit(
            f"ERROR: {len(missing_decls)} 个 split_map 子债在源文件中无同名声明"
            f"（改名/搬移漂移？）：{missing_decls[:10]}"
        )

    closed_observed = {
        r.subdebt for r in split_rows if not by_name[r.subdebt].stub
    }
    if closed_observed != closed_expected:
        extra = sorted(closed_observed - closed_expected)
        back = sorted(closed_expected - closed_observed)
        raise SystemExit(
            "ERROR: 已闭集合漂移——"
            f"源文件内有 {len(closed_observed)} 个非 sorry 子债，登记清单 {len(closed_expected)}；"
            f"未登记已闭={extra[:10]}，登记了但仍 sorry/缺失={back[:10]}"
        )
    open_sub = {
        r.subdebt for r in split_rows if by_name[r.subdebt].stub
    }
    if len(open_sub) != 256:
        raise SystemExit(f"ERROR: open 子债 {len(open_sub)} != 256")

    not_scanned = open_sub - stub_names
    if not_scanned:
        raise SystemExit(f"ERROR: open 子债未出现在 := sorry 普查：{sorted(not_scanned)[:10]}")

    top_stubs = stub_names - {r.subdebt for r in split_rows}
    top_fam = Counter(family_of(n) for n in top_stubs)
    # 非子债桩 = 34 rest + 2 Tsk + 2 条真实 `*Ids`（LP/Kc）
    # （`nliRestQITNPEA1_1_2` 与 `nliTskIYOUOBFsharpv2` 已真证，故 rest 35→34、Tsk 3→2）。
    expect_top = Counter({"rest": 34, "Tsk": 2, "LP": 1, "Kc": 1})
    if len(top_stubs) != 38 or top_fam != expect_top:
        raise SystemExit(
            f"ERROR: 非子债桩 {len(top_stubs)} / 族分布 {dict(top_fam)} 漂移"
            f"（期望 40 / {dict(expect_top)}；Ids 说明见脚本头）"
        )
    # 两条顶桩必须恰是真实 `*Ids`（防止同名族顶债漂移顶替）。
    for fam in ("LP", "Kc"):
        names = sorted(n for n in top_stubs if family_of(n) == fam)
        if len(names) != 1 or names[0] not in IDS_ENGINE:
            raise SystemExit(
                f"ERROR: {fam} 族顶桩 {names} 不是已登记的 `*Ids` 影子"
                f"（期望 {[n for n in IDS_ENGINE if family_of(n) == fam]}）"
            )

    if len(stub_names) != len(stubs):
        raise SystemExit("ERROR: stub 名字去重后数量不符")
    # 文件桩口径 = Nli.lean + KcSplit 两个文件的 := sorry 总数；验收锥另含
    # 4 个直挂父债与 1 条 hLP，但不再含已退役的三条 VACUOUS *Ids。
    nli_stubs = sum(1 for d in nli_decls if d.stub)
    kc_stubs = sum(1 for d in kc_decls if d.stub)
    total_stubs = len(stubs)
    pq_count = parse_pq_sorried(pq_path)
    if total_stubs + CONE_ONLY_COUNT != pq_count:
        raise SystemExit(
            f"ERROR: 文件内 := sorry 总数 {total_stubs} + 锥内非桩 {CONE_ONLY_COUNT}"
            f" != pq 文件头 SORRIED {pq_count}——不写文件"
        )

    # ---- 组行 ----
    rows: list[AtlasRow] = []
    split_by_name = {r.subdebt: r for r in split_rows}
    for _, d in all_decls:
        if d.stub:
            status = "open"
        elif d.name in closed_expected:
            status = "closed"
            if not include_closed:
                continue
        else:
            # 已证但不在 496 具名件的顶债（Rqwuddu/wt0/...）不属于本台账。
            continue
        r = split_by_name.get(d.name)
        rows.append(
            AtlasRow(
                name=d.name,
                family=family_of(d.name),
                subdebt_seq=str(r.seq) if r else "-",
                registry_id=r.registry_id if r else "-",
                status=status,
                file_line=f"{rel_by_name[d.name]}:{d.line}",
                engine_tag=engine_tag(d.name, r, status),
            )
        )

    fam_rank = {f: i for i, f in enumerate(FAMILY_ORDER)}
    rows.sort(
        key=lambda x: (
            fam_rank.get(x.family, 99),
            10**9 if x.subdebt_seq == "-" else int(x.subdebt_seq),
            x.file_line,
            x.name,
        )
    )

    open_rows = [r for r in rows if r.status == "open"]
    if len(open_rows) != total_stubs:
        raise SystemExit(
            f"ERROR: atlas open 行 {len(open_rows)} != 文件内 := sorry {total_stubs}"
        )
    if include_closed and len(rows) != total_stubs + 96:
        raise SystemExit(
            f"ERROR: --include-closed 行数 {len(rows)} != {total_stubs} + 96"
        )

    stats = {
        "nli_decls": len(nli_decls),
        "kc_decls": len(kc_decls),
        "nli_stubs": nli_stubs,
        "kc_stubs": kc_stubs,
        "total_stubs": total_stubs,
        "cone_only_count": CONE_ONLY_COUNT,
        "pq_count": pq_count,
        "split_total": len(split_rows),
        "open_sub": len(open_sub),
        "closed": len(closed_observed),
        "top_stubs": len(top_stubs),
        "top_fam": dict(sorted(top_fam.items())),
        "rows": len(rows),
        "open_rows": len(open_rows),
        "closed_rows": len(rows) - len(open_rows),
    }
    return rows, stats


# ---------------------------------------------------------------- output


def render_tsv(rows: list[AtlasRow]) -> str:
    header = [
        "declaration",
        "family",
        "subdebt_seq",
        "registry_id",
        "status",
        "file_line",
        "engine_tag",
    ]
    lines = ["\t".join(header)]
    for r in rows:
        fields = [
            r.name,
            r.family,
            r.subdebt_seq,
            r.registry_id,
            r.status,
            r.file_line,
            r.engine_tag,
        ]
        for f in fields:
            if "\t" in f or "\n" in f:
                raise SystemExit(f"ERROR: TSV 字段含制表符/换行：{f!r}")
        lines.append("\t".join(fields))
    return "\n".join(lines) + "\n"


def write_atomic(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=path.name + ".", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def print_summary(rows: list[AtlasRow], stats: dict) -> None:
    print("-- 族 × 状态 --")
    fam_counts = Counter((r.family, r.status) for r in rows)
    for fam in FAMILY_ORDER:
        o = fam_counts.get((fam, "open"), 0)
        c = fam_counts.get((fam, "closed"), 0)
        if o or c:
            print(f"  {fam:5s} open={o:3d} closed={c:3d}")
    print("-- engine_tag --")
    for tag, n in sorted(Counter(r.engine_tag for r in rows).items()):
        print(f"  {tag:20s} {n:3d}")
    print("-- 关键对账 --")
    print(
        f"  stubs: Nli.lean {stats['nli_stubs']} + KcSplit {stats['kc_stubs']}"
        f" = {stats['total_stubs']}; + cone-only {stats['cone_only_count']}"
        f" = pq {stats['pq_count']}"
    )
    print(
        f"  split_map: {stats['split_total']} = {stats['open_sub']} open"
        f" + {stats['closed']} closed; top-level stubs={stats['top_stubs']}"
        f" {stats['top_fam']}"
    )
    print(
        f"  rows: {stats['rows']} (open {stats['open_rows']},"
        f" closed {stats['closed_rows']})"
    )
    print(
        "  note: pq 构成含 4 直挂 + 1 hLP（非 `:= sorry`）；本台账按桩普查，"
        "并保留 2 条真实 `*Ids`，故文件桩数 + 3 = pq SORRIED。"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="生成/校验 NLI `:= sorry` 机读台账（默认写 docs/nli-debt-atlas.tsv）"
    )
    here = Path(__file__).resolve()
    default_repo = here.parent.parent if here.parent.name == "scripts" else Path.cwd()
    ap.add_argument("--repo", type=Path, default=default_repo, help="仓库根（默认脚本上级）")
    ap.add_argument(
        "--split-map",
        type=Path,
        default=DEFAULT_SPLIT_MAP,
        help="direct-split-w1 split_map.tsv（只读；默认 ~/c17_backup/...）",
    )
    ap.add_argument("--pq", type=Path, default=None, help="pq 文件（默认 <repo>/docs/priority-queue.md）")
    ap.add_argument("--out", type=Path, default=None, help="输出 TSV（默认 <repo>/docs/nli-debt-atlas.tsv）")
    ap.add_argument("--check", action="store_true", help="只校验，不写文件")
    ap.add_argument("--include-closed", action="store_true", help="包含 96 条已闭子债")
    ap.add_argument("--summary", action="store_true", help="打印族/标签/对账摘要")
    args = ap.parse_args(argv)

    repo = args.repo.resolve()
    pq = args.pq or (repo / PQ_REL)
    out = args.out or (repo / OUT_REL)
    split_map = args.split_map.expanduser().resolve()

    if not split_map.is_file():
        raise SystemExit(f"ERROR: split_map 不存在：{split_map}（用 --split-map 指定）")
    if not (repo / NLI_REL).is_file() or not (repo / KC_SPLIT_REL).is_file():
        raise SystemExit(f"ERROR: 源文件缺失（--repo {repo}）")
    if not pq.is_file():
        raise SystemExit(f"ERROR: pq 不存在：{pq}")

    try:
        rows, stats = build(repo, split_map, args.include_closed, pq)
    except SystemExit as e:
        print(str(e), file=sys.stderr)
        print("FAIL: atlas 未写入（防漂移刹车）", file=sys.stderr)
        return 1

    print("== nli_debt_atlas self-check ==")
    print(
        f"stubs: Nli.lean {stats['nli_stubs']} + KcSplit {stats['kc_stubs']}"
        f" = {stats['total_stubs']}; + cone-only {stats['cone_only_count']}"
        f" == pq {stats['pq_count']}  OK"
    )
    print(
        f"split_map: {stats['split_total']} = {stats['open_sub']} open +"
        f" {stats['closed']} closed  OK"
    )
    print(
        f"top-level stubs: {stats['top_stubs']} {stats['top_fam']}"
        "  (34 rest + 2 Tsk + 2 real *Ids)"
    )
    print(
        f"atlas rows: {stats['rows']} (open {stats['open_rows']},"
        f" closed {stats['closed_rows']})"
    )
    if args.summary:
        print_summary(rows, stats)

    if args.check:
        print("PASS (--check: 不写文件)")
        return 0

    text = render_tsv(rows)
    write_atomic(out, text)
    print(f"WROTE {out} ({stats['rows']} 行 + 表头)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
