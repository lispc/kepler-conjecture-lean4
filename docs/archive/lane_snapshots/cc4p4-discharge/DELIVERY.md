# DELIVERY — 车道 cc4p4-discharge

- 基线: `b30bad7663e97b1b09e538eb45456423545446ac`（SF-53 应用提交，BASE_COMMIT.txt 同）
- 交付文件: `PackingAuto4.lean`（本目录，与工作区逐字节一致，MD5 见 MD5SUMS）
- 范围: 仅 `lean/Kepler/Text/PackingAuto4.lean`；零 git 操作；零新 import；
  新增行零 `sorry`/`admit`/`native_decide`。

## 1. 逐桩清单（20/20 全部 discharge；行号 = 新文件行号）

| # | 桩名 | 新行号 | PA3 正本（全部已证、零 sorryAx） | 证明摘要 |
|---|------|--------|--------------------------------|----------|
| 1 | LXDEYBO | :361 | `LXDEYBO_concl` | p4aModel4 打包 + `rw [← p4aSizeCast]` + `exact_mod_cast` |
| 2 | MTMLSRF | :372 | `MTMLSRF_concl` | p4aModel4 + obtain/重装（accessor defeq） |
| 3 | WKR_COMPTED | :392 | `p3h_WKR_COMPTED` | p4aModel4 + `Finset.mem_coe.mpr`（Set/Finset 成员形差） |
| 4 | CHQSQEY | :409 | `CHQSQEY_concl` | 同 1 |
| 5 | THREE_LE_CC_CARD | :420 | `p3h_THREE_LE_CC_CARD` | card 陈述 defeq 直 exact |
| 6 | UNPNFVW | :464 | `UNPNFVW_concl` | 同 1（谓词 ccQyP4） |
| 7 | IPVICGW_C33 | :543 | `p3i_IPVICGW_C33` | 变体 B（四合一前提 h） |
| 8 | UNIQUE_QY | :550 | `p3i_UNIQUE_QY` | 变体 A，defeq 直 exact |
| 9 | UNIQUE_QY2 | :561 | `p3i_UNIQUE_QY2` | 同 8 |
| 10 | IPVICGW_C43_C44 | :572 | `p3i_IPVICGW_C43_C44` | 变体 B |
| 11 | EXISTS_QY_CARD5 | :579 | `p3i_EXISTS_QY_CARD5` | 变体 B（∃ 体 defeq） |
| 12 | CARD5_1074_LE_QYI | :635 | `p3i_CARD5_1074_LE_QYI` | 变体 B + 9 前提逐位直传（spine/qy/azim 常量同字面） |
| 13 | PRE_IPVICGW | :652 | `p3i_PRE_IPVICGW` | 变体 B |
| 14 | CC_CARD_LESS_THAN_5 | :660 | `p3i_CC_CARD_LESS_THAN_5` | 变体 A |
| 15 | IPVICGW | :669 | `IPVICGW_concl` | 变体 A（∀ 结论 defeq） |
| 16 | RSIWAMP | :678 | `RSIWAMP_concl` | 变体 A |
| 17 | UTEOITF | :739 | `UTEOITF_concl` | 变体 A |
| 18 | GRHIDFA_ALT | :748 | `p3k_GRHIDFA_ALT` | 变体 A |
| 19 | LUIKGMH | :764 | `LUIKGMH_concl` | 变体 A |
| 20 | GRHIDFA | :775 | `GRHIDFA_concl` | 变体 A（capstone False） |

## 2. 每桩 `#print axioms` 原文（探针 = lean/ProbeLane.lean，新鲜 olean，EXIT=0）

20 枚输出完全同形，例如：

```
'Kepler.Text.LXDEYBO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（其余 19 枚仅名字不同：MTMLSRF / WKR_COMPTED / CHQSQEY / THREE_LE_CC_CARD /
UNPNFVW / IPVICGW_C33 / UNIQUE_QY / UNIQUE_QY2 / IPVICGW_C43_C44 /
EXISTS_QY_CARD5 / CARD5_1074_LE_QYI / PRE_IPVICGW / CC_CARD_LESS_THAN_5 /
IPVICGW / RSIWAMP / UTEOITF / GRHIDFA_ALT / LUIKGMH / GRHIDFA——
无任何 sorryAx。）配套实测：PA3 侧 20 枚正本同批探针亦全部
`[propext, Classical.choice, Quot.sound]`。

## 3. 所用桥与新增 kit（+75 行，`p4a*` 私件 7 枚，位于 §2 首桩前）

**结构性发现**: §2c 桥（`toV11` / `p4_real_model_of_sumfix` / `p4_model4_of_sumfix`）
声明在 §2 桩之后，Lean 同文件禁前向引用 → TASK 预估的"经 §2c 引擎每桩 1–3 行"
在桩位置不可见。处置：在 LXDEYBO 桩前镜像 §2c 核心为前向 kit：

- `p4aToV11`（toV11 逐字同构，字面列表 → accessor iota-塌缩 defeq）
- `p4aPeriodicIff`（periodic Eq↔periodicPropP4 Iff 渲染互换）
- `p4aRealModel`（33 合取 real-model 运输，premise-slot = SF-53 修正后的 sumfix）
- `p4aBoolModel`（bool-model 运输，6 周期性合取换渲染）
- `p4aModel4`（四前提打包器 = §2c p4_model4_of_sumfix 镜像）
- `p4aSizeNat` / `p4aSizeCast`（cc_size_v11 ↔ ccSizeP4 尺寸桥）

§2c 原桥一字未动（仍为全真证；后续消孪生波可令 §2c 转 `p4a*` 别名——属编排者裁决项）。

## 4. 计数与冻结自检

- PA4 代码 sorry: **29 → 9**（剩 9 枚全在 §4/§5 cellParams/bump 簇，本车道范围外；
  另有 3 处注释提及 sorry 未动）。
- 行数: 删 20 行（逐一核对全为被替换的 `… := by sorry` 行，diff 实证 0 条非 sorry 删行）；
  增 171 行；净 +151；文件 2339 → 2490 行。
- 禁词: 新增行 grep `sorry|admit|native_decide` = 0 处。
- 陈述冻结: 20 条被删 sorry 行的陈述前缀（去 ` sorry` 尾）在新增行**逐字重现**，
  机械校验全过（while-grep -F 循环零 MISSING）；既有非 sorry 行一字未改
  （kit 为纯插入，20 桩仅整行替换 `:= by sorry` 尾）。
- 陈述问题/SF 提案: **无**（SF-53 后 20 桩全部与 PA3 正本对齐可证；无需新提案）。

## 5. 验证链（三道）

1. 迭代: `lake env lean Kepler/Text/PackingAuto4.lean` 0 error 自然退出；
2. 终验: 锁构建 `lock_build nice -n 19 lake build Kepler.Text.PackingAuto4`
   → `Build completed successfully (8695 jobs)`，EXIT=0（全树，含下游 PackingConcl）；
3. 审计: 探针 20/20 axioms 恰为 `[propext, Classical.choice, Quot.sound]`
   （⚠ 必须在构建后跑——构建前旧 olean 会假报 sorryAx）。

## 6. 未 discharge 桩

无（20/20）。剩余 9 枚 §4/§5 桩为后续车道目标，未触碰。
