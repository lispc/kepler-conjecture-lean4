# DELIVERY — lane `lf-alpha-w4`（LocalFan α2 机械补槽 · 其余全部消费文件）

日期：2026-10-28 · 基线：主仓 `main` @ 8fbc3452（只读，未动）· 工作区 `/tmp/lf-alpha-w4/`

## 0. 交付物（`$S/lf-alpha-w4/`）

| 文件 | 内容 |
|---|---|
| `patch-LocalAuto7.diff` | **本车道唯一实体补丁**（2 处，+2/−2 行） |
| `APPLYCHECK.log` | 14 文件逐一 apply/核验结论 |
| `DELIVERY.md` | 本文件 |

## 1. ⚠️ 验收方式（如实标注）

**本车道未做任何 lean 编译探针**（按车道约束：机械补槽依赖 α2 后的新 LA1 olean，
单文件无法独立验证）。验证手段为三层：
1. 逐处上下文人工核对（每处均查看了外层定理陈述与证明体）；
2. `git apply` 正向自测 + 应用结果与预期文件 `cmp` 逐字节一致 + 反向 apply 复原原文件
   （三关全过，见 APPLYCHECK.log）；
3. 主仓 tracked 零改动（基线 8fbc3452 = 现仓文件）。**真实编译由编排者阶段三统一做**：
   将 `patch-LocalAuto7.diff` 与 LA1/AB/FBK/LA35 诸补丁同批应用后 build。

## 2. 实测普查（vs 普查估计）

词界 `\b(ConvexLocalFan|LocalFan)\b` 全 Text 实测 **22 文件**（与普查 §3 口径吻合）：

- 排除户 6：LocalAuto1 / AzimBridge / FanBaseKit / LocalAuto35 / LocalAuto36 / TameLp；
- **注释级 2**（普查归入零类，实测证实）：LocalAuto2:42,253、LocalAuto18:81 ——
  均为 docstring 内反引号提及，零代码引用；
- **本车道范围 14 文件**：LA7, LA31, LA37, LA38, LA25, LA14, LA34, LA28,
  LA21, LA22, LA26, LA12, LocalBridge, LocalConcl。

**实测机械改动处数：2**（普查 N≈40 中归属本车道的份额；LA35 17+6、FBK 7+7、AB 2+1、
LA36 2+4、TameLp 1 均在排除户，LA1 的 2 处为 BB∨ 零改动类）。本车道另实测
**BB∨ 相邻 rcases 4 处**（LA12:415、LA26:731、LA34:499、LA38:3172）——逐处核实均为
`k ≤ 3 ∨ ConvexLocalFan …` 末槽分支，谓词本身不改，零改动成立。

## 3. 逐文件逐处表

### 3.1 LocalAuto7 — 唯一补丁文件（2 处，模式手册类 1「纯解构」）

| 位置 | 外层定理 | 原文 | 改为 | 依据 |
|---|---|---|---|---|
| LA7:1605 | `LOCAL_FAN_NOT_EMPTY_FF`（h@1604 : `LocalFan V E FF`） | `obtain ⟨hfan, x, hx, hFF, -⟩ := h` | `obtain ⟨hfan, x, hx, hFF, -, -⟩ := h` | 5 分量解构→6 分量；第 6 支（2-正则 ψ）证明体内未用→`-` 清除。末档补 `-` 与 w1 样例 ：12364 同型 |
| LA7:1614 | `LOCAL_FAN_NOT_CARD_FF_GE_2`（h@1613） | `obtain ⟨hfan, x, hx, hFF, hD⟩ := h` | `obtain ⟨hfan, x, hx, hFF, hD, -⟩ := h` | `hD` 为 Dih2k 数据（:1625 用 `hD.1`），保留；ψ 未用→`-`。**无重建点**（:1614-1633 上下文核实无 `⟨…⟩` 重组） |

LA7 其余 LocalFan 接触点（零改动，逐一核实）：
- :1095-1098 `w6a_to_p2`：项级委托 `localFan_p2.of_LocalFan_noIso h hedge`——w1 AB 补丁
  未改该桥签名（grep `patch-AzimBridge.diff` 证实仅动 `localFan_data`/`of_LocalFan`
  的 obtain、加 §5.5 块与文末收据），调用点自动适配，零改动；
- :1458-1462 `IVS_RHO_NODE1_IN_V`：证明体 = `w6a_ivs_mem (w6a_to_p2 h hedge) hv` 纯委托；
- BGMIFTE :2085-2119、FAN_PERIMETER 族 :2131-2162：证明 `sorry`，语句级消费；
- :1449-1514 各假设槽：语句级/委托，无解构（扫描 + 原始名 grep 双重核实）。

### 3.2 其余 13 文件 — 零改动（逐文件依据）

| 文件 | LocalFan 接触形态 | 零改动依据 |
|---|---|---|
| LocalAuto31 | 16 前提（:872-1056 `_hlf/hlf` 多未用、:1173/:1191 Prop 前提）；3 Prop-def 结论槽（:1181/:1197/:1214） | Prop-def 为 `def … : Prop := ∀…` 语句（无证明体）；:872-1056 证明体全 sorry；义务归未来证明者（census §2-B） |
| LocalAuto37 | :840 XRECQNS_UPDATE、:1011-1033 两 sorry；MHAEYJN_prop_p37 def | sorry 槽对合取支数不敏感；语句级 |
| LocalAuto38 | :3157 前提槽（箭头语句）；:3167-3178 BB∨ rcases + `exact h` 委托；hcf 族 :2495-2941 语句级 | BB∨ 分支谓词不改；`exact h` 两侧同型（`ConvexLocalFan (range vv) …`），委托自动适配 |
| LocalAuto25 | `_hlf` 未用 ×13；hlf:613/:759 于 :661/:869 `exact hlf` 委托 | 纯委托（ConvexLocalFan → BBsV39 末槽），同型自动适配（census §2-C 类） |
| LocalAuto14 | h1/h2/h3 : LocalFan 前提驻 :694/:701/:713/:747/:1063 sorry 语句 | 全 sorry，语句级；§4-4/5 的 hedge 曝露红利（可删 hedge）留给恢复车道，非机械改动 |
| LocalAuto34 | :499-502 `rcases hBB.2.2.2 with h3 \| hcf` + `exact hcf`；:136-198/:221/:243 Prop 语句；:2634/:3529 sorry | BB∨ 零改动类；语句级 |
| LocalAuto28 | :1631/:2189 sorry；:2260/:2277 Prop-def 语句 | 语句级 |
| LocalAuto21 | hcf :759/:776（sorry）、_h :789/:795（未用） | 语句级 |
| LocalAuto22 | hcf :1374（sorry） | 语句级 |
| LocalAuto26 | :731 `rcases hv.2.2.2 with hk3 \| hclf` BB∨；:1213-1216 `have hclf : ConvexLocalFan … := by sorry`；:1205 sorry | BB∨ 零改动类；have-sorry 槽不敏感 |
| LocalAuto12 | :407 obtain BB 四件 → :415 `rcases hfan with h3 \| hF`；:418-423 show/rw[TRANS_*] + `exact hF` | BB∨ 零改动类；rw 后同型委托 |
| LocalBridge | `MHAEYJN_prop_bridge` def 语句（:76/:84 在 ∀ 骨架内） | 无证明体 |
| LocalConcl | ZLZTHIC_discharged :709 `:= @ZLZTHIC_p14`；MHAEYJN_discharged :1371 `:= MHAEYJN_p37` | 术语级 wire，α2 后自动重定型（census §2-D），零成本 |

### 3.3 模式手册各类的实测落点

- 类 1（纯解构补 `-⟩`）：**2 处**，均 LA7，均已改；
- 类 2（重建补 ψ / 收据 `localFanEquiv_p35.mpr` / FLAG）：**0 处**——范围内无
  `⟨…⟩` 型 LocalFan/ConvexLocalFan 重建点（全部构造位均为 `exact h*` 委托或 sorry）；
- 类 3（零改动）：BB∨ rcases 4 处 + 纯委托 7 处 + 语句级/sorry 全部其余，均复核留档；
- `refine ⟨?_⟩` 槽式构造（预计自动多一个 goal 的位置）：**范围内无**（全部构造位为
  委托/sorry，无槽式装配 LocalFan 目标）。

## 4. FLAG 清单（均非阻塞）

1. **FLAG-W4-1（跨车道备忘）**：LA7:1098 `localFan_p2.of_LocalFan_noIso h hedge`。
   现状零改动成立的前提是 AB 侧该桥保持 `(h) (hedge)` 签名——w1 补丁已证实未动。
   若后续车道按 α2 红利删其 `hedge` 前提（census §3「三桥可去前提」），须同步删
   LA7:1098 的 `hedge` 实参。留归执行该红利的车道。
2. **FLAG-W4-2（形式记录）**：w1 样例 `patch-LocalAuto35.diff` 部分行使用行尾形式
   `obtain ⟨…⟩ := hfan, -`；本车道按任务模式手册类 1 采用**括号内** `⟨…, hdih, -⟩`。
   语义相同（解构至第 6 分量并清除）；依据：仓内既有惯用法 `, -⟩ :=` 653 处 vs 行尾
   形式 0 处，且 rcases `-` 清除模式无歧义。若编排者要求与 w1 样本逐字同形，2 行各
   一处两字符改写即可，无语义差。
3. **FLAG-W4-3（范围核验记录）**：普查 §1「合计 31 个 Text 文件」为词界口径；实测
   22 文件（与 §3 活性口径一致），其中 LA2/LA18 为注释级、14 文件入本车道、6 户排除。
   普查 §1 表中 LA26 的 BB∨ rcases（:731）未单列，本车道 grep 补录。

## 5. 预算自报（2× 口径）

- 实际 tool 调用：约 19 次（≤55，未触发中途简报线）；耗时约 25 分钟。
- 2× 保守自报：**≈38 次调用 / ≈50 分钟**。远低于 ≤110 次 / ≤2h 上限。
- 主仓 tracked 改动：**0**（`git status --porcelain` 全程空）；未触 `lean/.lake/`、
  未写 `/tmp/lfainteg/`、未运行任何 `lake` 子命令。

## 6. 编排者接入说明

阶段三同批应用顺序建议：LA1/AB/FBK（w1）→ LA35（已备）→ **patch-LocalAuto7.diff**
（与本车道其余 13 文件无交互，应用与否不影响他件）→ 其余车道件。
LA7 补丁上下文行不与任何其他车道补丁重叠（:1602-1618 区无他车道触碰记录）。
编译预期：LA7 两处 `-` 清除第 6 支，无新义务；如 LA7 编译红，优先排查
`of_LocalFan_noIso` 签名是否被他道改动（见 FLAG-W4-1）。
