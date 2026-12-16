# DELIVERY — bodyclosed-w2（W2 桥波：LA18 双桥 + 停波报告）

- 车道：bodyclosed-w2。日期：2026-10-28。基线 HEAD = 010778d3（SF-89b 已落库，主仓 tracked 全程零改动，`git status --porcelain` 空）。
- scratch = /tmp/bcw2/（探针 8 发 + shadow LA18 整编译 1 发，全部串行 + `nice -n 19` + `script` pty）。
- 交付目录 = `$S/bodyclosed-w2/`：`kit-bcw2.diff`、`DELIVERY.md`（本文）、`Evidence.md`、`bcw2_block_source.lean`（桥件独立源，可直接粘贴审阅）、探针日志 8 份。

## 0. 一句话结论

**G-B2 + G-B1 双桥与"以 `CLOSED_SY_p18` 为债根的 `bodyClosed_p23` 完整 discharge 件"已在 LA18 全部建成并编译实证（桥件公理面 = 标准三）；但 LA23 侧的最终换位（`bodyClosed_p23` 体内 `exact` 该件）在当前模块 DAG 下不可能——LA23 无法 import LA18（LA18 → LocalAuto27 → LA24/25/35 → LA23 的既有依赖使任何 LA18-消费文件与 LA23 声明面相撞，已探针实证）。按发车令"不要硬凑"条款停波：LA23 零改动，kit 仅含 LA18 新增 235 行，附 SF-93 解阻提案。SF-89c 未触发（方向判定为正确，见 §3）。**

## 1. 交付物

### 1a. kit-bcw2.diff（LA18 单文件，+235/-0）

自检（主仓内执行，只读操作）：

```
$ git apply --check kit-bcw2.diff   # PASS
$ git apply --stat kit-bcw2.diff
 lean/Kepler/Text/LocalAuto18.lean | 235 +++++++++++++++++++++++++++++++++++++
 1 file changed, 235 insertions(+)
```

`--stat` 只含 `lean/Kepler/Text/LocalAuto18.lean` ✓；插入位置 = Section A 末（`WJSCPRO_p18` 之后、`Section B: IUNBUIG` 之前），零删除、既有陈述一字未动。新增件：

| 件 | 角色 | 公理面（`#print axioms`，dev7.log 实测） |
|---|---|---|
| `bcw2_stableSystem_p18_of_p23` | **G-B2**：`stableSystem_p23 m 0 (Iic (m-1)) a b J f`（f = 后继）→ `∃ Jf, stableSystem_p18 m 0 (Icc 0 (m-1)) (a∘%m) (b∘%m) Jf f` | `[propext, choice, Quot.sound]`（零 sorryAx） |
| `bcw2_bodyClosed_of_SYset` | **G-B1**：`IsClosed (SYset_p18 m A B)`（+ 位移吻合腿 `A (p+1) (q+1) = aR p q`）→ `IsClosed {v : Fin m → V3 | annulus ∧ CONDITION1_SY_p4 aR bR v ∧ CONDITION2_SY_p4 v}` | `[propext, choice, Quot.sound]`（零 sorryAx） |
| `bcw2_bodyClosed_p23_via_SY_p18` | **装配件**：`bodyClosed_p23` 的冻结陈述逐字（SF-89b 全载体形），经 G-B2 + `CLOSED_SY_p18` + G-B1 完整 discharge | `[propext, sorryAx, choice, Quot.sound]`（sorryAx **仅**经叶 `CLOSED_SY_p18` 流入） |
| `bcw2_row_fin` / `bcw2_row_nat`（private） | `rowV3_p18` 的 Fin/ℕ 双读出（LA23 `fw8_row_fin/fw8_row_nat` 形状，LA23 侧为 private 不可用，故本文件自备） | （辅助件） |

新件零 `sorry`/`admit`/`native_decide`（块内 "sorry" 字样仅横幅注释；`grep -o '\bsorry\b'` 主仓 20 处 → shadow 21 处，+1 即横幅注释一词）。冻结签名 `bodyClosed_p23` / `CLOSED_SY_p18` / `BOUNDED_SY_p18` / `WJSCPRO_p18` 一字未改；无新增 `set_option`。

### 1b. 编译实证（EV32-LA18 侧）

`LEAN_PATH=$LP lean --root=shadow shadow/Kepler/Text/LocalAuto18.lean -o …olean -i …ilean`（la18.log）：
- **RC=0，0 error**，olean 5.1MB 产出；
- sorry 声明级警告 **15**（= 基线债，本波零新增；消息用反引号，`grep "declaration uses \`sorry\`"` 口径）；
- 口径注记：发车令记 "LA18 现 33"——主仓 LA18 源 `sorry` 词面计数为 20、编译警告为 15（声明级去重），两种口径均测不到 33；33 疑为"LA18 锥内 sorryAx 常量数"（含 SLICE/LKGRQUI 传染面）。请编排者按自家口径复核；**两口径下本波均零增量**（词面 20→21 差 1 = 注释用词）。

### 1c. LA23 侧：零改动（-blocked）

- `bodyClosed_p23` 保持原 sorry，LA23 sorry 计数 **47 → 47（不变）**；
- `#print axioms Kepler.Text.bodyClosed_p23`（probe_bc.log，基线原文）：`[propext, sorryAx, Classical.choice, Quot.sound]`；
- `CLOSED_SY_p18` 进列状态：LA18 锥内**新增恰一消费者**（`bcw2_bodyClosed_p23_via_SY_p18`，归因 = 证明项显式 `exact … (CLOSED_SY_p18 hsys18 _ hm)`，见 diff 尾部 + 双方公理面对照：叶 = `[propext, sorryAx, Classical.choice, Quot.sound]`〔probe_leaf.log〕，装配件 = 同含 sorryAx 且 G-B2/G-B1 干净 ⟹ sorryAx 唯一入口为叶）；e2e（LA24 三 CASE 锥）SORRIED 计数不变——**债根换位未发生**（见 §2）。

## 2. 停波判据：LA23 → LA18 import 边不可行（实证）

1. **源级 DAG**：LA18:114 `import Kepler.Text.LocalAuto27`；LA27:119/124/125 → LA24/LA25/LA35；LA24:48、LA25:114、LA35:89 → `import Kepler.Text.LocalAuto23`。故 **LA18 的传递闭包已含 LA23**（LA27 注释亦自证："LA24's chain (LA1/LA17/LA20/LA22/LA23)"）。LA23 源若加 `import Kepler.Text.LocalAuto18`，真实 lake 构建图即成环（LA23 → LA18 → LA27 → LA24 → LA23）。
2. **声明面相撞实证**（cycleprobe3.log）：在 `Kepler.Text` 命名空间编译任何 import LA18 的文件时，传递闭包已携主仓 LA23.olean；重声明探针报
   `error: 'Kepler.Text.torsor_p23' has already been declared`（RC=1）——真实 LA23 全文件将在首个声明处即崩。
3. **无旁路**：LA23 只能见 {LA1, LA4, LA9, SphereKit, Mathlib 及其闭包}；LA9 侧无 CLOSED_SY 全量孪生（仅 tri-stable 护卫的因子件 `CLOSED_TRI_SY_p9`）。LA24 同样不可 import LA18（LA18→LA27→LA24 环）。把装配件复制进 LA23 亦不可（其依赖 `CLOSED_SY_p18` 本体仍在 LA18；本地复刻巨人 = WORKORDER §1c 明否决的路线 A′ 变体，double-decl + DISCHARGES 注记悬挂）。
4. 因此 **`bodyClosed_p23` 体内经 G-B2 送 `CLOSED_SY_p18` 这一步在现 DAG 下不存在合法实现**。按发车令"发现不可行即停、写 DELIVERY、不硬凑"停波。SF-89c 触发判据（"LA18 侧前提弱于 p23、方向反了"）**不适用**：装配件成功编译本身即证明 G-B2 供给的载体**强于** `CLOSED_SY_p18` 所需——方向正确，卡点纯在模块图。

## 3. SF-93 提案（解阻，供裁定）

**主案：剪断 LA18 → LocalAuto27 依赖。** 剪后 LA18 悬于 LA23 之下，LA23 加 `import Kepler.Text.LocalAuto18` 即合法，**本 kit 原样适用**，`bodyClosed_p23` 体内一行收口：

```lean
  exact bcw2_bodyClosed_p23_via_SY_p18 hm hstab
```

（+文件头一行 import；LA23 47→46；reach-map 根 `bodyClosed_p23` 脱 SORRIED、`CLOSED_SY_p18` 以 parent=bodyClosed 入账；e2e CASE 锥 SORRIED 计数不变——即原 W2 完成判据逐字达成。）
代价盘点：LA18 目前自 LA27 取 LKGRQUI_p27 实例（五条 `SCS_*_SLICE_*_p18`，养着 CNICGSF1..5_p18；LKGRQUI_p27 本身是 LA27 的 sorry）。剪边需这五条在 LA18 文件内重推或本地转 sorry（后者锥内债零净变）。LA18 头注自称"rotation identity 已在文件内重推、无需 PRO_EQU_ID1/FZIOTEF_UNION import"，故剪边工作量集中于五条 slice 的替代供给，建议独立小车道先探。
**备选**：把巨人组（CLOSED_SY/SYset/BSY1body/载体 defs）下移至 LA23 之下模块——多文件 dedup 面大，不推荐。

**附带配方勘误（对后续车道有用）**：发车令 LA23 编译行的 `LEAN_PATH=/tmp/bcw2/shadow:$LP` 会令 Kepler.Text.* import 解析失败（`object file '…/shadow/Kepler/Text/LocalAuto1.olean' … does not exist`，cycleprobe2/probe_outside 两口径复现；Mathlib-only import 同环境 RC=0，probe_math.lean）——shadow 目录作 LEAN_PATH 前缀项会破坏 Kepler.Text 兄弟模块解析。可用做法 = 本文 §1b（消费者无；生产者 LA18 用 `LEAN_PATH=$LP` + `--root=shadow` 真模块名构建）。

## 4. 缺口清单（对六波计划的影响）

| 项 | 状态 |
|---|---|
| G-B2（载体平移） | ✅ 建成、公理净 |
| G-B1（行渲染集桥） | ✅ 建成、公理净 |
| 装配件（bodyClosed_p23 冻结陈述的完整 discharge） | ✅ 建成（sorryAx 经叶） |
| `bodyClosed_p23` 闭体 / LA23 47→46 / 债根换位 | ⛔ 阻于模块 DAG（§2），待 SF-93 |
| W3–W7（S-A…S-L 巨人回放） | 不受阻：在 LA18 就地证明 `CLOSED_SY_p18` 的计划与 W2 前置全部就绪；`POWER_MOD_FUN_p18` 已获首个消费点（G-B2 周期条款） |
| SF-89c（CLOSED_SY_p18 前提钉制） | 维持"W3 首日先探"；本波证据**支持**一般 s/f 形不必要恐慌（G-B2 恰供 HOL 同形 s = Icc 0 (k-1)、f = 后继、%m-包裹表，零增量） |

## 5. 预算

探针/编译 9 发（dev1–7 迭代 + LA18 整编译 + cycle/probe 组）、工具调用 ~75/110、墙钟 ~2.2h/2.5h。主仓 tracked 零改动；未触 `lake`、`lean/.lake/`、禁写目录。
