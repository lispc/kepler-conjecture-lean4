# DELIVERY — 车道 `m1a-xwitccn-w6`（LA36 `XWITCCN` 根件）

- 开工 HEAD：`b76b16f051f3ffa280cc77944dca8e709e57213f`
- **收工 HEAD：`27fb643c4db993549b6e839ea50c9ad489c8a2e6`**（飞行中 HEAD 推进 2 次：`b76b16f0` → `f4e7991d`（m1a-root-w3）→ `27fb643c`（续 322 对表））
- **kit 基座 = `b76b16f0`**；`b76b16f0..27fb643c` 之间 `LocalAuto36.lean` **零改动**（`git log --oneline b76b16f0..HEAD -- lean/Kepler/Text/LocalAuto36.lean` 为空）；两份 kit 在 `27fb643c` 上 `git apply --check -p1` 全过
- 施工目录 `/tmp/m1a-xwitccn-w6/`；主仓零写入；只用 standalone `nice -n 19` lean（自有并发 = 1）；未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；未消费仍 sorry 的件

---

## 0. 一句话结论

**LA36 `XWITCCN` 已闭**：新建严格上游 kernel `Kepler.Text.XwitccnKernel`（2705 行，零 `sorry`），把 LA24 Section C 的 `UXCKFPE` 案库（含 `HDPLYGY_CASE_30` 与其 380 行 w1 kit）与 LA27 `s_init_scs` 的 `isScs` 底座逐字搬到 LA36 之上；LA36 的 `XWITCCN` 一行转调 `XWITCCN_xw6`。**`#print axioms XWITCCN` 实测恰 `[propext, Classical.choice, Quot.sound]`**，statement 逐字冻结（新旧 `#check` 输出逐字节相同）。LA36 编译口径 sorry 声明 12 → 11。

---

## 1. 闭件表

| # | 件名 | 文件:行（基座 → 工作文件） | 证明路径 | axioms（实测） |
|---|---|---|---|---|
| 1 | `XWITCCN`（地图行，XWITCCN.hl:7980） | `lean/Kepler/Text/LocalAuto36.lean:2644` → Work `:2645` | 一行转调 kernel `XWITCCN_xw6`（= `UXCKFPE_xw6` ∘ `s_init_scs_xw6`） | `[propext, Classical.choice, Quot.sound]` |

kernel 侧同批实测（`#print axioms`，见 Evidence §4）：

| 声明 | axioms |
|---|---|
| `XWITCCN_xw6` | `[propext, Classical.choice, Quot.sound]` |
| `UXCKFPE_xw6` | `[propext, Classical.choice, Quot.sound]` |
| `s_init_scs_xw6` | `[propext, Classical.choice, Quot.sound]` |
| `HDPLYGY_CASE_30_xw6` | `[propext, Classical.choice, Quot.sound]` |
| `XWITCCN_CASE_4/5/6_IS_SCS_xw6` | `[propext, Classical.choice, Quot.sound]` |
| `TAUSTAR_EQ_TAU_STAR_3_IS_SCS_xw6` | `[propext, Classical.choice, Quot.sound]` |

**计数**：LA36 own-sorry（编译器 `declaration uses sorry`）**12 → 11**（减少量 = 闭件数，新增 0）。`XWITCCN_TYPE`、`HDPLYGY_CASE_3`、8 个 `XWITCCN_CASE_*`、`CARD_SLICE_EQ` 的 sorry **原样保留且不被本件消费**（本件走更一般的 `isScs` 路线，不经过它们）。

---

## 2. kernel 模块内容与搬运范围

新文件 `lean/Kepler/Text/XwitccnKernel.lean`（2705 行，纯新增，零 `sorry`），imports = `LocalAuto1, LocalAuto3, LocalAuto4, LocalAuto8, LocalAuto22, LocalAuto23, AzimBridge, Mathlib`。三部分：

| 部分 | 行数 | 内容 | 来源 |
|---|---|---|---|
| Part 1 | 802 | LA36 Sections 0.5–0.7 逐字副本：`change_type_v3/v2`、`aPro`、`vSy/eSy/fSy_eq_range_p36`、`modShift_p36`、`scsToStableSyD_p36`、`B_SY1_nc2_p36`、fan `p4`↔registry 双向桥（`convexLocalFan_p4_of_ConvexLocalFan_p36` / `ConvexLocalFan_of_convexLocalFan_p4_p36`）、`inNotEmpty_core_p36`、`inB1_core_p36` | LA36（逐字，仅放进 `namespace X36`） |
| Part 2 | 297 | `sInitListV39` 的 `isScs` 底座：LA20 `SCS_5I3_IS_SCS` + 数值/`funlist` 小引理（`sqrt8_LE_*`、`funlist_mod_*`、`periodic2_funlist_*` 等，改名 `_xw6`）；LA27 `init7a/b`、`init8a/b`、`init8_isScs`、`s_init_scs`（`_p27` → `_xw6`） | LA20（上游副本）+ LA27（逐字改名） |
| Part 3 | 1555 | LA24 Section C `UXCKFPE.hl` 案库：w1 `tau3` 连续 kit、`J1_TS`/`dFun3`、`HDPLYGY_CASE_30`、`TAUSTAR_EQ_TAU_STAR_3`、`IN_IS_SCS_CASE_3`、`NOT_EMPTY_CASE_*`、`IN_NOT_EMPTY_B1_SY_*`、`XWITCCN_CASE_3/4/5/6_IS_SCS`、`UXCKFPE`；末尾 `XWITCCN_xw6` | LA24 Section C（经 `SgtrnafKernel` 的 `_krnl` 逐字副本再改名 `_xw6`；private 助手保留 `_p24` 私有名） |

搬运手法：全部**逐字复制 + 只改声明名**（`_p24`/`_krnl` → `_xw6`；LA36 前缀整体置于 `namespace X36`，名字不变）。未改任何 statement 文本；未做任何证明重写。`HDPLYGY_CASE_30_xw6` 正是任务点名的 LA24 真证（LA24:2973 的 `HDPLYGY_CASE_30_p24`）及其 `w1*` 私助件（LA24:2522–2900）。

**关于 w4 的 ≈380 行估计（如实报告）**：380 行只是 w1 kit，它单独只能闭 k=3 的 `HDPLYGY_CASE_3` 型最小化器，**不足以闭 `XWITCCN`**。`XWITCCN` 的最小闭包实际为：① w1 kit ≈380 行；② k=4/5/6 案体与表/扇 glue ≈900 行；③ `p4`↔registry fan 桥 ≈260 行；④ `isScs` 底座 ≈300 行。四者均不可再删（删任一即重开某个 case）。后续减重只能把 LA36 §0.5–0.7 上移为共享上游模块（本波不允许改 LA36 删除面，故未做）。

---

## 3. import 无环论证（实测）

- kernel 的直接 imports：`LocalAuto1`、`LocalAuto3`、`LocalAuto4`、`LocalAuto8`、`LocalAuto22`、`LocalAuto23`、`AzimBridge`、`Mathlib`。
- 用 import-graph 脚本展开闭包：**68 个模块，`Kepler.Text.LocalAuto36` 不在闭包内，`Kepler.Text.LocalConcl` 也不在**（`logs/import_closure.txt`）。
- LA36 新增 `import Kepler.Text.XwitccnKernel`；依赖方向为 `LA36 → XwitccnKernel → {LA22, LA23, AzimBridge, ...}`，严格上游，**无环**。
- LA22/LA23/AzimBridge 的闭包本身不含 LA36（否则 LA36 既有的 import 早已成环），脚本二次确认。

---

## 4. kit 与删除面核对

| kit | 增/删（git numstat） | 删除面（逐行） | apply-check |
|---|---|---|---|
| `kit-XwitccnKernel.diff` | **+2705 / −0**（纯新增文件） | 无 | ✅ `git apply --check -p1` @ `27fb643c` |
| `kit-LocalAuto36.diff` | **+5 / −7** | 删除面仅：① `  sorry`（`XWITCCN` body 行）；②–⑦ 过时 `-- DISCHARGES: ...` 6 行注释（替换为 2 行 `PROVED upstream` 注记）。**无其它删除** | ✅ `git apply --check -p1` @ `27fb643c` |

- roundtrip：两份 kit 依次应用到基座原件（`b76b16f0` 的 `LocalAuto36.lean` + 空内核）→ 与 `Work_LocalAuto36.lean` / `Work_XwitccnKernel.lean` **逐字节相同**（Evidence §8）。
- statement 冻结：`XWITCCN` 签名行逐字未动；新旧 `#check` 输出**逐字节相同**（Evidence §6）。
- 新增 `sorry` = 0：kernel `grep` 无 `sorry`；LA36 编译器 sorry 警告 12 → 11（减少量 = 闭件数）。
- 未消费假孪生/仍 sorry 件：`XWITCCN_TYPE`、`XWITCCN_CASE_*`、`HDPLYGY_CASE_3`、`CARD_SLICE_EQ` 均未被 `XWITCCN` 的新证明引用。

---

## 5. 预算自报

- 工具调用：约 **85 次**（侦察/只读 ~25，组装与编译迭代 ~25，olean/axiom 探针 ~12，kit/roundtrip/文档/拷贝 ~23）。
- 墙钟：约 **1 小时 45 分**（00:50–01:35 CST）。
- 自有并发：1（lean 前台串行）；2-strike：**0 次**（4 次编译失败均为组装脚本的机械错误：漏 1 个 LA20 小引理、漏 `init_pair_01` simp 件、重复 `end X36`、缺输出目录，均一次修正；无证明重试）。
- 超预算说明：实际搬运 2705 行，明显超过 w4 的 ≈380 行估计；超出的必然性见 §2 末。

---

## 6. 风险与交班

1. **HEAD / olean 在飞（最大风险）**：施工期间并发车道持续重建 `.lake`，standalone lean 曾多次因 olean 暂时缺失而中断（`PlanarityAngle`、`PlanarityAuto14/16`、`PackingAuto2/13/15/20` 等）；本车道所有编译/axioms 证据均在依赖齐全时重跑得到（见 Evidence §2/§5）。集成者应在安静窗口 `lake build`，并在 `27fb643c`+ 上重跑两份 kit 的编译与 axioms。
2. **代码重复三份**：LA24 Section C / `SgtrnafKernel._krnl` / 本 kernel `_xw6` 各存一份（均为标准三）。若日后 LA24 Section C 修 statement，必须同步两份 kernel；`_xw6` 与 `_krnl` 名字互不冲突（已全仓 grep `_xw6`/`X36.` 无第三方占用）。
3. **import 面加宽**：LA36 闭包新增 LA22 + 本 kernel；LA36 standalone 编译 ~6 s（热 olean），`lake build` 编译时间会上升。
4. **`@[simp] init_pair_01_xw6`**：全局 simp 引理（名唯一），只重写 `{a,b} = {0,1}` 形状；如担心对 LocalConcl 的 simp 面有扰动，可改为非 simp 的局部 `have`。
5. **公共命名面**：kernel 的 LA36 前缀副本全部在 `Kepler.Text.X36.*` 命名空间；其余公共名均带 `_xw6` 后缀；全仓无重名。
6. **净收益**：LA36 地图行 `XWITCCN` 真闭（standard three）；`XWITCCN_TYPE` 及其 8 个 case 仍为后续波次的独立口子，但不再是 `XWITCCN` 的必经之路。
