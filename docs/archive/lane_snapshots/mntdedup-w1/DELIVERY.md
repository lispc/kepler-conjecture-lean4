# mntdedup-w1 交付：`mnt11_anchor` 去重（−1 锥内 SORRIED，零新证明）

- 主仓 HEAD 基线：`9ac1bc89`（任务发车时）。工作期间编排者已推进到 `b2ea0849`
  （`10a6dcab` 续997 复测定格 + `b2ea0849` M2 manifest 钉定），两目标源文件未变；
  `patch.diff` 对当前 HEAD `b2ea0849` 仍 `git apply --check` PASS。
- 工作目录：`/tmp/mntdedup-w1/`
- 交付：`LocalConcl-fixed.lean`（sha256 `519ee728…f568739e`）、`Assembly-fixed.lean`
  （sha256 `e6c37fd4…4a7c921`）、`patch.diff`（对 HEAD `git apply --check` **PASS** ×2）、`logs/`
- `patch.diff`：**2 files changed, 106 insertions(+), 105 deletions(-)**，16 hunks
  （LocalConcl 15 + Assembly 1）
- **唯一真删除声明**：`private theorem mnt11_anchor : main_nonlinear_terminal_v11 := sorry`
  （HEAD LocalConcl:1994）。其余 `-` 行是 9 wire / w1 / w2 的签名行与 w2 body 投影行
  （各自有对应 `+` 行）、docstring/注释更新、`JEJTVGB` 的 5 处实参、Assembly 的 1 行。

## 1. 改动表（fixed 文件行号）

| # | 文件:行 | 改动 | 性质 |
|---|---|---|---|
| 1 | LocalConcl:1992-1999 | 删除 `mnt11_anchor` 声明及其 docstring，改为 ERRATA 注释 | **唯一 sorry 删除** |
| 2 | LocalConcl:3858 / 3869 / 3882 / 4690 / 4698 / 4703 / 4710 / 4716 / 4723 | 9 条 wire 各加 `(hmn : main_nonlinear_terminal_v11)`；体内 `mnt11_anchor` → `hmn` | 陈述其余逐字不变 |
| 3 | LocalConcl:5457（w1） | 加 `(hmn : main_nonlinear_terminal_v11)`；body 中 `JCYFMRP/RRCWNSJ/TFITSKC_discharged` → `… hmn` | **必然级联**：w2 的这 3 条 conjunct 经 w1 投影取得 |
| 4 | LocalConcl:7071（w2） | 加 `(hmn : main_nonlinear_terminal_v11)`；body 48 处 `localconcl_wire_capstone_w1.` → `(localconcl_wire_capstone_w1 hmn).` | **合取陈述一字未改**（hunk 只落在 header 与 body） |
| 5 | LocalConcl:5395（`JEJTVGB_p16_discharged`） | 6 条 arrow wire 传 `h`（其作用域已有 `h : main_nonlinear_terminal_v11`） | 必然级联 |
| 6 | Assembly:7146 | `have hcap := localconcl_wire_capstone_w2` → `… localconcl_wire_capstone_w2 hmnt` | 1 行 |
| 7 | 文档（模块头 :32-46、:157 记账、anchor 注、9 wire docstring、census :47、assembly 注 :2180） | 更新为“显式 `hmn` 假设”并加 ERRATA | 零逻辑影响 |

冻结陈述核对：w1 的合取（fixed :5458-5729）与 w2 的合取（fixed :7072-8008）区间内
**没有**任何 `-`/`+` 内容改变——patch 在 w1 区间的 hunk 只有 :5453（header）与 :5729（body），
w2 只有 :7067（header）与 :8008（body）。9 条 wire 的陈述除新增首参外逐字不变。

## 2. 验收自检（全部实测）

| 指标 | 基线（HEAD 副本岛编） | 改后（fixed 岛编） |
|---|---|---|
| LocalConcl RC / error | 0 / 0 | **0 / 0** |
| LocalConcl `declaration uses sorry` | 22 | **21**（恰 −`mnt11_anchor`） |
| LocalConcl warnings | 4805 | **4804**（恰 −1 条 sorry 警告；编辑区零新增警告） |
| Assembly RC / error | 0 / 0 | **0 / 0**（shadow：新 LocalConcl.olean） |
| Assembly `declaration uses sorry` / warnings | 61 / 110 | **61 / 110**（逐项一致） |
| 根面 `#print axioms Kepler.the_kepler_conjecture_e2e` | 589 行 | **589 行，`diff` 空 = 逐字节 IDENTICAL** |

- **根面测法**：`Final.lean` 分别对（a）仓内旧 `Assembly.olean`、（b）shadow 新
  `Assembly.olean` 做**重编**（非 import 旧 olean，避开 Lean 4.32 的 olean 预计算公理表
  陷阱），取文末 `#print axioms the_kepler_conjecture_e2e` 全表逐行 diff。
  589 = 585 native_decide `ax_*` + `propext` + `Classical.choice` + `Quot.sound` + `sorryAx`。
- **探针**（改后 LocalConcl 岛编自带 `#print axioms`，原文见 `Evidence.md`）：
  9 wire + w1 + w2 均 = `[propext, sorryAx, choice, Quot.sound]`。
  w2 仍带 sorryAx 符合预期（其余 wire / twin 仍 sorry）；w1 同理。
- **地图**：HEAD 地图（编排者 J4 后重测版）SORRIED 段第 92 行
  `Kepler.Text.LocalConcl  _private.Kepler.Text.LocalConcl.0.Kepler.Text.mnt11_anchor  parent=Kepler.Text.TFITSKC_discharged`；
  本 patch 后该声明不存在 → 预期下一次仪器复测 **K_SORRIED 76 → 75、K_REACH −1**。
  （地图仪器属编排者保留操作，车道未运行。）

## 3. ERRATA（机器证据 vs 工单预期）

1. **`ARDBZYE_discharged` / `FYSSVEV_discharged` 没有变成零 sorryAx**，与工单预期
   “twin 已真证 ⇒ 干净”不符。机器证据：两条 twin 自身带 sorryAx ——
   `ARDBZYE_p33` = `[propext, sorryAx, Classical.choice, Quot.sound]`，
   `FYSSVEV_p33` = 同；其依赖中 `SCS_4I2_IMP_SCS_4T1_p33`、`MM_4I2_IMP_4T2_4T1_p33`、
   `SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33` 各带 sorryAx，而同层
   `SCS_4T{1,2}_IS_SCS_p33`、`SCS_4I2_IS_SCS_p33`、`FZIOTEF_BOTH_p33`、`SING_PAD_p33`、
   `SET_EQ_DIAG_STAB_4I1_p33`、`STAB_4I1_SCS_p33` 均 = 标准三。
   即“twin 已真证”= twin 本体是真实证明项，但其几何引擎依赖仍 sorry；本波只去重
   anchor，不消除 twin 侧既有债务。
2. **9 条 wire 并非都在 `localconcl_wire_capstone_w2` 的合取里**：只有 3 条
   （`RRCWNSJ`/`JCYFMRP`/`TFITSKC`）经 w1 → w2；另 6 条（`HIJQAHA`/`ARDBZYE`/
   `FYSSVEV`/`NWDGKXH`/`YOBIMPP`/`MIQMCSN`）由 `JEJTVGB_p16_discharged` 消费，
   该定理本来就有 `(h : main_nonlinear_terminal_v11)`。
3. 由此产生工单清单外的**两项必要级联**：① `localconcl_wire_capstone_w1` 也必须加
   `(hmn : …)`（w2 的 3 条 conjunct 来自 w1 投影）；② `JEJTVGB_p16_discharged` 体内
   6 条 arrow wire 需传 `h`。二者均零新证明义务，合取陈述未动。
4. 本波新代码**零 `push_neg`**、无新增未用形参（9 wire 的 `hmn` 全部被体引用；
   w1/w2 的 `hmn` 全部被使用），故警告数只随被删的 sorry 声明净 −1。

## 4. 搬债审计

- **零新证明、零新 import、零新 axiom/sorry/native_decide**：纯参数穿线与一条
  `private theorem … := sorry` 的删除。
- 删除的是 `main_nonlinear_terminal_v11` 的第二个 sorry 副本；同一命题的另一个副本
  `Assembly.nliMainNonlinearTerminalV11` **未动**（按工单：本波只去重，不消除 sorryAx 本身）。
- 9 条 wire 的新依赖 = 调用方提供的 `hmn`（无新常数）；w1/w2 的新依赖 = 同一 `hmn`。
- 地图口径：`_private.Kepler.Text.LocalConcl.0.Kepler.Text.mnt11_anchor` 行将消失
  （见 §2），其余 76 行 SORRIED 不受影响。

## 5. 预算自报

- 工具调用约 58 次；墙钟约 85 分钟；岛编 8 次（LocalConcl 基线 / fixed v1 / fixed v2、
  Assembly 基线 / shadow、Final base / shadow、探针 2 次），均单进程 `nice -n 19` 裸 `lean`
  （不经 `lake env lean`，避免其覆盖外部 `LEAN_PATH`）。
- 未用 `lake build` / `auto_gate.sh` / 地图仪器；主仓 tracked 由本车道零改动。
- 工作期间编排者落库 `10a6dcab`（续997：J4 后复测定格，地图 K_SORRIED 77→76、
  K_REACH 2,095,485）与 `b2ea0849`（M2 manifest 钉定）；本车道未写主仓任何文件，
  终态 `git status --short` 为空。
- 最小 shadow 目录（只含新 `LocalConcl.olean`）会触发 Lean 模块解析坑：对
  `Kepler.Statement` 直接报 `shadow/Kepler/Statement.olean does not exist`。改用
  `.lake/build/lib/lean` 的**硬链接全量副本** + 覆盖新 `LocalConcl.olean`
  （`shadowfull`，28 GB 但零额外占用），问题消除；细节见 `Evidence.md` §1。
