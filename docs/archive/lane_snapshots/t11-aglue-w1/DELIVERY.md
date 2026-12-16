# DELIVERY — t11-aglue-w1（T11 A-粘合批）

日期：2026-11-30。HEAD = `7d42ddb5`（主仓 tracked 文件零改动；`patch.diff` 为
**0 字节占位标记** = 零 diff，见 §0）。
工具链：Lean 4.32.2（`leanprover--lean4---v4.32.2`），证书为 4.32 legacy 锥资产。

## 0. 头条结论（如实报数）

**A-粘合桶在当前 HEAD 已 20/20 全部闭合，本车道新闭 0 条。** 工单前提（"约 19–20 条
open、只差桥/接线"）是陈旧口径：

- 工单引用的 open 集「85 条」实测无误（`rg -c 'theorem nliT11_.*:= sorry' Nli.lean`
  = 85，本车道复核），但 85 中**不含任何 A-粘合行**——
- 19 条 A-粘合（prep 形）已于 **`786332a9`**（t11-engine-leaf-w1，2026-11-30 18:32，
  "T11 ENGINE-LEAF: close 19 mainEstimate_* declarations via legacy T11Glue"）把
  legacy `T11Glue`（`terminal11-w1`/`66b40092c` 所建，20/20 真证 = 19 prep 形证书 +
  第 20 支 C4717061266 y 空间原形）的桥/接线**原样内联进 `Nli.lean**，SORRIED 104→85；
- 第 20 条（`4717061266`，原形）更早由 **`c25ef645`**（terminalv11-close-w1）消费；
- 两 commit 均为 HEAD 祖先（`git merge-base --is-ancestor` 双确认）；
- open 85 条对应的 inventory 处置均非 A-粘合（抽查 `2445657182`/`9096461391` =
  B-farm直发、`7550003505` 族 = B-farm模板族发射；`4680581274_2x` 不在 inventory
  A-粘合行内）。

因此本车道按工单逐字冻结口径**无可 patch**：接线已存在于 HEAD，任何 patch 只能是
空转或重写既有真证。交付目录中的 `patch.diff` 为 0 字节占位（SHA256SUMS 中
`e3b0c44…` 即空文件哈希），apply 与否无差别。主仓 `git status` 仅一条**先于本车道**
的未跟踪目录（`lean/Kepler/Text/TaylorSecond/NLI6/CoverTree1983/`，非本车道产物），
tracked 零改动。

## 1. 审计（工单①：逐行核对，20/20 MATCH，无一 UNRESOLVED）

对全部 20 条 A-粘合行做了四层核对（明细见 `Evidence.md` §2）：

1. **bank 陈述 == inventory 行**：`mainEstimate_<id>`（全部在
   `lean/Kepler/Text/LocalAuto1.lean`，docstring 注明与 inventory 相同的
   `main_estimate_ineq.hl` 行号）的盒、不等式本体（`deltaY`/`delta4Y`/`yOfX
   deltaX4`/`deltaX1_t11`/`cayleytr_t11`、常量 200/20/10、析取结构）、变元序与
   inventory 第 4/5 列逐项一致（20/20）。命名桥：HOL `delta_y` = `deltaY y..y =
   deltaX (y·y)..`（SphereKit.lean:124）、`delta4_y` = `delta4Y`（:130）、
   `y_of_x delta_x4` = `yOfX deltaX4`、`delta_x1` = `deltaX1_t11`。
2. **证书盒覆盖**：20 个证书全部在库
   （`lean/Kepler/Interval/Cases/C<id>[M|delta|…].lean` 或 `<id>/Base.lean`）。解码
   dyadic 后，每个 prep 形证书盒是 bank 盒（y 平方）的**外包裹**（下界向下取整、
   上界向上取整，例：`[4, 213084065·2⁻²⁵=6.35040000081] ⊇ [4, 2.52²=6.3504]`）；
   `C4717061266` 为 y 空间原形盒 `[2, 2.520000000484] ⊇ [2, 2.52]`。20/20。
3. **接线消费正确证书**：20 条 wiring 体（`Nli.lean` 行 3137–4426+）各消费**恰好
   自己那条**证书 `_pos`（1:1 无错接），体内零 sorry（`bodies_scan.txt` ALL_CLEAN）；
   陈述行均为冻结形 `theorem nliT11_<id> : mainEstimate_<id> := by`。
4. **共享 y2x 平方桥**：即工单要建的桥，已在库且共用——19 条 prep 形接线统一用
   `boxMem <cert>Box ![y1*y1,…,y6*y6]` + `heval : certExpr.evalReal ρ =
   deltaX/deltaX4/yOfX…`（`nlinarith` 从 bank 盒假设推 y·y 落证书盒）。
   `cayleytr0` 为 x 空间 9 变元 bank → 6 变元证书（x5=x6=x8=4、x9=3.01² 常量钉死，
   桥喂 `![x1,x2,x3,x4,x5,x7]`）；`4717061266` 原形直接喂 `![y1..y6]`。

## 2. 验收证据（编排者可亲验复跑）

- **4.32 岛协议探针 rc=0**：单文件
  `lean axioms_probe.lean`（池 = 主仓 `.lake-432` Kepler 库 9.5 GB 复制式克隆至
  `/tmp/t11-aglue-w1/pool`，0 symlink；LEAN_PATH 共享 dep 只读复用
  wt0-land-432-w1 既定模式；guard_wait 通过后 `nice -n 19` 单进程）。
  输出：**20/20 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**，
  stderr 0 字节（`logs/axioms_probe.out/.err`）。池 olean 与 HEAD 源同步
  （`git diff 786332a9 HEAD -- lean/Kepler/Nli/ lean/Kepler/Interval/Cases/` 为空）。
- **直挂 sorry 计数**：`Nli.lean` nliT11 直挂 = **85（本车道前后不变，Δ=0）**；
  `Nli.lean` 全文件 `:= sorry` 445、`NliKcblrqcSplit.lean` 31（本车道零改动）。
  注：pq 文件头口径 442+30 为「declaration uses sorry 警告」口径，与本 grep 行口径
  差 3+1，非本车道造成，未改任何文档。
- 资源：guard 报 `lean=2 rss=10.0GB p=1`（含编排者侧既有进程），本车道单进程，
  未触 24 GB 闸。

## 3. CLOSED / UNRESOLVED 清单

- **CLOSED（本车道新闭）：0 条。**
- **ALREADY-CLOSED（工单桶内，HEAD 既有，本车道 20/20 审计通过 + 探针标准三）：**
  `2125338128, 8495326405, 2171548893, 4680581274_delta_top_issue,
  4680581274_delta_issue_cayleytr0, 5550839403_delta, 9368433105,
  5557288534_delta, 1348932091_delta, 2073661826, 6184614449, 8631418063,
  8346775862, 3078028960, 2485876245b, 2485876245a, 4559601669b, 4559601669,
  1117202051`（19 条，`786332a9`）+ `4717061266`（`c25ef645`）。
  桥形态 = 共享 y2x 平方桥（boxMem ![y·y] + heval）；证书文件逐条映射见
  `Evidence.md` §2 表。
- **UNRESOLVED：无**（本桶范围内）。open 85 条属 B-farm 直发/模板族发射等其它
  处置路线，非本工单桶，未越界处理。

## 4. 工单路线修正建议（供编排者回写 pq / inventory 口径）

`docs/scouts/terminal11-inventory.tsv` 第 8 列的 20 行 A-粘合处置应记**已消费**
（消费 commit `786332a9` / `c25ef645`），与 pq §0 记账链
（496→491→472、已真证子债 70 = 46 Ox + 24 T11）对齐；本 DELIVERY 即对账凭证。
