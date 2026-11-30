# WKGUESB route-B fleet drivers（lane `wkguesb-scope-pilot-w1` 产物）

`nliTskWKGUESBsym`（`lean/Kepler/Nli/Assembly/Nli.lean:752`，4 条 Tsk 直接 sorry
之一）route B（证书族）的 fleet 工具链。全部为**纯新增**脚本；本目录不进入任何
olean 目标（纯 Python/shell 车道工具，非 Lean 模块）。方法论、case 族全景、
route-theorem 缺口清单：`docs/priority-queue.md` 对应条目 +
`~/c17_backup/lane_snapshots/wkguesb-scope-pilot-w1/`（SCOPING.md / CALIBRATION.md /
DELIVERY.md + 全部 logs；本 README 只写用法，数字只引用不抄）。

## 前置（已落库）

* wide arctan（`48bb13b5`）+ 跨零守卫（`860e488e`）——`jet6_v2.py`/`emit_leaf_v2.py`
  git HEAD 即含（本目录脚本 import 仓内 HEAD 版）。
* Lean 4.32.2 池（`.lake-432`）；车道池复制式克隆，禁 symlink。

## 工具链（按 fleet 批次顺序）

1. **`parse_family.py`** — 解析 azure 234 prep 盒（精确分数）+ 覆盖性机器验证
   （初等 cell 逐一检验）+ 逐案 azure 秒（census 口径：output 树、树内末次）。
   产物：`wkguesb_family_boxes.json` / `wkguesb_family_table.tsv`。
2. **`search_case.py <case>...`** — 对任意 `(prep-TSKAJXY-WKGUESB sym,k)` 盒跑
   守卫忠实搜索（帽 64、最宽轴中点二分、守卫叶规则＝sqrt-crosszero-w1 同款）。
   产物：`case{k}_leaves.json`（精确分数盒+闭合上界，即发射输入）。
   **已知标定**：case 7（全高半盒）帽 64 内不闭 ⇒ 族粒度按 azure 234 case 走。
3. **`emit_case.py --case K`**（env `WKGUESB_LEAVES_JSON` / `WKGUESB_OUTDIR` /
   `WKGUESB_NS_PREFIX`）— 逐叶发射：closer-0 叶 hoist 到共享模块
   `WkgFGDefs`（canonical f_gamma 383-def 链，跨叶零桥接），closer-1..4 叶自带
   小链。命名空间 `Wkg140L{k}`（每叶唯一），叶定理
   `leaf_pass : ∀ x ∈ D, <闭合析取的 >0 形态>`。
   共享模块由发射输入首个 closer-0 叶的链生成（生成脚本内嵌于
   lane 快照 `work/`；本仓不带生成物）。
4. **`compile_batch.sh`** — 4.32 岛批量编译（`guard_wait` 全程、PPID 自杀保险、
   逐叶 wall/RSS CSV；`-R <池>`、单进程串行；禁 `lake build`）。
5. **`gen_assembly.py`** — 由叶记录重建二叉切割树，发射 case 装配模块
   （`case140_disj : ∀ x ∈ D140, Disj5 x`；叶定理 + linarith 路径盒隶属；
   首析取直接引用 `WkgFGDefs.Fg`，无跨模块桥）。
6. **`numeric_bridge_probe.py`** — RT1 恒等式 `F_prep(y²) = −gamma4fgcy(y,lmfun)`
   的 float 级数值验证（≤9e−16，7 盒代表点）＝ route theorem 的数学内容预验。

## 信任纪律

全部脚本只读仓内 HEAD 镜像/发射器，不新增 `axiom`/`sorry`/`native_decide`；
编译走岛协议单文件；certtm 全程 hold（纯区间/jet kit）。
