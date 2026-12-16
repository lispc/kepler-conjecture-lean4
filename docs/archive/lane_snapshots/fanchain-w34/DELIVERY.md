# DELIVERY — fanchain-w34（W3+W4 合并车道）

- 仓库：~/repos/kepler-conjecture-lean4（只读）。**基线/产出时
  HEAD = cabf8368**（`git log -1`：续186；含 W2 3d9401b6 与 W5 cabf8368 的
  LocalAuto9 落地；kit 的 a 侧与该 HEAD 的 LocalAuto9.lean **byte-identical**
  ——工单「产最终 kit 前以当时 HEAD rebase」已满足，无 rebase 残差）。
- 主仓 tracked 零改动（收尾 `git status --porcelain | wc -l` = 0）；scratch
  = /tmp/fanw34/；交付 = $S/fanchain-w34/{kit-fw34.diff, Evidence.md,
  DELIVERY.md}。
- 日期：2026-11-02。

## 1. 交付物

- **kit-fw34.diff**：单文件单 hunk，`lean/Kepler/Text/LocalAuto9.lean`
  **+89/−6**（净 +83）。`git apply --check` 对 HEAD 工作树 PASS；
  `patch -p1` 回放 HEAD 拷与 EV32 实测 b 文件字节相同。
- 内容：W3 S4 `COLLINEAR_B_SY_p9`（HDPLYGY.hl:1441–1454）+ S5
  `COLLINEAR_AZIM_CYCLE_B_SY_p9`（:1458–1481）+ W4 S6
  `AZIM_EQ_DIHV_IN_B_SY_p9`（:1484–1531）三体填证 + 紧邻其前的 private
  `fw34_edge_rows` 服务件（10 行体）+ 三处 docstring 注记（纯注释）。

## 2. 预算实账（工单口径：≤110 调用 / ≤2h）

- lean 进程 10 发（att×3 + btrunc×4 + chk×1 + ev32×2），单进程串行 +
  nice -n 19 + script pty 日志；另有车道同期探针未受影响。
- bash/编辑/读档调用 ≈ 33 发（< 110）；墙钟 ≈ 45 min（< 2h）；55 发中途
  简报未触发（绿件闭环后才进交付段）。

## 3. 验收口径（EV32 + 归因；GATE_ROOTS = Kepler.Text.LocalAuto9）

- EV32：整文件 standalone 编译 a/b 双跑 RC=0；三件 `#print axioms` 全名
  = `[propext, choice, Quot.sound]` 标准三（`choice` = open Classical 下
  `Classical.choice` 缩写）；sorry 声明警告 14 → 11 恰减 3，位移比对零新增。
- 归因：三件换根探针（HEAD olean）叶确认（TOTAL 241/244/246、SORRIED 1 =
  自身、AXIOMS 0）；落库重建后预期三根 SORRIED 0。
- 零新 import（BFS 无环检查不适用）；新增声明恰 1 个 private
  `fw34_edge_rows`，fw34 前缀全仓无撞名。

## 4. 诚实边界

1. **S6 的 LOFA 替代**：HOL 用 `LOFA_DETERMINE_AZIM_IN_FA`（面结构给
   `CARD(EE)=2`）定值 `azim_in_fan`；Lean 路线从 convex 条款的
   `azimInFan_p4 ≤ π` + 基数 if 拆分（负分支 2π≤π 矛盾）得同一定值，
   不产 `ncard = 2` 强形式。冻结陈述只需要 `azim ≤ π`，故等价覆盖；
   未来若需强形式须回 LOFA 路线。
2. **S5 走 LA2 的 `AZIM_CYCLE_EQ_SIGMA_FAN_ALT`**（p2 渲染）而非 LA3:771
   原件（同 WRGCVDR.hl:1111 的已证移植；LA3 经 LA5 对 LA9 传递可见）。
   工单「sigma_fan_in_set_of_edge 原名小移植」由 Fan.lean 原生
   `sigma_fan_in_setOfEdge` 覆盖，零移植。
3. **docstring 注记**：三件 docstring 末段追加 fanchain-w34 路线注记
   （纯注释，repo 惯例，−6 中的三行是旧尾行替换）；陈述面逐字冻结
   （机检 STATEMENT-BYTE-IDENTICAL ×3）。
4. **G2 胶合未触发**：S5/S6 的 `azimCycle_p2/EE_p2` 与 Fan.sigmaFan 的
   相等全部在证明体内经 `AZIM_CYCLE_EQ_SIGMA_FAN_ALT` 显式完成；LA1
   `azimInFan`（sigmaFan 渲染）与本波无接触——G2（sigmaFan↔azimCycle
   定值桥）仍是 W8/消费者波的事，本波不欠不贷。
5. att 探针基于 HEAD olean（lake 禁用无法现场重建）；落库后复跑 att 为
   编排者侧动作（Evidence §7）。

## 5. 缺口定尺（对下游波的交接）

- **W6（S8 CONTINUOUS_ON_RHO_FUN_AND_AZIM_p9，LA9:934 起，现 sorry）**：
  S4/S5/S6 已就位。按 recon 链图 S8 吃 S4/S5/S6 + LOFA_DETERMINE_AZIM_IN_FA
  （LA5:9185，localFan_p2 语境——注意 S8 需 localFan_p4→p2 语境桥或等价
  路线；本波 §4.1 的 if 拆分技巧可在 p4 语境复用）+ CONTINUOUS_ON_ROW_p9 /
  CONTINUOUS_ON_SAME_DOMAIN_p9（均已证）。HOL 236 行，工单预估 120–250 行。
- **W7（S9+S10）**：S9 吃 S2（已证 W2）；S10 吃 S8+S9+CARD_F_SY_EQ。
- **工具链陷阱移交**：Evidence §4 七条（尤其 §4.1 `Iff.mpr` 方向反转、
  §4.5 `split_ifs` 定值拆分、§4.6 `_p2`≡`_p4` 孪生 defeq 直通）。
- 本波与 W6 车道零 hunk 重叠（本 hunk 止于 a:849），3way 合并无障碍。

## 6. 消费者刻度预期（落库重建 olean 后）

- att_s4/att_s5/att_s6 复跑预期 `SORRIED 0`（TOTAL 241/244/246 不变）。
- LA9 sorry 15 token（14 声明警告）→ 12 token（11 声明警告）；余根 =
  CHANGE_SUM_TAU_FUN_p9（W7）、CONTINUOUS_ON_RHO_FUN_AND_AZIM_p9 +
  CONTINUOUS_ON_TAU_FUN_p9（W6/W7）、MINIMUM_IN_B_SY_p9（wedge 侧遗留）
  及文件尾 nkezbfc/PCRTTID 区六件（非本战役）。
- e2e 全锥刻度不变（LA9 零 importer，本三件当前为死代码层；价值在 W6–W8
  装配后经 LA23 终点件进锥）。
