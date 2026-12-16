# DELIVERY.md — 车道 tame-corr-w1（§2-γ W1：P6-C 桥 + RXOKSKC 移植）

日期：2026-11-10 ｜ 基线：`e311f9f9`（已核为 HEAD `046d30ae` 祖先）｜ 工作区：`/tmp/tame-corr/`

## 0. 结论一句话

**工单两件事在基线 `e311f9f9` 均已落库完毕；本波为零 diff 侦察波**——12 件逐件
盘点全部命中在树载体，20/20 `#print axioms` 探针标准三内零 sorryAx（RC=0）。
未新开 `RxokskcA.lean`：与 TameList66–69 载体重复，造重复件违反账本纪律。

## 1. 勘误（工单 vs 树况，§7 以机器证据为准）

- 工单「W1 = P6-C 桥 + RXOKSKC.hl（1,105 行）移植」所据账本段落后于树况：
  - **P6-C 桥已落**：`TameLp.hypermapOfList_isHypermapOfListTl`（TameLp.lean:6138，
    = `IsHypermapOfListTl L (hypermapOfList L hL)`，四槽求值律直接组装）+
    `TameCorrBase.hypermapOfList_isHypermapOfListTl_arity`（TameCorrBase:60）。
  - **RXOKSKC 全章已落**：TameList66（六站前件 :25–:492 全段，f7a559d6）→
    TameList67（A9 地基 + `hypermapOfListG`，73f14f76）→ TameList68（RxOkData +
    面枚举原子，6fddf837）→ TameList69（五槽 + `RXOKSKC` 主件 :605，2e37ccc3）。
    四文件均 EXISTS at `e311f9f9`（`git cat-file -e` 逐个核过）。
- 「实测闭包 ≈2,000–4,500 HOL 行」口径印证：四批 Lean 合计 2,291 行（553+607+516+615）。

## 2. 侦察结论（详表见 RXOKSKC_PLAN.md）

12 件（UNIQ_LIST_OF_DARTS … RXOKSKC 主件）逐件：HOL 行号 / 陈述 / Lean 载体 /
落库 commit / 判定，**11 件独立在树 + 2 件平凡件 inline 吸收（:118/:122，批 66
头注记档），零缺件**。三处陈述形状差（泛型层 / good_list 存在型 witness /
证明顺序偏差）均已在计划文件 §3 记档，无语句弱化。

## 3. 移植件数 / 行数 / axioms / RC

- **移植件数：0**（无缺口可修；新模块会与在树载体撞定义，零新增价值）。
- 机器验收：`/tmp/tame-corr/probe_w1.lean` 岛编
  （`nice -n 19 lake env lean`，LEAN_PATH 取 `lake env printenv`），**RC=0**。
- 探针 20/20（RXOKSKC 主件 + 五槽 6 件 + 六站前件 7 件 + A9 地基 4 件 + P6-C 桥 2 件）
  全部 `[propext, Classical.choice, Quot.sound]` 或其子集
  （`rxUniqListOfDarts`/`bijOn_rxNList` 仅 [propext, Quot.sound]），**零 sorryAx**。
- 编译前进程核查：`bin/lean` = 2（两枚 BIEFJHU `lean --run` 保留项），≤3 未等待。

## 4. patch / RC

- **patch.diff：无**（零 diff 交付；主仓 `git status --porcelain` 空，验收于收工时）。
- 产物：`RXOKSKC_PLAN.md`、`DELIVERY.md`、`probe_w1.lean`、`logs/probe_w1.out`。

## 5. 残留与建议（不属本波）

1. TameList68/69 文件尾无 in-file `#print axioms` 探针行（66/67 有；68/69 审计走
   独立快照日志）。体例统一属零风险纯注释行补丁，建议挂 B3 链下次落库顺带。
2. W2 消费边已在树：`JcajyduShell.lean:56` import TameList69；TameList70 已进
   DANGEYJ.hl 章。W1→W2 交接无断点。
3. 建议编排者更新 `docs/priority-queue.md` §2-γ：W1 两件标「已落库（追溯
   TameList66–69 四批 + TameLp:6138 + TameCorrBase）」，避免后续车道按旧工单重复发车。
