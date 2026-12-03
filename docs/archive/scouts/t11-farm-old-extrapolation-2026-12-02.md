# T11 旧农场外推（35 × `7550003505`）— 归档

> **状态**：历史 / 已被 branch portfolio 口径取代；只作考古，**不作排产依据**。
> **来源**：`t11-quickwin-census-w1`（2026-12-02，零 Lean；快照
> `~/c17_backup/lane_snapshots/t11-quickwin-census-w1/`）、
> `t11-bfarm-pilot-w1`（2026-10-30，落库 `0ecb941e`；快照
> `~/c17_backup/lane_snapshots/t11-bfarm-pilot-w1/`）、
> `t11-755-decomp-audit-w1`（2026-12-02）。
> **归档日期**：2026-12-03（用户令：活跃文档不再保留旧农场 99k–179k h）。
> **活跃口径**：以 `docs/priority-queue.md` §1 的 `t11-debt-map-w1` 行为准。

## 1. 旧外推数字（原样保留）

- 35 条 `7550003505` 模板族：HOL **2,208 CPU·h**（azure 实测；
  `hol-nli-timing-recon-w1`）。
- Lean 旧口径（3-way、当前 checker）：**99,380–178,890 CPU·h** /
  **3.78–6.81 wall-years**；判 `BUDGET_EXHAUSTED`（当前表示/引擎/单机），
  非数学 NO-GO。
- `t11-755-decomp-audit-w1` 复核同一对象：Lean **99,381–178,886 CPU·h**；
  叶数比 **943×–1,698×**，每叶因子仅 0.0296–0.0556（Lean 每叶已便宜 18–34×）。
- `t11-bfarm-pilot-w1` 的更早 central 估计：35 模板族未加速 =
  `BUDGET_EXHAUSTED`，**119,260 CPU·h central**，3.8–6.8 墙年。

## 2. 为什么从活跃文档移出

- 这些数字是**旧农场/3-way 表示**的外推，不是当前 branch portfolio 的账。
- `t11-debt-map-w1`（2026-12-03）的当前口径：
  - 76 open = 35 模板 triple + 41 直挂；
  - 31 branch-required + 4 uniform；
  - 12 条完成级 triple = **339.2 CPU·h**；23 条 UNRESOLVED（census 量级
    3,025 h）；41 直挂 census est **298.3 h**；
  - 单条最大：`1_1_1` 84,021 叶 = **53.9 h**、`1_1_2` 114,170 叶 = **73.3 h**；
  - `4_4_4` 15,632 叶 = **10.0 h = 3.23× HOL 3.10 h**（用户 2026-12-03 明批）；
  - packed 1.92 s/叶时 `4_4_4` = 8.34 h = 2.69× HOL（3× 带内）。
- 旧农场外推的 99k–179k h 只能说明“旧表示不可排产”，不构成数学否证，
  也不能拿来给 branch portfolio 定价。

## 3. 复现入口

- `~/c17_backup/lane_snapshots/t11-quickwin-census-w1/`（`DELIVERY.md`、
  `TERMINAL11_CENSUS.tsv`、logs）。
- `~/c17_backup/lane_snapshots/t11-bfarm-pilot-w1/`（pilot 标定 110 叶、
  单条 1.1633 CPU·h、54× HOL-azure 双锚）。
- `~/c17_backup/lane_snapshots/t11-755-decomp-audit-w1/`（叶数/每叶分解）。
- 原 pq §8 2026-12-02 两条与 2026-10-30 `t11-bfarm-pilot-w1` 条；现已改为
  指向本文件的短指针。
