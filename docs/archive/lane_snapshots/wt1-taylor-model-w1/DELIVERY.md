# DELIVERY — wt1-taylor-model-w1（续：h0cut 修复后的复核与 D1 投影）

车道 `wt1-taylor-model-w1`（2026-11-25）。工作目录 `/tmp/wt1-taylor-model-w1/`，
快照 `~/c17_backup/lane_snapshots/wt1-taylor-model-w1/`。**零 Lean 编译、零主仓改动**。

## 判词（钉死对象）

1. **值函数 `w1aF` + 二阶 Taylor（中心点值 + 整盒 Hessian + HOL `find_max w`）**
   ⇒ **684 证书箱 / HOL 619 = 1.105× ⇒ D1 = PARITY（≤743）**。
2. **`D11 = w1F2` 的二阶 Taylor ⇒ NO-GO（当前表示）**（§3/§5.5 旧判词仍成立：
   四阶导数对象，箱 Hessian 放大 ≈5×10⁴）。
3. **旧 205/215 失败与 `scan597_two.tsv` 整表 VOID**（`h0cutI ≡ 1` 假项；
   `REPORT.md` §5.5 前 ERRATA 横幅）。

## 本轮做了什么（对应编排者 ①–⑥）

| 任务 | 结果 | 产物 |
|---|---|---|
| ① 独立复核 | `15871/RLLRLLR` 中心 `w1aF` 用**独立闭式 float（mpmath 50dps）**复算 = **+2.327851e−3**，车道紧括线包含它；faithful 失败 **15/677** 一致；**`L2<0` 实为 7 行（非 6）**，漏计 `15874/LLLLRLLRLLRLLL#0`（−1.59e−5） | `scripts/verify_indep.py`、`out/scan597_fix.tsv` |
| ② 15 行分类 | **值括号墙 13 行**（`fc_width 3.4–4.6e−4` vs `true_margin 1.3–2.8e−4`）+ **真曲率墙 2 行**（`15873/RRLR`，`supH≈110`）；元凶是 **`gA`/`gB` 的 direct 支 `r∈[0.48,0.56]`**（不是 `gC`） | `out/diag_fix.json`、`scripts/diag_fix.py` |
| ③ what-if 高次值括号 | **N=5** 使 13/15 行 `L2>0`；全表 N=5：`L2<0` **仅 2 行**、`<1e−4` 7 行、中位 **+4.11e−3**；`(0.5,1]` 段需半角归约（N≥17 才够 1e−4） | `out/scan597_hiorder_N5.tsv`、`out/hiorder_nsweep.json` |
| ④ D1 投影 | `15873/RRLR#0` → 6 叶（+5，深度 `{1:1,2:1,3:1,4:1,5:2}`）、`#1` → 3 叶（+2，`{1:1,2:2}`），0 capped ⇒ **677+7 = 684** | `out/refine_hol_15873_RRLR_{0,1}.json` |
| ⑤ 文档 | ERRATA 横幅 + §5.8（①–④ 数字）+ §5.9（Lean 建议）+ SPEC §2.1（值域精度） | `REPORT.md`、`TAYLOR_MODEL_SPEC.md` |
| ⑥ Lean 建议 | 方案 A（`lk_matan_direct` 升 5 项，60–100 行，低风险）；**方案 B（半角归约，100–150 行，覆盖 `(0.25,1]`，推荐加固）** | `REPORT.md` §5.9 |

## 关键数字

* 失败 15 → **值括号墙 13 / 真曲率墙 2**。
* N=5 全表：`L2<0` 2 行、`<1e−4` 7 行、中位 +4.11e−3、最小 −0.745（RRLR）。
* HOL 二分后：**684 箱**，`684/619 = 1.105×`，**PARITY**。
* 独立复核的唯一不一致：**`L2<0` 是 7 行不是 6 行**（数据一致，叙述少计 1）。

## 纪律

零 `axiom/sorry/admit/native_decide`；未编译 Lean；未用 uniform n³（RRLR 用 HOL
`find_max w` 中心二分）；what-if 括号明确标注**非证书**；96 片 split 列不参与判定。

---

## 追加轮（kit `dec5d406` 证书同款括号，2026-11-25 晚）

* 新增 `scripts/matan_prec.py`：四支（direct9 / mirror / wplus / u9）与
  `LeafKitPrec.lean` 逐支对应；自检 30 点 + 6 箱区间，mpmath 50 dps，**0 unsound**。
* 新增 `scripts/scan597_prec.py` → `out/scan597_prec.tsv`（677 行）：
  **`L2<0` 2 行**（只剩真曲率墙 `15873/RRLR`）、`<1e−4` **6 行**、中位 **+4.1315e−3**、
  650/677 有改善；中心值括号宽 **2e−7…4e−7**（最薄箱 6.0e−8）。
* `scripts/refine_hol_prec.py`：`15873/RRLR#0` → **6 叶**、`#1` → **3 叶**（0 capped）
  ⇒ **684 箱 = 1.105× ⇒ D1 PARITY**；与 what-if 的 684 逐一相同。
* 偏差记账：`15869/LLLLLLLLLLLLL` 实测 `+4.266e−5`（投影曾估 `+3.25e−4`，小 7.6×），
  剩余误差在 `mD`/`mDD` 通道。
* 文档：`REPORT.md` §5.10（新增）、§5.8c 标"已被取代"；`TAYLOR_MODEL_SPEC.md` §2.1
  换成四支切点表。

**一句话**：`L2<0` **2 行**、`<1e−4` **6 行**、RRLR refine **6+3 叶（+7）**、
**D1 = 684/619 = 1.105× ⇒ PARITY**。
