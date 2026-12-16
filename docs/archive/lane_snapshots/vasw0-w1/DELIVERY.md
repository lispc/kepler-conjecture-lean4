# DELIVERY.md — vasw0-w1（VASYYAU 战役 Wave 0）

基线 HEAD：`7212c90e`。**主仓 tracked 零改动**（所有编辑在 `/tmp/vasw0-w1/b/`，
产物 patch 在本目录）。

## 一句话总结

Wave 0 三任务：**B1 YEBWJNG ✓ 真证**（标准三）、**B2 CQAOQLR ✓ 原地真证**
（LA16 零 sorry 收官）、**B3 KEITDWB ✓ 端口落库**（标准三）；**A 原地贴入经机器
证据判 DAG-BLOCKED**，其可交付子集（WGDHPPI discharge 接线）已随 LocalConcl
patch 落地。装债陷阱逐件探针验证：见 Evidence.md。

## Patch 清单（编排者按序落库，每个 patch 建议独立 commit）

| # | 文件 | 内容 | 行数（approx） |
|---|---|---|---|
| 1 | `lean/Kepler/Text/YebwjngKit.lean` | **新文件**：`YEBWJNG_kit`（≈128 行体）+ `KEITDWB_kit`（≈22 行体） | +153 |
| 2 | `lean/Kepler/Text/LocalAuto16.lean` | `CQAOQLR_p16` 原地组装（+import FanBaseKit，无环实测）；coverage note 更新 | +170 / −3 |
| 3 | `lean/Kepler/Text/LocalConcl.lean` | +import VasTuaKit / YebwjngKit；`WGDHPPI_discharged := WGDHPPI_vaskit`；`YEBWJNG_discharged := YEBWJNG_kit`；(b) 名单注释更新 | +30 / −12 |

应用顺序：1 → 2 → 3（LocalConcl 依赖前两件的 olean 存在；新文件先 `git add -N`）。

## 验证（车道 farm 实跑，日志 logs/）

- `kit_build3.log`：YebwjngKit.olean RC=0。
- `probe_p1.log`：`YEBWJNG_kit` / `KEITDWB_kit` axioms = `[propext, Classical.choice, Quot.sound]`。
- `la16_build*.log` + `probe_p2.log`：LocalAuto16 RC=0，`CQAOQLR_p16` axioms = 标准三。
- `concl_build.log` + `probe_p3.log`：LocalConcl RC=0，`WGDHPPI_discharged` / `YEBWJNG_discharged` axioms = 标准三。
- 面探：`probe_face.log`（W0 触及面汇总，见 Evidence.md）。

## A 的 BLOCKED 报告（交编排者裁决）

LA25 三 stub 原地贴 kit proof 不可行（车道无解）：
1. 环：`LA25 → LA33/LA18/LA26 → LA27 → LA25`（LocalAuto27:132 import LocalAuto25，
   传递闭包脚本实测，三条路径）。
2. kit proof 的三件依赖（GSXRFWM_p33/AURSIPD_p18/BB_RHO_NODE_IVS_p26）恰在这三个
   环内文件；孪生级联 >700 行（AURSIPD 本体 309 + LA18 内部助手 + LA26 件）=
   SCOUT 明禁的同型复制。
3. SCOUT 勘误建议入档：§1.2「kit 依赖全 standard-three」只证了「已证」，
   未证「对 LA25 可 import」。

编排者选项：(i) 接受 LocalConcl discharge 路线为 WGDHPPI/YEBWJNG 的正式收口
（本 patch 已做）；(ii) 编排级 DAG 重构（拆 LA27→LA25 边等）后再原地贴；
(iii) 授权大孪生（不推荐）。

TUAPYYU1_p25 / TUAPYYU_discharged：保持 sorry（两个 JOTSWIX 端点引理 SORRY，
Wave 2 + DAG 决策范围，SCOUT §1.3 早有判词）。

## 给 Wave 1+ 的接口

- `YebwjngKit.KEITDWB_kit`：ASSWPOW / VASYYAU-2b-i 的 KEITDWB 消费点直接可用
  （arcV 三角不等式，Mathlib `angle_le_angle_add_angle` 桥）。
- `LocalConcl.YEBWJNG_discharged` / `WGDHPPI_discharged`：下游（PWEIWBZ 叶）经
  LocalConcl 取真值，勿再碰 LA25 转发行。
- CQAOQLR 已真：PWEIWBZ 的 10 片叶子之 `CQAOQLR` 消费解除阻塞。
