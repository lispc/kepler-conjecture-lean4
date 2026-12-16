# DELIVERY — map-metrics-v2（全局可达图指标 v2）

> 车道：`map-metrics-v2`。主仓 `~/repos/kepler-conjecture-lean4`。
> 运行基线：**HEAD `5384f11d`**（全部读数）；另附 c1 Stage 1 `a31177c9` 的 e2e 读数。
> 主仓 tracked 零改动；kit 只读 `git apply --check` 在 `5384f11d` 与 `a31177c9` 均 PASS。
> 禁 `lake`；所有编译/运行均 standalone `lean`。

## 0. 一句话

修好了 e2e 地图的旧口径（`TOTAL_REACHABLE_KEPLER_DECLS` 只算有值节点且名字误导），
新增 **K_REACH / K_SORRIED / K_AXIOM / K_MODULES / K_UNIVERSE / COVERAGE / ORPHANS / SHIMS**，
新增 `ROOT` 参数与 `DUMP_TREE=1` 节点表；新增 `global_reach_map.lean` 多根地图
（e2e + PackingConcl 61 + LocalConcl 92 + 章 capstone）。e2e 在 `5384f11d` 校准回
**SORRIED = 123**（与 TSV 逐行一致），c1 `a31177c9` = **129**（真实债显形）。

## 1. 指标定义（v2）

| 指标 | 定义 | 用途 |
|---|---|---|
| **K_REACH** | 根 proof-term 闭包内 distinct Kepler 声明数（树节点；含 axiom/opaque） | 主指标（树越大越好） |
| **K_SORRIED** | 闭包内**值里直接含** `sorryAx` 的声明数 | 信息项 |
| **K_AXIOM** | 闭包内 Kepler 公理数（含 `native_decide` 的 `*_native_decide.ax_*`） | 护栏 |
| **K_MODULES** | 可达声明所在的不同模块数 | 树广度 |
| **K_UNIVERSE** | 当前 env（`import` 闭包）中 `Kepler.*` / `_private.Kepler.*` 声明总数 | COVERAGE 分母 |
| **COVERAGE** | K_REACH / K_UNIVERSE | 覆盖率 |
| **TOTAL**（legacy） | **有值**的可达声明数（旧 `TOTAL_REACHABLE_KEPLER_DECLS`） | 仅历史对照 |
| **ORPHANS** | K_UNIVERSE − 树（import 闭包有、树里没有） | 主指标 |
| **SHIMS** | 树内 `Kepler.Text.*_concl` 且存在 `*_concl_discharged` / `*_discharged` | 主指标 |

**树只认 proof-term 可达，不认 import 闭包**：遍历只展开 `ConstantInfo.value? true`，
子节点只收 `Kepler.*` / `_private.Kepler.*`；`import` 进来但无根引用的声明 = ORPHANS。

**旧口径 bug（已记录在 docs）**：`TOTAL_REACHABLE_KEPLER_DECLS` 只统计有值节点
（比 K_REACH 少 624 axiom + 78 其它无值声明）；历史文档的 218,326 与 TSV 的 2,077,226
是两个不同计数。工单所述「把 Mathlib 算进去」在本仪器上不可复现
（`TOTAL 2,077,393 < K_UNIVERSE 2,093,836`），真实缺陷是命名 + 只算有值节点。

## 2. 基线读数

### 2.1 e2e 单根（仪器校准）

| 指标 | A：`5384f11d`（c1 前） | B：`a31177c9`（c1 Stage 1 后） |
|---|---:|---:|
| K_REACH | **2,078,095** | 2,078,302 |
| K_SORRIED | **123** | **129** |
| K_AXIOM | 624 | 624 |
| K_MODULES | 4,168 | 4,171 |
| K_UNIVERSE | 2,093,836 | 2,094,054 |
| COVERAGE | 99.25% | 99.25% |
| TOTAL (legacy) | 2,077,393 | 2,077,600 |
| ORPHANS | 15,741 | 15,752 |

校准证据：A 的 123 行 SORRIED 源清单与 [`docs/e2e-reachability-map.tsv`] 逐行一致
（`comm -3` 无输出，见 `logs/`）。B 的 129 = A 的 123 − 1（假债 `UPFZBZM_concl` 出列）
+ 7（PA15×5 / PA16 `QZYZMJC` / PA2 `GRUTOTI1_concl` 真源显形）；`K_AXIOM` 624 不变。

### 2.2 global 多根（`5384f11d`）

根枚举：`PackingConcl` **61** + `LocalConcl` **92** + e2e **1** = **154**。
手动章 capstone 在本次运行中因**名字写错**被跳过（`ROOT_SKIP` 2 条）：
脚本里写成 `Kepler.Text.PackingAuto25.OXLZLEZ`，实际全名是 `Kepler.Text.OXLZLEZ`；
`PACKING_CHAPTER_MAIN_CONCLUSION` 同理。**交付脚本已修正**，但本次 union 读数是
**154/156 根的下界**（补跑后只会增加）。详见 `global-reachability-map.md` §6。

| 指标 | 值 |
|---|---:|
| 根总数 | 154 / 156 |
| **UNION K_REACH** | **2,079,502** |
| **UNION K_SORRIED** | **190** |
| UNION K_AXIOM | 624 |
| UNION K_MODULES | 4,179 |
| UNION TOTAL (legacy) | 2,078,800 |
| K_UNIVERSE | 2,094,326 |
| COVERAGE | 99.29% |
| **ORPHANS** | **14,824**（public 11,295 / private 3,529） |
| **SHIMS** | **21**（`SHIMS_SORRIED` = 3） |
| K_SORRIED > 0 的根 | 73 / 154 |

多根 vs e2e：**+1,407 树节点 / +67 直接 sorry 源**——packing chapter 与 local 装配出口
的真实债只在多根视图显形。

每根 Top 5（K_REACH）：e2e 2,078,095/123；`nonlinear_imp_lp_main_estimate_p16_discharged`
5,858/14；`JEJTVGB_p16_discharged` 5,855/14；`OXLZLEZ_concl_discharged` 4,586/**31**；
`HIJQAHA_discharged` 4,540/3。

## 3. ORPHANS 样本（前 10）

`ORPHANS_TOTAL 14,824`（public 11,295 / private 3,529）。前 10：

| 模块 | 声明 |
|---|---|
| `Kepler.Assembly.IdLists` | `Kepler.Assembly.AllCertifiedMirror` |
| `Kepler.Assembly.IdLists` | `Kepler.Assembly.CertifiedIneqHoldsMirror` |
| `Kepler.Assembly` | `Kepler.Assembly.IsHypermapOfList.casesOn` |
| `Kepler.Assembly` | `Kepler.Assembly.IsHypermapOfList.mk._flat_ctor` |
| `Kepler.Assembly` | `Kepler.Assembly.IsHypermapOfList.rec` |
| `Kepler.Assembly` | `Kepler.Assembly.IsHypermapOfList.recOn` |
| `Kepler.Assembly.IdLists` | `Kepler.Assembly.TheNonlinearInequalitiesFilled` |
| `Kepler.Assembly.IneqPilot` | `Kepler.Assembly.allCertified_pilot` |
| `Kepler.Assembly.IdLists` | `Kepler.Assembly.certLookupDomain` |
| `Kepler.Assembly` | `Kepler.Assembly.certifiedIneqHoldsPilotCase` |

> 含编译器生成件（`casesOn`/`recOn`/`_flat_ctor`）；人工核优先看 theorem/def。
> 完整前 50 在 `logs/global_5384.out` 的 `--- ORPHANS FIRST 50 ---`。

## 4. SHIMS 表（21 条）

| `*_concl` | discharge | concl 自身 sorried |
|---|---|---|
| CHQSQEY_concl | CHQSQEY_concl_discharged | false |
| DUUNHOR_concl | DUUNHOR_concl_discharged | false |
| GLTVHUM_concl | GLTVHUM_concl_discharged | false |
| GRHIDFA_concl | GRHIDFA_concl_discharged | false |
| GRUTOTI1_concl | GRUTOTI1_concl_discharged | **true** |
| IPVICGW_concl | IPVICGW_concl_discharged | false |
| LUIKGMH_concl | LUIKGMH_concl_discharged | false |
| LXDEYBO_concl | LXDEYBO_concl_discharged | false |
| MTMLSRF_concl | MTMLSRF_concl_discharged | false |
| OAPVION1_concl | OAPVION1_concl_discharged | false |
| OAPVION2_concl | OAPVION2_concl_discharged | false |
| OAPVION3_concl | OAPVION3_concl_discharged | false |
| QXSKIIT_concl | QXSKIIT_concl_discharged | **true** |
| RDWKARC_concl | RDWKARC_concl_discharged | false |
| RSIWAMP_concl | RSIWAMP_concl_discharged | false |
| UNPNFVW_concl | UNPNFVW_concl_discharged | false |
| UPFZBZM_concl | UPFZBZM_concl_discharged | **true** |
| UTEOITF_concl | UTEOITF_concl_discharged | false |
| WKEIDFT_concl | WKEIDFT_discharged | false |
| YRTAFYH_concl | YRTAFYH_discharged | false |
| unadorned_MMs_concl | unadorned_MMs_discharged | false |

红线 3 条：`GRUTOTI1_concl` / `QXSKIIT_concl` / `UPFZBZM_concl` 已有 discharge
但 concl 自身仍 `sorryAx`——与 c1 修的 `RDWKARC_concl_discharged` 假债同类，
优先核 discharge 是否真正承接。

## 5. 运行命令（standalone，不用 lake）

```bash
REPO=~/repos/kepler-conjecture-lean4
LP=$(cat /tmp/lfainteg/asm_check/leanpath.txt)
FARM=/tmp/reachfarm/lib            # scratch farm，见下
cd $REPO

# --- 0) 建 farm（只读 .lake；硬链接镜像 + 用 git 源重编被污染模块）---
mkdir -p $FARM /tmp/reachfarm/build/Kepler/Text
cp -Rl $REPO/lean/.lake/build/lib/lean/Kepler $FARM/Kepler
cp -l  $REPO/lean/.lake/build/lib/lean/Kepler.olean $FARM/Kepler.olean
git show 5384f11d:lean/Kepler/Text/PackingAuto25.lean > /tmp/reachfarm/build/Kepler/Text/PackingAuto25.lean
git show 5384f11d:lean/Kepler/Assembly.lean        > /tmp/reachfarm/build/Kepler/Assembly.lean
rm -f $FARM/Kepler/Text/PackingAuto25.olean $FARM/Kepler/Assembly.olean
( cd /tmp/reachfarm/build
  LEAN_PATH=$FARM:$LP lean -o $FARM/Kepler/Text/PackingAuto25.olean Kepler/Text/PackingAuto25.lean
  LEAN_PATH=$FARM:$LP lean -o $FARM/Kepler/Assembly.olean Kepler/Assembly.lean )

# --- 1) e2e 单根（默认 ROOT）---
LEAN_PATH=$FARM:$LP nice -n 19 lean lean/scripts/e2e_reach_map.lean > /tmp/reachmap.out

# --- 2) 任意根 ---
LEAN_PATH=$FARM:$LP REACH_ROOT=Kepler.Text.OXLZLEZ \
  nice -n 19 lean lean/scripts/e2e_reach_map.lean > /tmp/reach_oxlzlez.out

# --- 3) DUMP_TREE 节点表（TSV；约 2M 行）---
LEAN_PATH=$FARM:$LP DUMP_TREE=1 \
  nice -n 19 lean lean/scripts/e2e_reach_map.lean > /tmp/e2e-tree.tsv

# --- 4) 全局多根 ---
LEAN_PATH=$FARM:$LP nice -n 19 lean lean/scripts/global_reach_map.lean > /tmp/global_reach.out
```

注意：`$FARM` 里的 olean 是 `.lake` 的硬链接，**必须先 `rm` 再 `lean -o` 写新文件**，
否则会写穿主仓 `.lake`。`IO.monoMsNow` 在 `CoreM` 里返回 0（已知坑），计时用 shell `time`。

## 6. 交付物

| 文件 | 说明 |
|---|---|
| `kit-map-metrics-v2.diff` | 4 文件 kit（2 脚本 + 2 docs）；对 `5384f11d` / `a31177c9` 均 `git apply --check` PASS |
| `e2e_reach_map.lean` | v2 e2e 地图（ROOT 参数 + v2 指标 + DUMP_TREE 节点表 + 模块聚合表） |
| `global_reach_map.lean` | 多根地图（e2e + PackingConcl/LocalConcl 自动枚举 + 章 capstone 手动清单） |
| `e2e-reachability-map.md` | 更新后的 e2e 文档（v2 定义/基线/校准/命令/DUMP_TREE；v1 归档保留） |
| `global-reachability-map.md` | 新建的全局地图文档（根集合/指标/读数/ORPHANS/SHIMS/命令） |
| `logs/` | 全部原始读数（e2e 123/129、global、校准 diff、重编日志、dump 冒烟） |
| `Evidence.md` | 命令原文 + RC + 关键证据链 |

## 7. 下波建议

1. **补跑 156 根**：交付脚本已修正 capstone 全名，补跑后升级 global union 读数
   （预期 K_REACH 增加 PA25 `OXLZLEZ` + `PACKING_CHAPTER_MAIN_CONCLUSION` 闭包）。
2. **ORPHANS 分诊**：过滤 `casesOn/recOn/_flat_ctor/rec` 等生成件；`Assembly.IdLists` /
   `IneqPilot` 是最大孤儿簇，判定「未接线资产」还是「死代码」。
3. **SHIMS 3 红线**：`GRUTOTI1_concl` / `QXSKIIT_concl` / `UPFZBZM_concl` 的 discharge
   是否真承接；与 c1 假债清理同模式。
4. **页面树**：`DUMP_TREE=1` 已有 `generated` 列（证书层可折叠）与模块聚合表；
   e2e 树 2.08M 节点，建议模块聚合 + 按需展开 + 仅债务路径。
5. **仪器卫生**：`.lake` 共享 olean 会被并行 REWIRE 闸测试污染（2026-11-03 事故）；
   所有地图读数应固定用 scratch farm + `git show <ref>` 源重建，或等 `lake` 重建完成。

## 8. 预算

- 工具调用：约 85 次（≤120）。
- 墙钟：约 1 h 20 min（≤3 h）。
- 重型计算：PA25 重编 21 s、Assembly 重编 32 s（各两次 farm）、e2e 单根 9 min（含
  K_UNIVERSE 全扫描 ~7 min）、global 全量 154 根约 14 min（被编排者按用户请求暂停后，
  已有完整 run1 输出可用）。
