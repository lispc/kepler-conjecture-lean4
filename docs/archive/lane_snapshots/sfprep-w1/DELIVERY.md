# DELIVERY — sfprep-w1（2026-10-27，基线 `4ff27ac1`）

车道任务：Assembly §2b 其余四个 True 占位（`FinalGraph` :1518 / `AllUniq`
:1520 / `GoodFacesV3` :1522 / `VerticesSet2Eq` :1524）各立 SF 真化草案
（SF-59..62）+ 手写 unified diff 补丁草案（每槽捆绑
`goodGraphV4Spine_implies` 对应槽同车一行）。零正本改动（主仓 tracked
文件零写入，含 docs/）；零构建零锁（未运行 lake/lean，未触锁）。

## 文件清单

| 文件 | 内容 |
|---|---|
| `TASK.md` | 任务书（车道输入，原样） |
| `PROGRESS.md` | 车道进度快照（研究结论 + 折算裁定记录） |
| `SF-59-finalgraph.md` | 第 3 支 `FinalGraph` 草案（(a)-(f) 全节） |
| `SF-60-alluniq.md` | 第 4 支 `AllUniq` 草案 |
| `SF-61-goodfacesv3.md` | 第 5 支 `GoodFacesV3` 草案（含两支撑 def 随迁） |
| `SF-62-vertices.md` | 第 6 支 `VerticesSet2Eq` 草案（末支，桥退化 `h`） |
| `patches/59-assembly-finalgraph.patch` | 双文件 hunk：Assembly flip + GoodGraph 桥第三槽 |
| `patches/60-assembly-alluniq.patch` | 同上，第四槽 |
| `patches/61-assembly-goodfacesv3.patch` | 同上，第五槽 + 两支撑 def |
| `patches/62-assembly-verticesset2eq.patch` | 同上，第六槽 + 桥整体退化 |

## 每槽可行性一句话

- **SF-59 FinalGraph**：flip 源 `FinalGraphSpine`（GoodGraph.lean:71）体
  逐字可用（`g.final = true`，全函数、无 junk 分歧、无 arity 折算），
  意外消费面零（全树仅 GoodGraphV4 合取项 + 桥；Plane1.lean:28
  `PlaneGraphsP` 已有 `g.final` 折算先例）。
- **SF-60 AllUniq**：flip 源 `AllUniqSpine`（GoodGraph.lean:74）体逐字
  可用（`∀ l ∈ g.fgraph, l.Nodup`，无 junk 分歧），意外消费面零
  （TameList* `*AllUniq` 族为同名后缀异体，grep 逐条核对无引用关系）。
- **SF-61 GoodFacesV3**：flip 源 `GoodFacesV3Spine`（GoodGraph.lean:83-84）
  体逐字可用，但**须捆绑两支撑 def（`verticesSet2`/`facesAtV2`）逐字
  随迁**——GoodGraph 反向 import Assembly，二名在 Assembly 不可达
  （唯一结构性折算；异 namespace 镜像不冲突），其余零意外消费。
- **SF-62 VerticesSet2Eq**：flip 源 `VerticesSet2EqSpine`
  （GoodGraph.lean:89-90）体逐字可用（右支按 SF-57 先例全限定
  `Kepler.Text.TameLp.elementsOfList`），**硬依赖 SF-61 先行**
  （体引用 SF-61 随迁的 `verticesSet2`）；落定后桥体退化为 `h`，
  `GoodGraphV4Spine ↔ Assembly.GoodGraphV4` 全五槽 `Iff.rfl` 成立。

## 编号占用核查

`grep -rn "SF-59\|SF-60\|SF-61\|SF-62\|SF59\|SF60\|SF61\|SF62"
lean/ docs/`（排除 .lake/.git/reference）——**零命中**（2026-10-27 实证）；
`docs/statement-fix-proposals.md` 在册最新为 §58（SphereKit num1，已批），
§57（SF-57，已应用）。**59..62 全库未占用，本车道占用**。

## 同车件选择子（推定，以闸实测为准）

桥 `goodGraphV4Spine_implies`（GoodGraph.lean:128-130，现态
`⟨h.1, h.2.1, trivial, trivial, trivial, trivial⟩`）右嵌套 And 六槽选择子：

| 槽 | 选择子 | 补丁 |
|---|---|---|
| 1 `GoodList` | `h.1`（不动） | — |
| 2 `GoodListNodes` | `h.2.1`（SF-57 ②已落） | — |
| 3 `FinalGraph` | `h.2.2.1` | 59 |
| 4 `AllUniq` | `h.2.2.2.1` | 60 |
| 5 `GoodFacesV3` | `h.2.2.2.2.1` | 61 |
| 6 `VerticesSet2Eq` | `h.2.2.2.2.2` | 62 |

62 落定后桥体整体退化为 `h`（末支 defeq）。推法与 SF-57 ② 闸实测勘误
先例（`h.2` → `h.2.1`）一致。

## 落库建议（编排者）

- 闸序 **59 → 60 → 61 → 62 串行**（61→62 有硬依赖；各 patch 的
  Assembly hunk 行号按前置 SF 落地态书写，git apply 依上下文自动定位，
  hunk 计数已经 awk 结构自检 8/8 OK）。
- 每 patch 双文件 hunk 必须同一提交（GoodGraph 模块桥 = 全树唯一硬破
  点，SF-57 ② 同款纪律）。
- 落库后顺带刷新三处过时注记（可选）：Assembly `GoodGraphV4` docstring
  「后四合取项为骨架占位」、GoodGraph.lean:15-23 表（Assembly 旧行号
  :602-617）、GoodGraph.lean:124-127 桥 docstring「占位五合取…逐槽
  trivial」。
- 清偿义务记账：`jcajydu` 四槽见证（NEEDS，随 HOL
  restricted_hypermaps_are_planegraphs_v4 / JCAJYDU 归纳机器移植波）；
  `tameCorrespondenceIso` 清偿时正面消费（WMLNYMD 拆支清单）。

## 意外发现汇总

1. SF-61 的支撑件随迁为本车道唯一结构折算（SF-57 无此情形）；已在
   草案记档内联备选形态。
2. `textCapstone` 只消费 `hgg4.1`（:6315），`hgg4` 整体透传——四槽
   flip 对 capstone 零触碰。
3. TameLp.lean:5191-5192 注记「Assembly §1b GoodListNodes（现为 True
   占位）」已过时（SF-57 后未刷新），与 GoodGraph.lean:15-23 旧行号表
   同批可选刷新。
4. 主仓工作树现状：`git status` 唯一变更
   `A lean/Kepler/Interval/Cases/GiFactorization.lean`（既有暂存件，
   车道外产物，本车道未触碰）。
