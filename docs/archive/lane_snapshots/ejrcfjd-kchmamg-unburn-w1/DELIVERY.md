# DELIVERY — lane ejrcfjd-kchmamg-unburn-w1（LA35 EJRCFJD 拆段接力）

**状态：两件真闭。** `KCHMAMG_thm_p35` 与 `kchAzimQuad_p35` 在全文件探针中编译通过、
axioms 实测为标准三件套，≤316 行区域零 error。无 sorry/admit/native_decide，
两件陈述一字未改（diff 仅 5 个 hunk，全部在证明体内）。

## 验收实测（probe.log，全文件 + 尾部 #print axioms，2026-10-31）

```
'Kepler.Text.KCHMAMG_thm_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.kchAzimQuad_p35' depends on axioms: [propext, choice, Quot.sound]
```

## 根因（具体哪条战术、为何烧）

`KCHMAMG_thm_p35` 体内 `hnc0` 的直接项应用：

```lean
have hdart0 : (x0.1, rhoNode1 FF x0.1) ∈ FF := (lfVertKit_p35 hkeep hEE2 hv0).1
have hnc0 : ¬ Collinear ℝ ({(0:V3), x0.1, rhoNode1 FF x0.1} : Set V3) :=
  kchDartNonColl_p35 hkeep hdart0
```

`kchDartNonColl_p35`（LA35Pre:10371）结论形是 `¬ Collinear ℝ ({0, d.1, d.2})`，
`d` 是**隐式**参数——从 `hdart0` 反推得 `d := x0`，故实际产出 `{0, x0.1, x0.2}`。
have 的 ascription 钉成 `{0, x0.1, ρ x0.1}`，unifier 被迫把
**`x0.2 (= Prod.snd x0) =?= rhoNode1 FF x0.1`** 当 defeq 判——这是几何事实
（恰为 `kchRhoDet_p35` 的内容），不是 defeq。unifier 在
`whnf / unfoldBothDefEq / tryHeuristic` 里无界展开：`Prod.fst/snd` 的 matcher、
`rhoNode1`（hypermapOfFan/invFun 链）、以及上下文里的 setOf/insert/singleton 项
（`hpset : {x | ∃ m < p, ρ^[m] x0.1 = x} = V` 等）。`set_option diagnostics true`
实测计数：`setOf ↦ 455256`、`Membership.mem ↦ 331100`、`Set.singleton ↦ 289734`、
`insert ↦ 162976`，且 `f a =?= f b` 启发式内 `Prod.fst ↦ 289732`。400k heartbeats
确定性超时；30M/2h/43GB 不终态与它同源（unifier 不失败、只无限展开）。

**归因陷阱**：`set_option profiler true` 把 12.5s 记在 `refine` 名下（失真）——
逐段二分（探针 9–17：241/250/254/272/276/281 切断）最终钉死在 hnc0（274–276 行）。
此前所有 in-context 的 refine 疑点（含 300 行终 refine 的全 mvar 骨架）都是被
上游 hnc0 连坐。

**修法一句话**：先 have 中转、再逐字改写，unifier 零暴露——

```lean
have hnc0 : ¬ Collinear ℝ ({(0:V3), x0.1, rhoNode1 FF x0.1} : Set V3) := by
  have h := kchDartNonColl_p35 hkeep hx0FF
  rwa [← kchRhoDet_p35 hkeep hEE2 hx0FF] at h
```

（`kchRhoDet_p35 : ρ x0.1 = x0.2`；`rw … at h` 纯句法重写 `x0.2 → ρ x0.1`，
改完后 h 与 ascription 逐字相同，`rwa` 的 assumption 直收。死代码 `hdart0` 一并删除。）

## 连带修好的三个同族潜伏错（原被 hnc0 烧穿掩盖，修复后逐个暴露）

1. **KOMWBWC 调用少传一组参数**：`kchKOMWBWC_p35` 的 `∀ {V E FF}` 是隐式，
   其后 `LocalFan → EE2 → v → …` 是显式参数；原 12 参调用把 `x0.1` 打进
   LocalFan 槽（Application type mismatch）。补成
   `kchKOMWBWC_face_p35 hkeep hEE2 hkeep hEE2 x0.1 …`。
2. **bullet 内 `rwa [hPsp]` 必败**：`hPsp` 的 affineSpan 项带 `↑`coercion
   （承自 kchPlane_p35/kchPlaneDet_p35），`rw`/kabstract 要句法匹配而目标无 ↑；
   照 prefix 同款（LA35Pre:11783）改 `rw [← hPsp] at hx; exact hx`（exact 吃 defeq）。
   bullet2 另补 `dotProduct_comm`（目标 `z ⬝ e = 0` vs 件出 `cross ⬝ z = 0`）。
3. **`kchAzimQuad_p35` 的 `{P}` 隐式不可合成**（该 P 不出现在任何前件），
   终调用补 `(P := P)`。另：死代码 `set H := Fan.hypermapOfFan 0 V E hF with hHdef`
   （H/hHdef 全程未用）删除。

## kchAzimQuad_p35（原 186 行 show 错）

`show (rhoNode1 FF)^[n + 1] x0.1 ∈ V` 对目标 `rhoNode1 FF (ρ^[n] x0.1) ∈ V` 非
defEq（`Nat.iterate` 定义形是 `f^[n+1] x = f^[n] (f x)`）。改
`rw [hv'n, ← Function.iterate_succ_apply' (rhoNode1 FF) n x0.1]`（带全显式参数——
裸 `← iterate_succ_apply'` 会因元变量模式被 rw 拒收）。

## 最终 heartbeats

- KCHMAMG：**删除熔丝行**（ORIG 的 `set_option maxHeartbeats 30000000 in` 一并删），
  现用文件全局 **5,000,000**；实测在 400k 熔丝下已通过（探针 22/23），
  故 KCHMAMG 实际消耗 **< 400,000**（≪ 2M 上限）。
- kchAzimQuad：ORIG 既有的 `set_option maxHeartbeats 10000000 in` 未动（非本车道
  改动点；该件同样在低水位通过）。

## 探针轮数与调用数（自报，按 2× 估算）

- 串行单进程探针 **23 次**（其中 5 次全文件/大半文件，其余为 head 切断二分）；
  bash 工具调用 33 次（含读写/生成 diff）。按 2× 自报 ≈ **66 调用当量，
  墙钟约 55 分钟**，预算内收尾。
- 定位链：profiler（refine 12.5s）→ refine#1 排除 → 终 refine 全 mvar 骨架仍烧 →
  T1 小上下文对照（快）→ stepwise 拆步 → 逐段 head 切断二分（241/250/254/272/
  276/281）→ hnc0；`set_option diagnostics true` 给出展开计数定量佐证。

## 残留（非本车道）

第 **4764–5009** 行 monotrig2 尾波错误（`le_or_lt`/`lt_or_le`/`lt_of_succ_lt`
未知标识符、`sub_eq_zero` 应用形、`Option NNReal` 匿名构造等）＋
`HNOWRAP_OF_KCHMAMG_p35` / `monoHalfPos_p35` 的 sorryAx——均属另一车道责任区，
本车道 ≤316 行区域零 error、零 sorry。

## 交付物清单（本目录）

- `kit-kchmamg-unburn.diff` — `diff -u /tmp/la35split/LA35Sfx.ORIG.lean
  /tmp/la35split/lane_kchmamg/LA35Sfx.lean`，5 个 hunk 全部在 ≤316 行区域，
  陈述零改动。
- `probe.log` — 最终全文件验收探针（含两条 `#print axioms` 实测行）。
- `DELIVERY.md` — 本文件。
- 工作副本：`/tmp/la35split/lane_kchmamg/LA35Sfx.lean`（含 23 份探针日志
  probe1–probe23 与 probe_final.log 备查）。
