# DEF-FIX 章程 — `certified-ineq-nonlp`：退役非 LP 注册表 `True` 回落

> 状态：已完成并通过岛式验收。依据 = 用户 2026-12-01 指令「`else true` 这个问题你来处理」。
> 范围仅限非 LP 注册表回落及三条 VACUOUS 影子接口；不改任何直挂父债陈述，
> 不动两条真实 `*Ids` 债务，不新增 axiom/sorry/native_decide。

## 1. 问题

`lean/Kepler/Assembly/LpIneqProps.lean` 的 `lpIneqProp` 原先为
`certLookupDomain` 内非 LP id 返回 `True`。这使三条无消费者的影子声明

- `Kepler.Assembly.nliOx3q1hIds`
- `Kepler.Assembly.nliMainNonlinearTerminalV11Ids`
- `Kepler.Assembly.nliPackIneqDefAIds`

成为 VACUOUS 假闭合接口。项目审计已判定它们不是真债；它们不在
`Kepler.Final` 验收锥内，但会把“看起来已闭合”的错误形状留在活跃 API 中。

## 2. 改动

1. `lpIneqProp`：LP 表内 id 与历史试点键 `"3397113841"` 的语义不变；
   其余 id（包括 `certLookupDomain` 内非 LP 键）统一为 `False`。
2. 删除上述三条 VACUOUS `theorem ... := sorry`。这不是把真债删没：
   三条声明已被判定为假闭合影子、无消费者、不在验收锥；根面中的
   `nliOx3q1h` / `nliMainNonlinearTerminalV11` / `nliPackIneqDefA` 直挂父债
   仍按原陈述和原 sorry 状态保留。
3. 保留 `nliLpIneqsIds` 与 `nliKcblrqcIneqDefIds` 两条真实清单侧债务。
4. 同步 `nli_debt_atlas.py`：文件桩口径改为 454，验收锥口径仍为 457，
   关系为 `文件桩数 + 3 = pq SORRIED`（4 直挂 + 1 hLP − 2 条保留的 `*Ids`）。
5. `LpIneqProps.lean` 是生成件；本次为手工 DEF-FIX 修订，未来再生成时必须
   重放本章程，不得恢复非 LP `True` 回落。

## 3. 验收（2026-12-01 实测）

- 全仓 Lean 源中不再出现 `certLookupDomain then True` 或三条已退役声明；
- `LpIneqProps.lean` 岛式编译 RC=0（7.73 s / 5.82 GB）；非 LP id 负探针 RC=0；
- `Nli.lean` 岛式编译 RC=0（276.18 s / 11.83 GB；427 条既有 `declaration uses sorry`
  警告、0 error）；`Kepler.Final` 岛式编译 RC=0；
- `#print axioms Kepler.the_kepler_conjecture_e2e` 候选池与主池基线逐字节一致：
  589 行，sha256 `b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069`；
- `nliLpIneqsIds` / `nliKcblrqcIneqDefIds` 仍按预期带 `sorryAx`（真实债务保留）；
  三条退役接口的负探针均为 `unknownIdentifier`；
- `python3 scripts/nli_debt_atlas.py --check` PASS（454 + 3 = 457）；
- `python3 scripts/nli_obligation_graph.py --check` PASS。

> **后续注（2026-12-01 同日 `52002892` / `2b3e462a`）**：`fhb-sym-split-w1` 关闭
> rest 22 `nliRestFHBVYXZa`、`lp-t11-shared` 关闭 3 条 LP 债后，文件桩口径为
> **450 + 3 = 453**；本章程验收命令的当前数字以 `docs/priority-queue.md`
> 文件头为准。

## 4. 明确不做

- 不把三条影子声明改成 `False` 后保留为 sorry（会制造假命题）；
- 不把 LP/Kc 两条真实 `*Ids` 一并删除；
- 不借本章程修改任何直挂父债、LP pin、585 信任基座或 HOL parity 口径。
