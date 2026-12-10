# 证书资产盘点（certificates/ + pipeline/ + reference/_distfiles，2026-12-01）

> 只读盘点，新增文件，不改既有文件。机读表：[`certificate-asset-inventory-2026-12-01.tsv`](certificate-asset-inventory-2026-12-01.tsv)。
> 口径：「不需新证明即可闭」= 已有证书/证明对象可 replay，不需要新数学；仍可能需要
> Lean checker、陈述桥或生成器工程。case input（box+prog）不算证书。

## 1.  headline

- **唯一命中当前 open 债务的证书 JSON replay 候选**：`nliLp_6170936724`。
  资产：`pipeline/interval/out/prep_run/certs/prep-6170936724_plain.cert.json` 与
  `prep-6170936724_tm.cert.json`（各 ~161 KB）。它还需要 Lean interval checker +
  LP 陈述桥，但不需要新数学。
- **5735387903 不在“已有证书即可闭”集合**：只有
  `pipeline/interval/out/cases/5735387903.json`（case input：box + program），
  没有 `prep-5735387903_*cert.json`，也没有 `prod573`。这与双桥侦察结论一致：
  `hleaf573` 仍需生成/重放一次。
- `certificates/` 是空登记（证书本体不进 git）；`reference/_distfiles` 全是工具链
  源码/二进制包（dReal/FLINT/GMP/MPFR/SoPlex/GLPK/AFP/plantri），**不是**原版证书。
- `pipeline/lp` 的 pilot/socert 链路面向 hLP/LP 证书链；完整 Flyspeck 终端证书在
  `reference/flyspeck/formal_lp`（不在本次指定目录内），所以不把 43,078 终端 LP
  证书计入本盘点。

## 2. 覆盖计数（对当前 450 open）

扫描 `docs/nli-original-proof-retriage-2026-12-01.tsv` 的 open 行，按 original_id
映射到资产路径：

| 资产类别 | 命中 open 债务数 | 判词 |
|---|---:|---|
| `pipeline/interval/out/cases/*.json` | 129 | case input，不是证书；需要 checker/生成 |
| `pipeline/interval/out/cases_prep/*.json` | 2 | `nliLp_6170936724`, `nliT11_2445657182`；仍是 input |
| `pipeline/interval/out/prep_run/certs/*.cert.json` | 1 | `nliLp_6170936724`（plain+tm）；replay candidate |
| `pipeline/interval/out/nli2/certs/*.cert.json` | 0 | 不在当前 open 范围 |
| `pipeline/interval/out/prod549/**` | 0 | 549 已闭；是管线验证资产 |

`prep_run/certs` 共 30 个 `*.cert.json`（含 nli2 1 个）；除 `6170936724` 外，其余
命中的是已闭 T11 engine-leaf / delta 件或非当前范围件，不作为 open 债务资产。

## 3. 可执行建议

1. **先做 `nliLp_6170936724` replay 探针**：输入已有 plain/tm cert JSON；目标是复用现有
   interval checker 闭 `CertifiedIneqHolds "6170936724"`，再走 LP 陈述桥。它是当前唯一
   “无新数学”的 open 证书资产。
2. **5735387903 不要标成资产可闭**：只有 case input。按双桥侦察，先泛化
   `C549StmtBridge` 的 A1/A2/A3，再生成/重放 `hleaf573`。
3. 129 个 case-input 债务只说明“有原版 case/program 数据”，不说明可闭；排产时优先
   那些同时有 cert JSON、同 id 已闭桥、或 subsumption large 边的件。
4. 若未来把证书本体落 `certificates/`，按该目录 README 登记 SHA-256 与生成命令；
   本盘点不改动该登记。

## 4. 自检

- 计数命令：只读 Python 扫描 `pipeline/`、`certificates/`、`reference/_distfiles`，
  并按 retriage open 行匹配 `cases/cases_prep/prep_run/certs` 路径；结果写入 TSV。
- 未运行 Lean/Lake；未解析/重放任何证书；未修改既有文件。
