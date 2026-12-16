# DELIVERY — ledger-recon-w1

日期：2026-10-28 ｜ HEAD：7b41ef60（实测 `7b41ef608eac09c3eee2deb6201f538fb8b08b91`）

## 交付物

| 文件 | 说明 |
|---|---|
| `$S/ledger-recon-w1/direct-source-triage.tsv` | 更新版手注账，**152 物理行 = 表头 + 151 数据行**；TSV、UTF-8、无 BOM、无 CR；表头与列序原样 |
| `$S/ledger-recon-w1/Evidence.md` | 进出全表、与编排者名单的出入、分级归纳、漂移复核、诚实边界 |
| `$S/ledger-recon-w1/DELIVERY.md` | 本文件 |

终表不变式（已验证）：数据行 **151** = 地图 SORRIED **151**（name-set 逐名 diff = IDENTICAL）；7 列零坏行；出列 23（编排者报 24，其中 WKEIDFT_concl 为幻影，见 Evidence §2）；进入 25；保留 126 行中 118 行 line 列经逐行 grep 复核后修正（机械平移：Assembly +190 / PA25 +86 / LA24 +4 / LA22 +4 / LA27 +1 / LA1 +857）。

## 预算实账

- 工具调用：约 22 次（上限 60）；墙钟约 20 分钟（上限 1h）。
- 主仓 tracked 零改动：全程仅 `grep / sed -n / git rev-parse / awk / python3(临时文件)`；未触 `lean/.lake/`，未跑任何 `lake` 子命令、未跑 Lean。
- 抽查升级为**全量复核**（126/126 保留行）后按豁免条款修正 line 列——这是对原任务"抽 20 行"的加严，非扩权。

## 诚实边界（摘要，详见 Evidence §7）

1. 编排者名单的 `WKEIDFT_concl` 在 HEAD 两文件中均不存在（`grep -i wke` 零命中），出列实为 23；行数算术实测为 149 − 23 + 25 = 151。
2. `ztg4_ALT` 定级 C、`mnt11_anchor` 定级 E（常量级污染口径并入）均含判断成分，判据已写明。
3. 保留行的理由/锚文本未逐条复核；`.hl` 范围取自源内注释，未对照 HOL 库。
4. 地图与 Lean 源的一致性未验证（超出本车道职责）。

## 编排者落库清单（预期 = 两条命令）

```bash
cp ~/c17_backup/lane_snapshots/ledger-recon-w1/direct-source-triage.tsv \
   docs/scouts/direct-source-triage.tsv
git add docs/scouts/direct-source-triage.tsv && \
  git commit -m "scouts: reconcile direct-source-triage with HEAD e2e map (7b41ef60): -23/+25, refresh line refs"
```

预期 diff 形态：数据行 149 → 151；删除 23 行（§3：11 穿透即闭 + 10 换真根 + nliCell3CJFZZDW + real_model_ztg4）；新增 25 行（表尾，按 10 箭头根 / 6 LA33 片 / 5 PA18 片 / YRTAFYH_p17 / YXIONXL3_concl / mnt11_anchor / ztg4_ALT 排序）；118 行仅 line 列数字变化。

落库后自验：

```bash
awk -F'\t' 'NR>1' docs/scouts/direct-source-triage.tsv | wc -l          # 期望 151
tail -n +2 docs/scouts/direct-source-triage.tsv | cut -f1 | sort | uniq -d   # 期望空
awk -F'\t' 'NF!=7' docs/scouts/direct-source-triage.tsv | wc -l          # 期望 0
```
