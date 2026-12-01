# 構造lemma lane（B案）スコーピング+設計レポート

作成: 2026-12-02 / BitVec bridge stage 4完了後の評価。実装判断用——実装は含まない。

## 1. 実態調査: mumei std/fixturesのbitwise契約の実際の形状

`semantics: bitvec`使用の実契約（std/contracts.mm, std/math/fibonacci.mm, std/math/safe_mul.mm, std/math/fixed_point.mm他、計7ファイル+テスト fixtures）を棚卸し。**支配的パターンは3つ**:

| パターン | 出現箇所 | 形状 |
|---|---|---|
| **除算逆元による乗算overflow検出** | safe_mul, saturating_mul, fp_mul | `requires: a == 0 \|\| (a * b) / a == b` — 積がwrapしなかったことの厳密条件 |
| **定数除算** | fp_mul, fp_div | `(a * b) / 10000` — 固定小数点のスケーリング |
| **変数シフト** | std/bitwise.mm | `x << n` / `x >> n`（`requires: n >= 0 && n < 64`） |
| 純粋bitwise演算 | std/bitwise.mm | `a & b` 等 — slice-1でカバー済み |

**決定的観察**: 現slice-1（除算なし・リテラルシフトのみ）では、**実在のbitvec契約の大半が対象外**。特にoverflow検出イディオムは実務契約の中核であり、これを外したbridgeの実用価値は限定的。

## 2. bv_decide能力の実測（pinned toolchain v4.15.0）

| 形状 | 結果 | 意味 |
|---|---|---|
| 単一乗算+bitwise混合 `(x*y)&&&1=(x&&&1)*(y&&&1)` | **証明成功（秒）** | in-slice乗算は実用的 |
| 変数除算 `(x/y)*y ≤ x` | SAT timeout | 変数除算は不可能 |
| **定数除算** `x/10000*10000 ≤ x` | **SAT timeout** | 定数除算でも不可能——circuit規模が本質的 |
| 仮説位置の除算 `(a*b)/a = b → (a*b)/a = b` | **証明成功** | 除算が仮説/反射位置ならbitblast不要 |
| 定義位置の除算 `result = (a*b)/10000 → result = (a*b)/10000` | **証明成功** | 同上 |
| 変数シフト `x <<< n`（n: BitVec 64） | Elaborate可能・意味論一致 | overshift→0はZ3 bvshlと同じ（mod-64 wrapではないことを反例probeで確認） |

**中核的発見**: bv_decideの限界は「除算について**推論する**」場合のみ。除算が定義的・仮説的位置に現れる分には証明が通る。実契約の多くは `result == (a*b)/10000` のようにensuresがbodyの定義そのものであり——この種は**現状でも理論上close可能**（ただしrendererが除算をskip対象としているため実際には到達しない）。

## 3. 構造恒等式の棚卸しとlemma化の見積もり

### 3.1 bv_decideで直接証明可能（lemma不要）

- 純粋bitwise恒等式: 交換・結合・分配・吸収・De Morgan（`&`/`|`/`^`）——bitblast小、実用レベル
- 単一乗算を含む低位bit恒等式（parity等）
- 加算の結合・交換（wrapping環として自明な回路）

### 3.2 bv_decide不可・人力lemmaが必要

| 恒等式 | 用途 | 証明の困難さ | bitblast削減効果 |
|---|---|---|---|
| **除算逆元elimination**: `(a*b)/a = b` ⟺ no-overflow(a,b) の書換え | overflow検出イディオム（最頻出） | **研究級**——BV符号付き除算のwraparound特性が絡む。128bit中間表現かhigh/low分割への書換えが必要で、その等式自体が非線形 | 大——除算回路を除去 |
| 定数除算のmagic-number書換え `x/10000` | fp_mul/fp_div | 中——magic number定数の正当性証明は一度きりだがBV64で人力証明は大掛かり（mathlibに既存形なし） | 中——ただし書換後も乗算+シフトは残る |
| 乗算の結合律 `(x*y)*z = x*(y*z)` | 正規化 | 高——bitblast爆発、構造証明もBVでは自明でない | 小（正規化用途ならsolver側で処理済みのことが多い） |
| `x + y = (x ^ y) + 2*(x & y)`（carry分解） | bitwise-arithmetic混合の構造分解 | 中——ビット単位帰納法が必要 | 形状依存 |

### 3.3 重要な設計洞察: 「除算を証明しない」アプローチ

probeが示す通り、除算が**定義的・仮説的位置**にある限りbv_decideは通る。すなわち:
- `result = (a*b)/10000 → ensures[result]`の形で、ensuresが除算の値に依存しない性質（符号・範囲の粗い性質ではなく同値性）なら証明可能な場合がある
- **lemma laneの第一歩は除算eliminationではなく「除算をopaqueに扱える契約形状の同定とrenderer対応」である可能性**——コスト0に近い

## 4. MumeiLean lemma整備設計（実施する場合の形）

- namespace: `MumeiLean.BitVec`（新設）。`MumeiLean.Quantifiers`等の既存patternに倣う
- 形態: 恒等式は`@[simp]`ではなく**named rewrite lemma**として——`bv_decide`前に`rw` chainで適用しbitblast対象を構造的に小さくする。tactic ladderは `bv_rewrite <lemmas>; bv_decide`の2段
- lemma hash versioning: catalogの`bitvector_obligation`クラスにlemma名を追加するだけで自動的にhashがversioningされる（stage 3の構造が既にこのためにある）
- 人力証明が必要なlemmaは`proof_body_override`/`manual_lemma_reason`の既存seamに載る

## 5. 実施価値の推奨判断: **条件付き実施——ただし段階0から**

根拠:
- 実契約の支配的パターン（overflow検出・定数除算）が現slice外であり、bridgeの実用価値はこれらへの対応に依存する——**価値は高い**
- ただし除算elimination lemmaは研究級で失敗リスク大。いきなりそこに投資すべきでない

推奨する段階的アプローチ:
1. **段階0（低コスト・最先）**: (a) 変数シフト対応——意味論一致が確認済みでslice拡張のみ（`x <<< n`形、overshift→0の一致をpin）。(b) 除算の「定義的位置」許容——除算がhypothesis binding `result = <expr with division>`にのみ現れ、ensures側の証明が除算推論を必要としない契約形状をrendererが許容。これでfp_mul型の一部がclose可能になる可能性。要probe検証
2. **段階1**: 除算逆元eliminationの**事前検証**——少数の具体的幅（8bit, 16bit）でbv_decideがelimination後の形状を証明できるかprobeし、64bit本証明の見通しを立ててから投資判断
3. **段階2**: magic-number除算lemma（需要がfp系に限定されるなら優先度低）

不実施とすべきもの: 汎用の結合律/分配律lemma整備——Z3もbv_decideも正規化で処理済みの形状が多く、投資対効果が薄い
