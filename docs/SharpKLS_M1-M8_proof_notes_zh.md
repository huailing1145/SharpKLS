# SharpKLS：M1–M8 证明整理

> 本项目把 Hermite 多项式的初等理论一路推进到高斯 Poincaré 不等式、
> 一般函数的 Poincaré 不等式与高阶谱隙。本文按 M1–M8 的顺序整理每个
> 里程碑的命题、证明思路和对应的 Lean 声明。Lean 代码是对应的最终
> 形式化；本机验证记录见文末。

## 0. 记号与约定

| 记号 | 含义 |
| --- | --- |
| `w(x)` | 高斯权 `e^{-x²/2}` |
| `Z` | `∫ w(x) dx = √(2π)` |
| `He_n` | `hermitePoly n`，概率论归一化 Hermite 多项式 |
| `μ` | 有限测度 `dμ = w(x) dx`（未归一化；总质量 `Z`） |
| `⟨f,g⟩` | `∫ f(x) g(x) w(x) dx` |
| `A(n,m)` | `⟨He_n, He_m⟩` |
| `H_n` | `hnormSq n = n! · Z` |
| `D` | 求导算子；符号层中 `D(p + q·g) = p' + (q' - X·q)·g`，`g = e^{-x²/2}` |

概率归一化（除以 `Z`）后，`μ/Z` 就是标准正态分布 `N(0,1)`；因此
`Var_{μ/Z}(f) = E_{μ/Z}[(f')²] ≤ 1 · E_{μ/Z}[(f')²]` 中的常数 1 是
标准高斯的 Poincaré 常数。

Lean 项目中的模块分工：

| 模块 | M1–M8 覆盖 |
| --- | --- |
| `SharpKLS/Base.lean` | M1、M2 的导数对、M5 的三项递推与正交性、M6.0–M6.2 |
| `SharpKLS/Elementary.lean` | M2a/M2b、M3、M4、M5b（本次整理时补入） |
| `SharpKLS/Spectral.lean` | M6.3–M6.5、M8 |
| `SharpKLS/General.lean` | M7 |

---

## M1　Hermite 多项式（概率论归一化）

**定义（`hermitePoly`）**

```lean
def hermitePoly : ℕ → Polynomial ℝ
  | 0     => 1
  | 1     => X
  | n + 2 => X * hermitePoly (n + 1) - C (n + 1 : ℝ) * hermitePoly n
```

也就是

```text
He_0 = 1,  He_1 = X,  He_{n+2} = X·He_{n+1} - (n+1)·He_n.
```

前几项：`He_0 = 1`，`He_1 = x`，`He_2 = x² - 1`，
`He_3 = x³ - 3x`，`He_4 = x⁴ - 6x² + 3`。

**说明**
- 这一层只有定义；首一性、次数、导数和正交性分别在 M6.0、M2、M5 中证明。
- 递推式本身在 Lean 中是定义展开，记录为 `hermitePoly_add_two`（`rfl`）。
- M6 的展开理论只需要“`He_n` 是首一的 `n` 次多项式”，不依赖
  Hermite 函数的解析性质，因此 M1 的多项式定义是整个路线图的基座。

---

## M2　基本恒等式

**目标**

```text
(M2.0)  He_{n+1}' = (n+1)·He_n
(M2a)   He_{n+1}  = X·He_n - He_n'
(M2b)   (D² - X·D) He_{n+1} = -(n+1)·He_{n+1}
```

其中 (M2b) 中的算子 `L = D² - X·D` 是（符号约定下的）Ornstein–Uhlenbeck
生成元。

### M2.0　导数对（`hermitePoly_derivative_pair`）

对一切 `n` 同时证明

```text
He_{n+1}' = (n+1)·He_n  ∧  He_{n+2}' = (n+2)·He_{n+1}.
```

**证明** 对 `n` 归纳。
- `n = 0`：`He_1' = 1 = 1·He_0`，`He_2' = (x²-1)' = 2x = 2·He_1`。
- 归纳步：第二式用定义式和乘积法则：
  `He_{n+3}' = (X·He_{n+2} - (n+2)·He_{n+1})'`
  再用归纳假设。Lean 中写成一对归纳 `hermitePoly_derivative_pair`。

### M2a　降阶关系（`hermitePoly_succ_eq`）

```text
He_{n+1} = X·He_n − He_n'.
```

**证明** 对 `n` 分情况。
- `n = 0`：`He_1 = X`，右边 `X·1 − 0 = X`。
- `n = m+1`：由定义
  `He_{m+2} = X·He_{m+1} − (m+1)·He_m`，
  再用 M2.0 的 `He_{m+1}' = (m+1)·He_m` 代入即可。

这条恒等式只在 M3/M4 中用来把 `He_n' − X·He_n` 化为 `−He_{n+1}`；
M5 以后的正交性/展开路线用的是 M2.0 和三项递推。

### M2b　OU 特征值方程（`hermitePoly_ou`）

```text
He_{n+1}'' − X·He_{n+1}' = -(n+1)·He_{n+1}.
```

**证明** 由 M2.0，`He_{n+1}' = (n+1)·He_n`。对 `He_n' = X·He_n − He_{n+1}`
（M2a 移项）再用一次求导与乘法即可：

```text
He_{n+1}'' − X·He_{n+1}'
  = (n+1)·He_n' − X·(n+1)·He_n
  = (n+1)·(He_n' − X·He_n)
  = -(n+1)·He_{n+1}.
```

Lean 证明直接使用 `hermitePoly_derivative_pair` 与 `derivative_C_mul`。

> 约定：`L = D² − X·D` 时 `L He_{n+1} = −(n+1)He_{n+1}`；等价地
> `(-L) He_{n+1} = (n+1)He_{n+1}`。在概率测度下 `-L` 正是 OU 生成元的
> 正值谱：特征值 `0,1,2,…`。

---

## M3　Hermite 函数的符号层

这一层**不引入实分析**。把 `g = e^{-X²/2}` 当作一个形式符号，元素

```text
p + q·g      （p, q ∈ ℝ[X]）
```

用多项式对 `(p, q)` 表示。规则 `g' = -X·g` 下的形式微分是

```text
D(p + q·g) = p' + (q' - X·q)·g,
```

Lean 中：

```lean
def hermiteDeriv (pq : ℝ[X] × ℝ[X]) := (derivative pq.1, derivative pq.2 - X * pq.2)
def hermiteX     (pq : ℝ[X] × ℝ[X]) := (X * pq.1, X * pq.2)
def hermiteC (a : ℝ)                := (C a, C a)
def hermiteFun (n : ℕ)               := (0, hermitePoly n)   -- ψ_n = He_n·g
```

**目标与证明**

```text
(M3a) D ψ_n = -ψ_{n+1}
(M3b) D² ψ_n = ψ_{n+2}
(M3c) (D² + X·D) ψ_n = -(n+1)·ψ_n
(M3d) (D + X) ψ_{n+1} = (n+1)·ψ_n
```

- **M3a**：`D(0, He_n) = (0, He_n' − X·He_n) = (0, −He_{n+1}) = −ψ_{n+1}`，
  最后一步是 M2a。Lean：`hermiteFun_deriv`。
- **M3b**：`D²ψ_n = D(−ψ_{n+1}) = −Dψ_{n+1} = ψ_{n+2}`，其中
  `D(−u) = −D u`（`hermiteDeriv_neg`）。Lean：`hermiteFun_deriv_sq`。
- **M3c**：由 M3b 和 M3a，
  `D²ψ_n + X Dψ_n = ψ_{n+2} − Xψ_{n+1}`；
  再用三项递推 `X He_{n+1} = He_{n+2} + (n+1)He_n`（M5a）即可。
  Lean：`hermiteFun_eigen`。
- **M3d**：`Dψ_{n+1} = −ψ_{n+2}`，而
  `Xψ_{n+1} = ψ_{n+2} + (n+1)ψ_n`（M5b），相加得 `(n+1)ψ_n`。
  Lean：`hermiteFun_lowering`。

符号层的作用是把“对 `He_n·e^{-x²/2}` 求导”的解析证明预演为纯多项式
恒等式；M4 再把同一套等式落实为实函数。

---

## M4　Hermite 函数（实函数层）

定义

```lean
def hermiteGaussian (x : ℝ) : ℝ := Real.exp (-(x^2) / 2)   -- 即 wfun
def hermiteFunR (n : ℕ) : ℝ → ℝ := fun x => (hermitePoly n).eval x * hermiteGaussian x
```

即 `ψ_n(x) = He_n(x)·e^{-x²/2}`。

**目标**

```text
(M4a) ψ_n' = -ψ_{n+1}
(M4b) ψ_n'' + x·ψ_n' = -(n+1)·ψ_n
```

**证明**

先算两个导数：
- `g(x) = e^{-x²/2}` 满足 `g'(x) = -x·g(x)`（`hermiteGaussian_hasDerivAt`，
  直接来自 Base 的 `hasDerivAt_wfun`）；
- 多项式求值：`(p.eval)' = (derivative p).eval`
  （`hermitePoly_eval_hasDerivAt`，即 `Polynomial.hasDerivAt`）。

**M4a** 由乘积法则，

```text
ψ_n'(x) = (He_n'(x) - x·He_n(x))·g(x) = -He_{n+1}(x)·g(x) = -ψ_{n+1}(x),
```

其中用了 M2a 的逐点版本。
Lean：`hermiteFunR_hasDerivAt`、`hermiteFunR_deriv'`。

**M4b** 再求导一次，利用 M4a：

```text
ψ_n''(x) = -ψ_{n+1}'(x) = ψ_{n+2}(x).
```

于是

```text
ψ_n'' + x·ψ_n' = ψ_{n+2} - x·ψ_{n+1}
               = -(n+1)·ψ_n,
```

最后一步是 M5b 的逐点形式 `x·ψ_{n+1} = ψ_{n+2} + (n+1)·ψ_n`。
Lean：`hermiteFunR_deriv_deriv`、`hermiteFunR_ou`。

> 注意：M3 与 M4 是同一定理的两个层；M3 用 `ℝ[X] ⊕ ℝ[X]·g` 做纯代数
> 演算，M4 用 `HasDerivAt` 把同一计算解释成实函数导数。整理后的工程
> 把 M3/M4 放入 `SharpKLS/Elementary.lean`，不再散落在各个历史文件里。

---

## M5　正交性

**目标** 对一切 `n,m`，

```text
A(n,m) = ∫ He_n(x)·He_m(x)·e^{-x²/2} dx
       = δ_{n,m} · n! · √(2π).
```

**子步骤**

- **M5a**（三项递推，`hermitePoly_threeTerm`）：
  `X·He_{n+1} = He_{n+2} + (n+1)·He_n`，由定义移项直接得到。
- **M5b**（函数层，`hermiteFunR_threeTerm`）：
  `x·ψ_{n+1}(x) = ψ_{n+2}(x) + (n+1)·ψ_n(x)`，由 M5a 逐点取值得。
- **M5c**（正交性，`hermitePoly_orthogonal`）：完整证明如下。

### 5.1 分部积分恒等式

对任意实系数多项式 `p`，

```text
(IBP)    ∫ p'(x)·w(x) dx = ∫ x·p(x)·w(x) dx.
```

**证明** 令 `F = p·w`。由 M2 的 `w' = -x·w` 和乘积法则，

```text
F'(x) = (p'(x) - x·p(x))·w(x).
```

`p(x)w(x) → 0`（`|x| → ∞`）且 `F'` 可积；对全实轴用微积分基本定理
得 `∫ F' = 0`，于是 ∫p'w = ∫xpw。Lean：`integral_deriv_wfun`。

### 5.2 关键递推

对 `m ≥ 1`，

```text
(REC)    (n+1)·A(n,m) = A(n+1,m+1).
```

**证明** 在 (IBP) 中取 `p = He_{n+1}·He_m`。

左边：

```text
∫ (He_{n+1}He_m)'·w
  = ∫ (He_{n+1}'He_m + He_{n+1}He_m')·w
  = (n+1)·A(n,m) + m·A(n+1,m-1).
```

右边：

```text
∫ x·He_{n+1}He_m·w
  = ∫ He_{n+1}·(x·He_m)·w
  = A(n+1,m+1) + m·A(n+1,m-1),
```

这里用了 `x·He_m = He_{m+1} + m·He_{m-1}`（M5a）。
两边相消 `m·A(n+1,m-1)`，即得 (REC)。
Lean：`ipair_rec'`（由 `ipair_rec_L`、`ipair_rec_R` 与 IBP 拼成）。

### 5.3 第一列与第一行

- `A(0,0) = ∫ w = √(2π) = Z`（高斯积分）。
- `A(1,0) = ∫ x·w = 0`（奇函数）。
- 对 `n ≥ 0`，在 IBP 中取 `p = He_{n+1}`：

  ```text
  (n+1)·A(n,0) = ∫ He_{n+1}'·w
               = ∫ x·He_{n+1}·w
               = A(n+2,0) + (n+1)·A(n,0).
  ```

  故 `A(n+2,0) = 0`。结合 `A(1,0) = 0` 得

  ```text
  A(k,0) = 0  (k ≥ 1)，   A(0,m) = 0  (m ≥ 1)（对称性）。
  ```

### 5.4 对角项

先算 `A(1,1) = ∫ x²w`。由 `x·He_1 = He_2 + He_0`，

```text
A(1,1) = A(2,0) + A(0,0) = A(0,0) = Z.
```

在 (REC) 中取 `(n,m) = (k,k)`（`k ≥ 1`）得
`(k+1)A(k,k) = A(k+1,k+1)`，归纳得

```text
A(n,n) = n!·Z.
```

### 5.5 非对角项

先证明 `n < m ⟹ A(n,m) = 0`。对 `m` 归纳：

- `m = 1` 时只有 `n = 0`，由 5.3 得 `A(0,1) = 0`。
- 设结论对小于 `m+1` 的指标成立，考虑 `n < m+1`：
  - `n = 0`：由 5.3 得 `A(0,m+1) = 0`。
  - `n = n' + 1`（`n' < m`）：在 (REC) 中取
    `(n', m)`（注意 `m ≥ 1`），
    `A(n'+1,m+1) = (n'+1)·A(n',m) = 0`。

  归纳完成。`n > m` 时用对称性 `A(n,m) = A(m,n)`（被积函数乘法交换）。

于是

```text
A(n,m) = if n = m then n!·√(2π) else 0,
```

这正是 Lean 定理 `hermitePoly_orthogonal`（用 `Real.pi` 而不是
隐式变量 `π`）。归一化后 `φ_n = He_n / √(n!·Z)` 是 `L²(μ)` 中的标准
正交系；M7 将证明它还是完备的。

---

## M6　高斯多项式 Poincaré 不等式

设

```text
p = Σ_{j=0}^{d} a_j·He_j        （M6.1，有限 Hermite 展开）
H_j = j!·Z = ∥He_j∥².
```

由 M5 的正交性，得到三条接下来反复使用的恒等式：

```text
(6.E1)  ∥p∥²      = ∫ p² w       = Σ_{j=0}^{d} a_j²·H_j
(6.E2)  ∫ p w     = a_0·Z
(6.E3)  ∥p'∥²     = ∫ (p')² w     = Σ_{j=0}^{d-1} (a_{j+1}(j+1))²·H_j
                                  = Σ_{m=1}^{d} m·a_m²·H_m
```

其中 (6.E3) 用 `He_{j+1}' = (j+1)He_j`（M2.0）和
`H_{m} = m·H_{m-1}`。

因此**方差**

```text
(6.E4)  Var(p) := ∥p∥² - (∫p w)²/Z = Σ_{m=1}^{d} a_m²·H_m,
```

以及

```text
(6.E5)  ∥p'∥² - Var(p) = Σ_{m=1}^{d} (m-1)·a_m²·H_m.
```

(6.E5) 是 M6.3、M6.4、M6.5 共同的“谱分解”核心：每一项 `m-1` 都是非负的，
`m=1` 的项为零，`m≥2` 的项严格为正。

### M6.0　首一性与次数（`hermitePoly_monic_deg`）

```text
He_n 首一，且 deg(He_n) = n.
```

**证明** 对 `n` 同时归纳相邻两项。若 `He_{n+1}` 首一、次数 `n+1`，
则 `X·He_{n+1}` 首一、次数 `n+2`；而 `(n+1)·He_n` 的次数为 `n`，
小于 `n+2`，所以

```text
He_{n+2} = X·He_{n+1} - (n+1)·He_n
```

的首项不变、次数为 `n+2`。Lean 中写成
`hermitePoly_monic_deg_pair` 并用它得到 `hermitePoly_monic_deg`。

### M6.1　展开存在性（`exists_hermite_expansion`）

**命题** 若 `p` 是次数不超过 `d` 的实系数多项式，则存在实数
`a_0,…,a_d`，使

```text
p = Σ_{j=0}^{d} a_j·He_j.
```

**证明** 对 `d` 归纳。
- `d = 0`：`p` 是常数，取 `a_0 = p`。
- `d+1`：记 `c` 为 `p` 中 `x^{d+1}` 的系数（即 `p.coeff (d+1)`）。
  由于 `He_{d+1}` 是首一的 `d+1` 次多项式，`q = p − c·He_{d+1}`
  的次数不超过 `d`。对 `q` 用归纳假设得到系数 `b_j`，
  再取 `a_{d+1} = c`，其余 `a_j = b_j`。

Lean 中“消去最高次”这一步是 `hermite_remove_top`，归纳在
`exists_hermite_expansion` 中完成。

### M6.2　展开唯一性（`hermite_expansion_inj`）

**命题** 若两个长度 `N` 的 Hermite 展开相等，

```text
Σ_{j<N} a_j·He_j = Σ_{j<N} b_j·He_j,
```

则对一切 `j < N` 有 `a_j = b_j`。

**证明** 对 `N` 归纳。设首一性已用 M6.0 证明。关键观察：在
`Σ_{j≤k} c_j·He_j` 中，`x^k` 的系数恰好是 `c_k`（因为 `He_k` 首一、
其余 `He_j`（`j<k`）次数小于 `k`）。比较两边 `x^{N-1}` 的系数得
`a_{N-1} = b_{N-1}`；消去这一项后用归纳假设。Lean 为此准备了
`hermite_sum_top_coeff` 和 `hermite_expansion_inj`。

M6.1+M6.2 合并得到

```lean
existUnique_hermite_expansion :
  ∃! a, (∀ n, d < n → a n = 0) ∧ p = ∑ n ∈ range (d+1), C (a n) * hermitePoly n
```

（`existsUnique_hermite_expansion`，要求 `p.natDegree ≤ d`）。

### M6.3　高斯 Poincaré 不等式（`gaussian_poincare_poly`）

**命题** 对任意实多项式 `p`，

```text
∫ p² w - (∫ p w)² / Z  ≤  ∫ (p')² w.
```

**证明** 把 `p` 作有限 Hermite 展开，用 (6.E4) 与 (6.E3)：

```text
Var(p) = Σ_{m=1}^{d} a_m²H_m
       ≤ Σ_{m=1}^{d} m·a_m²H_m
       = ∫ (p')² w,
```

因为 `m ≥ 1` 且 `a_m²H_m ≥ 0`。∎

等价地，在概率测度 `μ/Z` 下就是

```text
Var_{N(0,1)}(p) ≤ E_{N(0,1)}[(p'(X))²].
```

### M6.4　等号条件（`gaussian_poincare_poly_eq_iff`）

**命题**

```text
∫ p² w - (∫ p w)²/Z = ∫ (p')² w   ⟺   deg p ≤ 1.
```

**证明** 由 (6.E5)，

```text
∫ (p')²w - Var(p) = Σ_{m=1}^{d} (m-1)·a_m²·H_m.
```

每一项都非负，故等式成立当且仅当对所有 `m ≥ 2` 有
`a_m²·H_m = 0`。由 `H_m > 0` 得 `a_m = 0`（`m ≥ 2`），于是
`p = a_0 + a_1·He_1 = a_0 + a_1·x`，即 `deg p ≤ 1`。
反过来，若 `deg p ≤ 1`，则展开中 `m ≥ 2` 的系数全为零，
(6.E5) 右边为零，等式成立。∎

> 等号情形正是仿射函数（常数与线性函数）；这与 OU 算子在
> `He_0, He_1` 上的特征值 0、1 以及 Poincaré 常数的“第一个非零
> 特征值为 1”一致。

### M6.5　定量稳定性（`gaussian_poincare_stability`）

记 `affineProjection p = gaussMean p + gaussLinearCoeff p · X`，其中

```text
gaussMean p        = (∫ p w)/Z
gaussLinearCoeff p = (∫ p·x·w)/Z.
```

**命题**

```text
∫ (p - affineProjection p)² w  ≤  ∥p'∥² - Var(p).
```

**证明** 由 M6.2 的唯一性、正交性和 (6.E2)，
`gaussMean p = a_0`，`gaussLinearCoeff p = a_1`。因此

```text
p - affineProjection p = Σ_{m=2}^{d} a_m·He_m,
```

两边平方积分得

```text
∫ (p - affineProjection p)² w = Σ_{m=2}^{d} a_m²·H_m.
```

另一方面由 (6.E5)，

```text
∥p'∥² - Var(p) = Σ_{m=2}^{d} (m-1)·a_m²·H_m.
```

对每个 `m ≥ 2` 有 `1 ≤ m-1`，而 `a_m²H_m ≥ 0`，逐项比较即得结论。∎

这条定量稳定性说明：Poincaré 亏格
`∥p'∥² - Var(p)` 控制着 `p` 到仿射空间（`span{1,x}`）的 `L²` 距离；
两者在二次多项式上同阶，因而估计是尖锐的。

---

## M7　一般高斯函数

M6 只处理多项式；M7 把同一个不等式推广到 `L²(μ)` 中的一般函数。
核心工作是把 Hermite 正交系升级为**完备正交基**。

### 7.1 测度与 L² 空间

```lean
def μw := volume.withDensity (fun x => ENNReal.ofReal (wfun x))
```

`μw` 是有限测度，`∫ f ∂μw = ∫ f(x)w(x)dx`（`integral_wrt_wfun`），
总质量 `Z`。Hermite 多项式属于 `L²(μw)`：

```lean
def hermiteLp  (n) := (memLp_hermitePoly n).toLp (fun x => (hermitePoly n).eval x)
def hermiteBasisVec (n) := (√(hnormSq n))⁻¹ • hermiteLp n
```

并且 `⟪hermiteLp n, hermiteLp m⟫ = δ_{nm}·H_n`
（`inner_hermiteLp`）；归一化后 `hermiteBasisVec` 正交归一
（`hermiteBasisVec_orthonormal`）。

### 7.2 完备性（`eq_zero_of_forall_inner_hermiteLp_eq_zero`）

**命题** 若 `x ∈ L²(μ)` 满足 `⟨He_n, x⟩ = 0` 对所有 `n` 成立，则 `x = 0`。

**证明分三层。**

**(1) 到所有多项式。** 对任意实系数多项式 `p`，用 M6.1 展开
`p = Σ a_j He_j`，于是

```text
∫ p·x dμ = Σ a_j⟨He_j,x⟩ = 0.
```

复系数多项式也成立（实部、虚部分别或逐系数处理）。
Lean：`integral_poly_mul_lp_eq_zero`、`integral_pow_mul_lp_eq_zero`、
`integral_complex_poly_mul_lp_eq_zero`。

**(2) 到指数函数。** 对固定 `t ∈ ℝ`，考虑 Taylor 多项式

```text
T_N(t,y) = Σ_{k<N} (i t y)^k/k!  →  e^{i t y}.
```

由 `x ∈ L²(μ)` 与高斯矩估计，`|x(y)|·e^{|t||y|} ∈ L¹(μ)`
（`integrable_exp_abs_muw`、`memLp_exp_abs_muw`）；用控制收敛定理，

```text
∫ e^{ity} x(y) dμ = lim_N ∫ T_N(t,y) x(y) dμ = 0.
```

Lean：`gaussian_fourier_integral_eq_zero`。

**(3) 用特征函数唯一性。** 分解
`x_+ = max(x,0)`、`x_- = max(-x,0)`（在 `L² = L¹` 的意义下，
因为测度有限）。定义有限正测度

```text
ν_+ = x_+·dμ,   ν_- = x_-·dμ.
```

由 (2)，对每个 `t` 都有
`∫ e^{ity}dν_+ = ∫ e^{ity}dν_-`，即 `charFun ν_+ = charFun ν_-`。
`Measure.ext_of_charFun` 给出 `ν_+ = ν_-`；再由带密度的正测度
在 `σ`-有限性下的唯一性，`x_+ = x_-` `μ`-几乎处处。因此
`x = x_+ - x_- = 0` a.e.，即在 `L²(μ)` 中 `x = 0`。

由此，`hermiteBasisVec` 的正交补为零：

```lean
hermiteBasisVec_orthogonal_eq_bot :
  (Submodule.span ℝ (Set.range hermiteBasisVec))ᗮ = ⊥
```

于是得到 Hilbert 基（`hermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 μw)`）：

```text
{He_n/√H_n : n = 0,1,2,…} 是 L²(μ) 的一组完备正交基。
```

> “Fourier/特征函数唯一性”在这里的作用是：指数函数是特征函数
> `t ↦ ∫e^{ity}·x(y)dμ` 的核；从“对所有 `t` 积分为零”推出
> `x_+` 与 `x_-` 对应的测度有相同特征函数，从而两测度相同。
> 特征函数唯一性是 M7 完备性证明的分析心脏。

### 7.3 Parseval 与方差

对任意 `x ∈ L²(μ)`：

```text
(7.P)  ∫ x² dμ = Σ_{n=0}^∞ ⟨He_n,x⟩²/H_n
```

（`parseval_hermite`）。因为 `He_0 = 1`，`⟨He_0,x⟩ = ∫ x dμ`，
`H_0 = Z`，去掉 `n = 0` 项即得

```text
(7.V)  Var_μ(x) := ∫x²dμ - (∫x dμ)²/Z = Σ_{n=0}^∞ ⟨He_{n+1},x⟩²/H_{n+1}.
```

Lean：`mean_eq_inner_hermiteLp_zero`、`variance_parseval_hermite`。

### 7.4 谱形式的 Poincaré 不等式（`poincare_l2_spectral`）

**命题** 若 `x,y ∈ L²(μ)` 的 Hermite 系数满足移位关系

```text
∀n,  ⟨He_n,y⟩ = ⟨He_{n+1},x⟩,
```

则

```text
Var_μ(x) ≤ ∥y∥²_{L²(μ)}.
```

**证明** 由 (7.V)，

```text
Var_μ(x) = Σ_n ⟨He_{n+1},x⟩²/H_{n+1}
         = Σ_n ⟨He_n,y⟩²/H_{n+1}.
```

因为 `H_{n+1} = (n+1)H_n ≥ H_n` 且 `H_n > 0`，逐项有
`⟨He_n,y⟩²/H_{n+1} ≤ ⟨He_n,y⟩²/H_n`；对 `n` 求和并用 Parseval（对 `y`）得

```text
Var_μ(x) ≤ Σ_n ⟨He_n,y⟩²/H_n = ∥y∥².
```

### 7.5 一般函数的 Poincaré 不等式（`gaussian_poincare_general`）

**命题** 设 `f, f' ∈ L²(μ)`，并假设分部积分关系

```text
(IBP_f)  ∀n,  ∫ f'(x)·He_n(x) dμ = ∫ f(x)·He_{n+1}(x) dμ.
```

则

```text
Var_μ(f) ≤ ∫ (f')² dμ.
```

**证明** 令 `x` 为 `f` 在 `L²(μ)` 中的类、`y` 为 `f'` 在 `L²(μ)` 中的类。
(IBP_f) 正好是 7.4 中所需的移位关系 `⟨He_n,y⟩ = ⟨He_{n+1},x⟩`，
直接应用 `poincare_l2_spectral` 即可。∎

为什么这里把 (IBP_f) 作为假设？因为 Lean 里的 `deriv f` 只对
“几乎处处有导数的函数”定义；要把分部积分从多项式推到一般 `L²`
函数，需要分布导数/弱导数的语言，这超出了本工程的范围。下一条给出
一个足够实用、可在经典光滑函数上验证 (IBP_f) 的条件。

### 7.6 光滑版本（`gaussian_poincare_general_smooth`）

**命题** 设 `f` 处处可导（`HasDerivAt f (deriv f x) x`）、
`f, f' ∈ L²(μ)`，且对所有 `n` 边界项在两端趋于零：

```text
f(x)·He_n(x)·w(x) → 0   （x → +∞ 与 x → -∞）。
```

则

```text
Var_μ(f) ≤ ∫ (f')² dμ.
```

**证明** 由 M2a，`He_n' - x·He_n = -He_{n+1}`。令
`F_n(x) = f(x)·He_n(x)·w(x)`，则

```text
F_n'(x) = (f'(x)·He_n(x) - f(x)·He_{n+1}(x))·w(x).
```

对 `F_n` 在 `(-∞,+∞)` 上用微积分基本定理，边界项为零，得

```text
∫ f'·He_n·w = ∫ f·He_{n+1}·w,
```

即 (IBP_f)。再用 7.5 的一般定理即可。
Lean：`integral_deriv_mul_hermite_eq` 给出分部积分关系，
`gaussian_poincare_general_smooth` 拼接完成整体证明。

### 7.7 M7 小结

- 正交性（M5）→ 完备性（本节 7.2）→ Parseval（7.3）→
  谱 Poincaré（7.4）→ 一般 Poincaré（7.5，带 IBP 假设）→
  光滑 Poincaré（7.6，用边界消失验证 IBP）。
- 证明“完备性”时用到特征函数唯一性；证明“光滑版”时用到了
  M2a 与一次分部积分。
- 本工程中完整验证到的主定理：
  `hermiteHilbertBasis`、`parseval_hermite`、`poincare_l2_spectral`、
  `gaussian_poincare_general`、`gaussian_poincare_general_smooth`。

---

## M8　高阶谱隙

**命题（`gaussian_higher_spectral_gap`）** 设 `k ≥ 1`，`p` 为实多项式。
若 `p` 与所有次数小于 `k` 的 Hermite 多项式正交，

```text
∀n < k,  ∫ p(x)·He_n(x)·w(x) dx = 0,
```

则

```text
k·∫ p² w  ≤  ∫ (p')² w.
```

**证明** 设 `p = Σ_{j=0}^{d} a_j He_j`（M6.1）。
取 `n < k`，由正交性

```text
0 = ∫ p·He_n·w = a_n·H_n,
```

而 `H_n > 0`（M5c 与 `hnormSq_pos`），所以 `a_n = 0`。
于是展开中只可能保留 `m ≥ k` 的项。由 (6.E3) 和 (6.E4)，

```text
∫ (p')² w = Σ_{m=1}^{d} m·a_m²H_m
          = Σ_{m=k}^{d} m·a_m²H_m
          ≥ Σ_{m=k}^{d} k·a_m²H_m
          = k·∫ p² w.
```

（`m ≥ k` 且 `a_m² H_m ≥ 0`。）∎

**解读** OU 算子（的负值）在 `He_m` 上的特征值为 `m`；与低阶
`0,1,…,k-1` 正交的函数只含 `m ≥ k` 的谱成分，因此其 Rayleigh 商
（能量/方差）至少是 `k`。M8 是 M6.3 的“高阶、无均值的版本”。

> 本工程的 Lean 定理 `gaussian_higher_spectral_gap` 陈述的对象是
> **多项式**。把同样的结论推广到所有 `L²(μ)` 函数，需要 M7 的正交基
> 完备性与谱展开（或先用多项式逼近），这将是一个自然的后续里程碑；
> 当前文件并未声称这一推广。

---

## 附录 A　Lean 声明索引

| 里程碑 | 内容 | 主要 Lean 声明 | 文件 |
| --- | --- | --- | --- |
| M1 | Hermite 多项式定义 | `hermitePoly`, `hermitePoly_add_two` | `Base.lean` |
| M2 | 导数对 | `hermitePoly_derivative_pair` | `Base.lean` |
| M2a | `He_{n+1}=XHe_n−He_n'` | `hermitePoly_succ_eq` | `Elementary.lean` |
| M2b | OU 特征值方程 | `hermitePoly_ou` | `Elementary.lean` |
| M3a–d | 符号 Hermite 函数 | `hermiteFun_deriv`, `hermiteFun_deriv_sq`, `hermiteFun_eigen`, `hermiteFun_lowering` | `Elementary.lean` |
| M4a | `ψ_n'=-ψ_{n+1}` | `hermiteFunR_hasDerivAt`, `hermiteFunR_deriv'` | `Elementary.lean` |
| M4b | `ψ_n''+xψ_n'=−(n+1)ψ_n` | `hermiteFunR_deriv_deriv`, `hermiteFunR_ou` | `Elementary.lean` |
| M5a | 多项式三项递推 | `hermitePoly_threeTerm` | `Base.lean` |
| M5b | 函数三项递推 | `hermiteFunR_threeTerm` | `Elementary.lean` |
| M5c | Hermite 正交性 | `hermitePoly_orthogonal` | `Base.lean` |
| M6.0 | 首一性与次数 | `hermitePoly_monic_deg` | `Base.lean` |
| M6.1 | 展开存在性 | `exists_hermite_expansion` | `Base.lean` |
| M6.2 | 展开唯一性 | `hermite_expansion_inj`, `existsUnique_hermite_expansion` | `Base.lean` |
| M6.3 | 高斯多项式 Poincaré | `gaussian_poincare_poly` | `Spectral.lean` |
| M6.4 | 等号条件 | `gaussian_poincare_poly_eq_iff` | `Spectral.lean` |
| M6.5 | 定量稳定性 | `gaussian_poincare_stability` | `Spectral.lean` |
| M7 | L² 完备性、正交基、Parseval | `hermiteBasisVec_orthonormal`, `hermiteBasisVec_orthogonal_eq_bot`, `hermiteHilbertBasis`, `parseval_hermite` | `General.lean` |
| M7 | 谱形式与一般 Poincaré | `poincare_l2_spectral`, `gaussian_poincare_general`, `gaussian_poincare_general_smooth` | `General.lean` |
| M8 | 高阶谱隙 | `gaussian_higher_spectral_gap` | `Spectral.lean` |

完整公理检查见根目录的 `Check.lean`（`#print axioms` 清单）。

## 附录 B　验证记录

- 验证环境：Lean `4.37.1`（x86_64-windows），Mathlib `v4.37.1`。
- 完整构建通过：`Build completed successfully (18455 jobs).`
  复现命令：`lake exe cache get`，然后 `lake build`。
- M3、M4 的证明最初是独立文件（`M3-hermite-fun.lean`、`M4-hermite-funR.lean`）；
  本次已统一补入 `SharpKLS/Elementary.lean` 并重新验证。
- `Check.lean` 中 29 条主要声明均只依赖标准公理
  `propext`、`Classical.choice`、`Quot.sound`，不含 `sorryAx`。

## 附录 C　整理时做的改动

1. 新增 `SharpKLS/Elementary.lean`：将原先散落在独立文件里的
   M2a/M2b、M3、M4、M5b 证明整理进统一模块，全部复用 Base 中的
   `hermitePoly`、`wfun` 和 M5a。
2. 新增根目录的 `Check.lean`：集中列出 M1–M8 主定理的
   `#print axioms` 检查。
3. 本文档：按里程碑给出命题、证明、Lean 声明与验证状态。
4. 保留 `Base.lean`、`Spectral.lean`、`General.lean` 的原有证明与
   模块边界，不做会危及已验证证明的重构。
