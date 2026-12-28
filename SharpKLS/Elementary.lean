import SharpKLS.Base

noncomputable section
open Polynomial Filter Set
open scoped Topology
set_option maxHeartbeats 800000

/-! ## M2a/M2b：相邻 Hermite 多项式的低阶恒等式 -/

/-- `He_{n+1} = X · He_n - He_n'`。 -/
lemma hermitePoly_succ_eq (n : ℕ) :
    hermitePoly (n + 1) = X * hermitePoly n - derivative (hermitePoly n) := by
  cases n with
  | zero => simp [hermitePoly]
  | succ n =>
      rw [(hermitePoly_derivative_pair n).1]
      exact hermitePoly_add_two n

/-- `He_{n+1}'' - X · He_{n+1}' = -(n+1) · He_{n+1}`。 -/
lemma hermitePoly_ou (n : ℕ) :
    derivative (derivative (hermitePoly (n + 1)))
        - X * derivative (hermitePoly (n + 1))
      = - C ((n : ℝ) + 1) * hermitePoly (n + 1) := by
  have hd : derivative (hermitePoly (n + 1)) = C ((n : ℝ) + 1) * hermitePoly n :=
    (hermitePoly_derivative_pair n).1
  have hd2 : derivative (derivative (hermitePoly (n + 1)))
      = C ((n : ℝ) + 1) * derivative (hermitePoly n) := by
    rw [hd, derivative_C_mul]
  have hstep : derivative (hermitePoly n) - X * hermitePoly n
      = - hermitePoly (n + 1) := by
    rw [hermitePoly_succ_eq n]
    ring
  rw [hd2, hd]
  rw [show C ((n : ℝ) + 1) * derivative (hermitePoly n)
        - X * (C ((n : ℝ) + 1) * hermitePoly n)
      = C ((n : ℝ) + 1) * (derivative (hermitePoly n) - X * hermitePoly n) by ring]
  rw [hstep]
  ring

/-! ## M3：符号 Hermite 函数层 -/

/-- 符号层中的微分 `D(p + q·g) = p' + (q' - Xq)·g`。 -/
def hermiteDeriv (pq : Polynomial ℝ × Polynomial ℝ) : Polynomial ℝ × Polynomial ℝ :=
  (derivative pq.1, derivative pq.2 - X * pq.2)

/-- 符号层中乘以 `X`。 -/
def hermiteX (pq : Polynomial ℝ × Polynomial ℝ) : Polynomial ℝ × Polynomial ℝ :=
  (X * pq.1, X * pq.2)

/-- 符号层中的常数。 -/
def hermiteC (a : ℝ) : Polynomial ℝ × Polynomial ℝ :=
  (C a, C a)

/-- `ψ_n = He_n · g`，用多项式对 `(0, He_n)` 表示。 -/
def hermiteFun (n : ℕ) : Polynomial ℝ × Polynomial ℝ :=
  (0, hermitePoly n)

lemma hermiteDeriv_neg (pq : Polynomial ℝ × Polynomial ℝ) :
    hermiteDeriv (-pq) = -hermiteDeriv pq := by
  rcases pq with ⟨p, q⟩
  simp [hermiteDeriv]
  ring

/-- M3a：`D ψ_n = -ψ_{n+1}`。 -/
lemma hermiteFun_deriv (n : ℕ) :
    hermiteDeriv (hermiteFun n) = - hermiteFun (n + 1) := by
  have h : derivative (hermitePoly n) - X * hermitePoly n
      = - hermitePoly (n + 1) := by
    rw [hermitePoly_succ_eq n]
    ring
  ext <;> simp [hermiteDeriv, hermiteFun, h]

/-- M3b：`D² ψ_n = ψ_{n+2}`。 -/
lemma hermiteFun_deriv_sq (n : ℕ) :
    hermiteDeriv (hermiteDeriv (hermiteFun n)) = hermiteFun (n + 2) := by
  calc
    hermiteDeriv (hermiteDeriv (hermiteFun n))
        = hermiteDeriv (- hermiteFun (n + 1)) := by rw [hermiteFun_deriv]
    _ = - hermiteDeriv (hermiteFun (n + 1)) := hermiteDeriv_neg _
    _ = - (- hermiteFun (n + 2)) := by rw [hermiteFun_deriv]
    _ = hermiteFun (n + 2) := by simp

lemma C_one_add_natCast (n : ℕ) :
    C (1 + (n : ℝ)) = (1 : Polynomial ℝ) + (n : Polynomial ℝ) := by
  rw [show 1 + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Polynomial.C_eq_natCast]
  push_cast
  ring

lemma C_add_one_natCast (n : ℕ) :
    C ((n : ℝ) + 1) = (n : Polynomial ℝ) + 1 := by
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Polynomial.C_eq_natCast]
  push_cast
  ring

/-- M3c：`(D² + X·D) ψ_n = -(n+1)·ψ_n`。 -/
lemma hermiteFun_eigen (n : ℕ) :
    hermiteDeriv (hermiteDeriv (hermiteFun n))
        + hermiteX (hermiteDeriv (hermiteFun n))
      = - (hermiteC ((n : ℝ) + 1) * hermiteFun n) := by
  rw [hermiteFun_deriv_sq, hermiteFun_deriv]
  apply Prod.ext
  · simp [hermiteX, hermiteFun, hermiteC]
  · simp [hermiteX, hermiteFun, hermiteC]
    rw [hermitePoly_threeTerm n]
    rw [C_add_one_natCast n]
    ring

/-- M3d：`(D + X) ψ_{n+1} = (n+1)·ψ_n`。 -/
lemma hermiteFun_lowering (n : ℕ) :
    hermiteDeriv (hermiteFun (n + 1)) + hermiteX (hermiteFun (n + 1))
      = hermiteC ((n : ℝ) + 1) * hermiteFun n := by
  rw [hermiteFun_deriv]
  apply Prod.ext
  · simp [hermiteX, hermiteFun, hermiteC]
  · simp [hermiteX, hermiteFun, hermiteC]
    rw [hermitePoly_threeTerm n]
    rw [C_add_one_natCast n]
    ring

/-! ## M4：实函数层的 Hermite 函数 -/

/-- 高斯因子 `g(x) = e^{-x²/2}`。 -/
def hermiteGaussian (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2)

lemma hermiteGaussian_eq_wfun : hermiteGaussian = wfun := rfl

/-- 实函数 `ψ_n = He_n · g`。 -/
def hermiteFunR (n : ℕ) : ℝ → ℝ :=
  fun x => (hermitePoly n).eval x * hermiteGaussian x

lemma hermiteGaussian_hasDerivAt (x : ℝ) :
    HasDerivAt hermiteGaussian (-x * hermiteGaussian x) x := by
  rw [hermiteGaussian_eq_wfun]
  exact hasDerivAt_wfun x

lemma hermitePoly_eval_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => p.eval y) ((derivative p).eval x) x :=
  Polynomial.hasDerivAt p x

lemma eval_derivative_sub_X_mul (n : ℕ) (x : ℝ) :
    (derivative (hermitePoly n)).eval x - x * (hermitePoly n).eval x
      = - (hermitePoly (n + 1)).eval x := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) (hermitePoly_succ_eq n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h
  linarith

/-- M4a：`ψ_n' = -ψ_{n+1}`。 -/
lemma hermiteFunR_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunR n) (-(hermiteFunR (n + 1) x)) x := by
  unfold hermiteFunR
  have hp : HasDerivAt (fun y : ℝ => (hermitePoly n).eval y)
      ((derivative (hermitePoly n)).eval x) x :=
    hermitePoly_eval_hasDerivAt (hermitePoly n) x
  have hg : HasDerivAt hermiteGaussian (-x * hermiteGaussian x) x :=
    hermiteGaussian_hasDerivAt x
  have h := hp.mul hg
  have hpt := eval_derivative_sub_X_mul n x
  convert h using 1
  symm
  calc
    (derivative (hermitePoly n)).eval x * hermiteGaussian x
        + (hermitePoly n).eval x * (-x * hermiteGaussian x)
        = ((derivative (hermitePoly n)).eval x - x * (hermitePoly n).eval x)
            * hermiteGaussian x := by ring
    _ = - (hermitePoly (n + 1)).eval x * hermiteGaussian x := by rw [hpt]
    _ = -((hermitePoly (n + 1)).eval x * hermiteGaussian x) := by ring

lemma hermiteFunR_deriv' (n : ℕ) :
    deriv (hermiteFunR n) = - hermiteFunR (n + 1) := by
  funext x
  exact (hermiteFunR_hasDerivAt n x).deriv

lemma hermiteFunR_deriv_deriv (n : ℕ) :
    deriv (deriv (hermiteFunR n)) = hermiteFunR (n + 2) := by
  rw [hermiteFunR_deriv']
  funext x
  have h := (hermiteFunR_hasDerivAt (n + 1) x).neg
  simpa using h.deriv

/-- M4b：`ψ_n'' + x·ψ_n' = -(n+1)·ψ_n`。 -/
lemma hermiteFunR_ou (n : ℕ) :
    (fun x : ℝ => deriv (deriv (hermiteFunR n)) x + x * deriv (hermiteFunR n) x)
      = fun x : ℝ => -((n : ℝ) + 1) * hermiteFunR n x := by
  funext x
  rw [show deriv (deriv (hermiteFunR n)) x = hermiteFunR (n + 2) x by
    rw [hermiteFunR_deriv_deriv]]
  rw [show deriv (hermiteFunR n) x = -hermiteFunR (n + 1) x by
    rw [hermiteFunR_deriv']
    rfl]
  have hx : x * (hermitePoly (n + 1)).eval x
      = (hermitePoly (n + 2)).eval x + ((n : ℝ) + 1) * (hermitePoly n).eval x := by
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) (hermitePoly_threeTerm n)
    simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C] using h
  have hpoly : (hermitePoly (n + 2)).eval x - x * (hermitePoly (n + 1)).eval x
      = -((n : ℝ) + 1) * (hermitePoly n).eval x := by
    linarith
  simp only [hermiteFunR, mul_neg]
  calc
    (hermitePoly (n + 2)).eval x * hermiteGaussian x
        + -(x * ((hermitePoly (n + 1)).eval x * hermiteGaussian x))
        = ((hermitePoly (n + 2)).eval x - x * (hermitePoly (n + 1)).eval x)
            * hermiteGaussian x := by ring
    _ = (-((n : ℝ) + 1) * (hermitePoly n).eval x) * hermiteGaussian x := by
      rw [hpoly]
    _ = -((n : ℝ) + 1) * ((hermitePoly n).eval x * hermiteGaussian x) := by ring

/-- M5b：`x·ψ_{n+1}(x) = ψ_{n+2}(x) + (n+1)·ψ_n(x)`。 -/
lemma hermiteFunR_threeTerm (n : ℕ) (x : ℝ) :
    x * hermiteFunR (n + 1) x
      = hermiteFunR (n + 2) x + ((n : ℝ) + 1) * hermiteFunR n x := by
  have hx : x * (hermitePoly (n + 1)).eval x
      = (hermitePoly (n + 2)).eval x + ((n : ℝ) + 1) * (hermitePoly n).eval x := by
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) (hermitePoly_threeTerm n)
    simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C] using h
  simp only [hermiteFunR]
  calc
    x * ((hermitePoly (n + 1)).eval x * hermiteGaussian x)
        = (x * (hermitePoly (n + 1)).eval x) * hermiteGaussian x := by ring
    _ = ((hermitePoly (n + 2)).eval x + ((n : ℝ) + 1) * (hermitePoly n).eval x)
          * hermiteGaussian x := by rw [hx]
    _ = (hermitePoly (n + 2)).eval x * hermiteGaussian x
          + ((n : ℝ) + 1) * ((hermitePoly n).eval x * hermiteGaussian x) := by ring
