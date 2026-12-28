import Mathlib

noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology

open Polynomial MeasureTheory Filter Set
open scoped Topology

/-- 高斯权函数 e^{-x²/2}。 -/
def wfun (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

lemma wfun_pos (x : ℝ) : 0 < wfun x := Real.exp_pos _

lemma wfun_ne_zero (x : ℝ) : wfun x ≠ 0 := (wfun_pos x).ne'

lemma wfun_eq (x : ℝ) : wfun x = Real.exp (-(1 / 2) * x ^ 2) := by
  unfold wfun
  rw [show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]

lemma wfun_neg (x : ℝ) : wfun (-x) = wfun x := by
  unfold wfun
  rw [neg_sq]

lemma hasDerivAt_wfun (x : ℝ) : HasDerivAt wfun (-x * wfun x) x := by
  have hg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x ^ 1) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x ^ 1)) x := h1.neg
    have h3 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-(2 * x ^ 1) / 2) x := h2.div_const 2
    convert h3 using 1
    ring
  have := hg.exp
  unfold wfun
  convert this using 1
  ring

/-! ## 单幂次 × 高斯 的可积性与衰减 -/

lemma integrableOn_pow_mul_wfun_Ioi (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * wfun x) (Ioi 0) := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) hb (s := (k : ℝ)) hk
  simpa [wfun_eq, Real.rpow_natCast] using h

lemma integrableOn_pow_mul_wfun_Iio (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * wfun x) (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  have hfun : (fun x : ℝ => (-x) ^ k * wfun (-x)) =
      fun x : ℝ => (-1 : ℝ) ^ k * (x ^ k * wfun x) := by
    funext x
    rw [wfun_neg, neg_pow]
    ring
  rw [hfun]
  exact (integrableOn_pow_mul_wfun_Ioi k).const_mul _

lemma integrable_pow_mul_wfun (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * wfun x) := by
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine ⟨integrableOn_pow_mul_wfun_Iio k, ?_⟩
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_pow_mul_wfun_Ioi k

lemma tendsto_pow_mul_wfun_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * wfun x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0 k) (wfun_pos x).le)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 k)
  unfold wfun
  rw [Real.exp_le_exp]
  have h2 : x ≤ x ^ 2 / 2 := by nlinarith
  linarith

lemma tendsto_pow_mul_wfun_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * wfun x) atBot (𝓝 0) := by
  have h' := (tendsto_pow_mul_wfun_atTop k).comp tendsto_neg_atBot_atTop
  have h : Tendsto (fun x : ℝ => (-x) ^ k * wfun (-x)) atBot (𝓝 0) := h'
  have h2 : Tendsto (fun x : ℝ => (-1 : ℝ) ^ k * ((-x) ^ k * wfun (-x))) atBot (𝓝 0) := by
    simpa using h.const_mul ((-1 : ℝ) ^ k)
  refine h2.congr' (Eventually.of_forall ?_)
  intro x
  simp only []
  have hneg : (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k := by
    rw [show (-x : ℝ) = (-1) * x by ring, mul_pow]
  have h1 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [wfun_neg, hneg]
  calc (-1 : ℝ) ^ k * (((-1 : ℝ) ^ k * x ^ k) * wfun x)
      = (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * (x ^ k * wfun x) := by ring
    _ = 1 * (x ^ k * wfun x) := by rw [h1]
    _ = x ^ k * wfun x := one_mul _

/-! ## 多项式 × 高斯：可积性与两端衰减 -/

lemma integrable_finset_sum (s : Finset ℕ) (c : ℕ → ℝ) :
    Integrable (fun x : ℝ => ∑ k ∈ s, c k * (x ^ k * wfun x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (fun x : ℝ => ∑ k ∈ insert a s, c k * (x ^ k * wfun x))
        = fun x => c a * (x ^ a * wfun x) + ∑ k ∈ s, c k * (x ^ k * wfun x) := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hsplit]
    exact ((integrable_pow_mul_wfun a).const_mul _).add ih

lemma tendsto_finset_sum_atTop (s : Finset ℕ) (c : ℕ → ℝ) :
    Tendsto (fun x : ℝ => ∑ k ∈ s, c k * (x ^ k * wfun x)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (fun x : ℝ => ∑ k ∈ insert a s, c k * (x ^ k * wfun x))
        = fun x => c a * (x ^ a * wfun x) + ∑ k ∈ s, c k * (x ^ k * wfun x) := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hsplit]
    simpa using ((tendsto_pow_mul_wfun_atTop a).const_mul (c a)).add ih

lemma tendsto_finset_sum_atBot (s : Finset ℕ) (c : ℕ → ℝ) :
    Tendsto (fun x : ℝ => ∑ k ∈ s, c k * (x ^ k * wfun x)) atBot (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (fun x : ℝ => ∑ k ∈ insert a s, c k * (x ^ k * wfun x))
        = fun x => c a * (x ^ a * wfun x) + ∑ k ∈ s, c k * (x ^ k * wfun x) := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hsplit]
    simpa using ((tendsto_pow_mul_wfun_atBot a).const_mul (c a)).add ih

lemma eval_as_sum (p : Polynomial ℝ) (x : ℝ) :
    p.eval x = ∑ k ∈ p.support, p.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]

lemma poly_fun_eq (p : Polynomial ℝ) :
    (fun x : ℝ => p.eval x * wfun x)
      = fun x => ∑ k ∈ p.support, p.coeff k * (x ^ k * wfun x) := by
  funext x
  rw [eval_as_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma integrable_poly_mul_wfun (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * wfun x) := by
  rw [poly_fun_eq]
  exact integrable_finset_sum _ _

lemma tendsto_poly_mul_wfun_atTop (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * wfun x) atTop (𝓝 0) := by
  rw [poly_fun_eq]
  exact tendsto_finset_sum_atTop _ _

lemma tendsto_poly_mul_wfun_atBot (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * wfun x) atBot (𝓝 0) := by
  rw [poly_fun_eq]
  exact tendsto_finset_sum_atBot _ _

/-! ## 分部积分恒等式：∫ p'(x)·w = ∫ x·p(x)·w -/

lemma heval_X_mul (p : Polynomial ℝ) (x : ℝ) : (X * p).eval x = x * p.eval x := by
  simp [eval_mul]

lemma integral_deriv_wfun (p : Polynomial ℝ) :
    ∫ x, (derivative p).eval x * wfun x = ∫ x, x * p.eval x * wfun x := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => p.eval y * wfun y)
      (((derivative p).eval x - x * p.eval x) * wfun x) x := by
    intro x
    have h := (Polynomial.hasDerivAt p x).mul (hasDerivAt_wfun x)
    convert h using 1
    ring
  have h1 : Integrable (fun x : ℝ => (derivative p).eval x * wfun x) :=
    integrable_poly_mul_wfun _
  have h2 : Integrable (fun x : ℝ => x * p.eval x * wfun x) := by
    have hfun : (fun x : ℝ => x * p.eval x * wfun x) = fun x => (X * p).eval x * wfun x := by
      funext x
      rw [heval_X_mul]
    rw [hfun]
    exact integrable_poly_mul_wfun _
  have hF' : Integrable (fun x : ℝ => ((derivative p).eval x - x * p.eval x) * wfun x) := by
    have h := h1.sub h2
    convert h using 1
    funext x
    rw [Pi.sub_apply, sub_mul]
  have h0 : ∫ x, ((derivative p).eval x - x * p.eval x) * wfun x = 0 := by
    have hmain := integral_of_hasDerivAt_of_tendsto hderiv hF'
      (tendsto_poly_mul_wfun_atBot p) (tendsto_poly_mul_wfun_atTop p)
    simpa using hmain
  have hsub : ∫ x, ((derivative p).eval x - x * p.eval x) * wfun x
      = (∫ x, (derivative p).eval x * wfun x) - ∫ x, x * p.eval x * wfun x := by
    rw [← integral_sub h1 h2]
    congr 1
    funext x
    ring
  linarith [h0, hsub]

/-! ## 两个边界值：∫ w = √(2π)，∫ x·w = 0 -/

lemma integral_wfun : ∫ x, wfun x = Real.sqrt (2 * Real.pi) := by
  have h1 : (∫ x, wfun x) = ∫ x, Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    apply integral_congr_ae
    filter_upwards with x
    exact wfun_eq x
  rw [h1, integral_gaussian (1 / 2 : ℝ)]
  congr 1
  ring

lemma integral_x_mul_wfun : ∫ x, x * wfun x = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * wfun x) (volume : Measure ℝ)
  have hf : (fun x : ℝ => (-x) * wfun (-x)) = fun x => -(x * wfun x) := by
    funext x
    rw [wfun_neg]
    ring
  rw [hf, integral_neg] at h
  linarith

/-! ## Hermite 多项式（概率论归一化） -/

def hermitePoly : ℕ → Polynomial ℝ
  | 0     => 1
  | 1     => X
  | n + 2 => X * hermitePoly (n + 1) - C (n + 1 : ℝ) * hermitePoly n

lemma hermitePoly_add_two (n : ℕ) :
    hermitePoly (n + 2) = X * hermitePoly (n + 1) - C ((n : ℝ) + 1) * hermitePoly n :=
  rfl

lemma hermitePoly_threeTerm (n : ℕ) :
    X * hermitePoly (n + 1) = hermitePoly (n + 2) + C ((n : ℝ) + 1) * hermitePoly n := by
  rw [hermitePoly_add_two n]
  ring

lemma hermitePoly_derivative_pair (n : ℕ) :
    derivative (hermitePoly (n + 1)) = C ((n : ℝ) + 1) * hermitePoly n ∧
    derivative (hermitePoly (n + 2)) = C ((n : ℝ) + 2) * hermitePoly (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp [hermitePoly]
    · simp [hermitePoly, Polynomial.C_ofNat]; ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [e]
      exact h2
    · have e : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
      rw [e, hermitePoly_add_two (n + 1)]
      have hc1 : C ((n : ℝ) + 2) = C ((n : ℝ) + 1) + 1 := by
        rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, map_add, map_one]
      have hc2 : C ((n : ℝ) + 3) = C ((n : ℝ) + 2) + 1 := by
        rw [show (n : ℝ) + 3 = ((n : ℝ) + 2) + 1 by ring, map_add, map_one]
      have e1 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [e1, derivative_sub, derivative_C_mul, derivative_mul, derivative_X,
        h2, h1, hc2, hc1]
      rw [hermitePoly_add_two n]
      ring

/-! ## 配对 A(n,m) = ∫ h_n h_m w -/

def ipair (n m : ℕ) : ℝ :=
  ∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x

lemma ipair_comm (n m : ℕ) : ipair n m = ipair m n := by
  unfold ipair
  congr 1
  funext x
  ring

lemma ipair_eq_int (n m : ℕ) :
    ipair n m = ∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x := rfl


lemma eval_derivative_succ (n : ℕ) (x : ℝ) :
    (derivative (hermitePoly (n + 1))).eval x = ((n : ℝ) + 1) * (hermitePoly n).eval x := by
  rw [(hermitePoly_derivative_pair n).1, eval_mul, eval_C]

lemma eval_X_mul_succ (n : ℕ) (x : ℝ) :
    x * (hermitePoly (n + 1)).eval x
      = (hermitePoly (n + 2)).eval x + ((n : ℝ) + 1) * (hermitePoly n).eval x := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) (hermitePoly_threeTerm n)
  simpa [eval_mul, eval_add, eval_C] using h

lemma integrable_hermite_mul (n m : ℕ) :
    Integrable (fun x => (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x) := by
  have h : (fun x => (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x)
      = fun x => (hermitePoly n * hermitePoly m).eval x * wfun x := by
    funext x
    simp [Polynomial.eval_mul]
  rw [h]
  exact integrable_poly_mul_wfun _

lemma derivative_mul_hermite (n k : ℕ) :
    derivative (hermitePoly (n + 1) * hermitePoly (k + 1))
      = C ((n : ℝ) + 1) * hermitePoly n * hermitePoly (k + 1)
        + hermitePoly (n + 1) * (C ((k : ℝ) + 1) * hermitePoly k) := by
  rw [derivative_mul, (hermitePoly_derivative_pair n).1,
      (hermitePoly_derivative_pair k).1]

lemma X_mul_hermite (k : ℕ) :
    X * hermitePoly (k + 1) = hermitePoly (k + 2) + C ((k : ℝ) + 1) * hermitePoly k := by
  rw [hermitePoly_add_two k]
  ring

lemma ipair_rec_L (n k : ℕ) :
    (∫ x, (derivative (hermitePoly (n + 1) * hermitePoly (k + 1))).eval x * wfun x)
      = ((n : ℝ) + 1) * (∫ x, (hermitePoly n).eval x * (hermitePoly (k + 1)).eval x * wfun x)
        + ((k : ℝ) + 1) *
          (∫ x, (hermitePoly (n + 1)).eval x * (hermitePoly k).eval x * wfun x) := by
  have hp : ∀ x,
      (derivative (hermitePoly (n + 1) * hermitePoly (k + 1))).eval x * wfun x
      = ((n : ℝ) + 1) * ((hermitePoly n).eval x * (hermitePoly (k + 1)).eval x * wfun x)
        + ((k : ℝ) + 1) * ((hermitePoly (n + 1)).eval x * (hermitePoly k).eval x * wfun x) := by
    intro x
    rw [derivative_mul_hermite n k]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [funext hp]
  rw [integral_add]
  · rw [integral_const_mul, integral_const_mul]
  · exact (integrable_hermite_mul n (k + 1)).const_mul _
  · exact (integrable_hermite_mul (n + 1) k).const_mul _

lemma ipair_rec_R (n k : ℕ) :
    (∫ x, x * (hermitePoly (n + 1) * hermitePoly (k + 1)).eval x * wfun x)
      = (∫ x, (hermitePoly (n + 1)).eval x * (hermitePoly (k + 2)).eval x * wfun x)
        + ((k : ℝ) + 1) *
          (∫ x, (hermitePoly (n + 1)).eval x * (hermitePoly k).eval x * wfun x) := by
  have hp : ∀ x,
      x * (hermitePoly (n + 1) * hermitePoly (k + 1)).eval x * wfun x
      = (hermitePoly (n + 1)).eval x * (hermitePoly (k + 2)).eval x * wfun x
        + ((k : ℝ) + 1) * ((hermitePoly (n + 1)).eval x * (hermitePoly k).eval x * wfun x) := by
    intro x
    have h := congrArg (Polynomial.eval x) (X_mul_hermite k)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C] at h
    have heval : (hermitePoly (n + 1) * hermitePoly (k + 1)).eval x
        = (hermitePoly (n + 1)).eval x * (hermitePoly (k + 1)).eval x := by
      simp [Polynomial.eval_mul]
    rw [heval]
    linear_combination (hermitePoly (n + 1)).eval x * h * wfun x
  rw [funext hp]
  rw [integral_add]
  · rw [integral_const_mul]
  · exact integrable_hermite_mul (n + 1) (k + 2)
  · exact (integrable_hermite_mul (n + 1) k).const_mul _

lemma ipair_rec (n k : ℕ) :
    ((n : ℝ) + 1) * (∫ x, (hermitePoly n).eval x * (hermitePoly (k + 1)).eval x * wfun x)
      = ∫ x, (hermitePoly (n + 1)).eval x * (hermitePoly (k + 2)).eval x * wfun x := by
  have hL := ipair_rec_L n k
  have hR := ipair_rec_R n k
  have hG := integral_deriv_wfun (hermitePoly (n + 1) * hermitePoly (k + 1))
  rw [← hG] at hR
  linarith

lemma ipair_rec' (n k : ℕ) :
    ((n : ℝ) + 1) * ipair n (k + 1) = ipair (n + 1) (k + 2) := by
  rw [ipair_eq_int n (k + 1), ipair_eq_int (n + 1) (k + 2)]
  exact ipair_rec n k

/-! ## 组合部分：A(0,0)、第一列、对角、非对角、最终定理 -/

lemma ipair_zero_zero : ipair 0 0 = Real.sqrt (2 * Real.pi) := by
  rw [ipair_eq_int]
  have hp : ∀ x, (hermitePoly 0).eval x * (hermitePoly 0).eval x * wfun x = wfun x := by
    intro x
    simp [hermitePoly]
  rw [funext hp]
  exact integral_wfun

lemma ipair_one_zero : ipair 1 0 = 0 := by
  rw [ipair_eq_int]
  have hp : ∀ x, (hermitePoly 1).eval x * (hermitePoly 0).eval x * wfun x = x * wfun x := by
    intro x
    simp [hermitePoly]
  rw [funext hp]
  exact integral_x_mul_wfun

lemma ipair_succ_zero (j : ℕ) : ipair (j + 2) 0 = 0 := by
  have hG := integral_deriv_wfun (hermitePoly (j + 1))
  have hL : (∫ x, (derivative (hermitePoly (j + 1))).eval x * wfun x)
      = ((j : ℝ) + 1) * (∫ x, (hermitePoly j).eval x * (hermitePoly 0).eval x * wfun x) := by
    have hp : ∀ x, (derivative (hermitePoly (j + 1))).eval x * wfun x
        = ((j : ℝ) + 1) * ((hermitePoly j).eval x * (hermitePoly 0).eval x * wfun x) := by
      intro x
      rw [eval_derivative_succ]
      simp [hermitePoly]
      ring
    rw [funext hp]
    rw [integral_const_mul]
  have hR : (∫ x, x * (hermitePoly (j + 1)).eval x * wfun x)
      = (∫ x, (hermitePoly (j + 2)).eval x * (hermitePoly 0).eval x * wfun x)
        + ((j : ℝ) + 1) * (∫ x, (hermitePoly j).eval x * (hermitePoly 0).eval x * wfun x) := by
    have hp : ∀ x, x * (hermitePoly (j + 1)).eval x * wfun x
        = (hermitePoly (j + 2)).eval x * (hermitePoly 0).eval x * wfun x
          + ((j : ℝ) + 1) * ((hermitePoly j).eval x * (hermitePoly 0).eval x * wfun x) := by
      intro x
      rw [eval_X_mul_succ j x]
      simp [hermitePoly]
      ring
    rw [funext hp]
    rw [integral_add]
    · rw [integral_const_mul]
    · exact integrable_hermite_mul (j + 2) 0
    · exact (integrable_hermite_mul j 0).const_mul _
  rw [hL, hR] at hG
  rw [ipair_eq_int]
  linarith

lemma ipair_zero_right (k : ℕ) (hk : 1 ≤ k) : ipair k 0 = 0 := by
  match k with
  | 0 => omega
  | 1 => exact ipair_one_zero
  | j + 2 => exact ipair_succ_zero j

lemma ipair_zero_left (m : ℕ) (hm : 1 ≤ m) : ipair 0 m = 0 := by
  rw [ipair_comm]
  exact ipair_zero_right m hm

lemma ipair_one_one : ipair 1 1 = ipair 0 0 := by
  rw [ipair_eq_int]
  have hp : ∀ x, (hermitePoly 1).eval x * (hermitePoly 1).eval x * wfun x
      = (hermitePoly 2).eval x * (hermitePoly 0).eval x * wfun x
        + (hermitePoly 0).eval x * (hermitePoly 0).eval x * wfun x := by
    intro x
    have h := eval_X_mul_succ 0 x
    simp only [hermitePoly, eval_X, eval_one] at h ⊢
    linear_combination h * wfun x
  rw [funext hp]
  rw [integral_add]
  · rw [← ipair_eq_int 2 0, ← ipair_eq_int 0 0, ipair_succ_zero 0, zero_add]
  · exact integrable_hermite_mul 2 0
  · exact integrable_hermite_mul 0 0

lemma ipair_diag (n : ℕ) : ipair n n = (n.factorial : ℝ) * ipair 0 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [ipair_one_one]
      norm_num
    | succ k =>
      have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ]
        push_cast
        ring
      rw [← ipair_rec' (k + 1) k, ih]
      push_cast
      rw [hfac]
      ring

lemma ipair_eq_zero_of_lt (m : ℕ) : ∀ n, n < m → ipair n m = 0 := by
  induction m with
  | zero => intro n h; omega
  | succ m ih =>
    intro n h
    cases n with
    | zero => exact ipair_zero_left (m + 1) (by omega)
    | succ n =>
      have hm : 1 ≤ m := by omega
      have h' : n < m := by omega
      have hrec : (∫ x, (hermitePoly (n + 1)).eval x * (hermitePoly (m + 1)).eval x * wfun x)
          = ((n : ℝ) + 1) * (∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x) := by
        have h := ipair_rec n (m - 1)
        rw [show m - 1 + 1 = m from by omega, show m - 1 + 2 = m + 1 from by omega] at h
        linarith
      rw [ipair_eq_int (n + 1) (m + 1), hrec,
        show (∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x) = 0 from by
          rw [← ipair_eq_int n m]
          exact ih n h',
        mul_zero]

theorem hermitePoly_orthogonal (n m : ℕ) :
    ∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x * Real.exp (-(x ^ 2) / 2)
      = if n = m then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  change (∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x * wfun x)
      = if n = m then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0
  rw [← ipair_eq_int n m]
  by_cases h : n = m
  · subst h
    rw [ite_eq_left rfl, ipair_diag, ipair_zero_zero]
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact ipair_eq_zero_of_lt m n hlt
    · rw [ipair_comm]
      exact ipair_eq_zero_of_lt n m hgt
-- M6.0：同时归纳相邻两项，不依赖积分或正交性。
private lemma hermitePoly_monic_deg_pair (n : ℕ) :
    ((hermitePoly n).Monic ∧ (hermitePoly n).natDegree = n) ∧
    ((hermitePoly (n + 1)).Monic ∧ (hermitePoly (n + 1)).natDegree = n + 1) := by
  induction n with
  | zero => simp [hermitePoly]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change (hermitePoly (k + 2)).Monic ∧ (hermitePoly (k + 2)).natDegree = k + 2
    have hdeg : (X * hermitePoly (k + 1)).natDegree = k + 2 := by
      rw [natDegree_X_mul ih.2.1.ne_zero, ih.2.2]
    have hlt : (C ((k : ℝ) + 1) * hermitePoly k).natDegree <
        (X * hermitePoly (k + 1)).natDegree := by
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_C, zero_add, ih.1.2, hdeg]
      omega
    rw [hermitePoly_add_two k]
    constructor
    · unfold Monic
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)]
      exact (monic_X.mul ih.2.1).leadingCoeff
    · exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg

lemma hermitePoly_monic_deg (n : ℕ) :
    (hermitePoly n).Monic ∧ (hermitePoly n).natDegree = n :=
  (hermitePoly_monic_deg_pair n).1

open Polynomial
set_option autoImplicit false

-- M6.1：消去指定次的系数。若 p 的次数不足 d+1，该系数本来就是零。
private lemma hermite_remove_top (d : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ d + 1) :
    (p - C (p.coeff (d + 1)) * hermitePoly (d + 1)).natDegree ≤ d := by
  obtain ⟨hm, hd⟩ := hermitePoly_monic_deg (d + 1)
  have htop : (hermitePoly (d + 1)).coeff (d + 1) = 1 := by
    have h := hm.leadingCoeff
    rw [leadingCoeff, hd] at h
    exact h
  apply natDegree_le_of_degree_le
  rw [degree_le_iff_coeff_zero]
  intro n hn
  rw [Nat.cast_lt] at hn
  rw [coeff_sub, coeff_C_mul]
  by_cases he : n = d + 1
  · subst n
    rw [htop, mul_one, sub_self]
  · have hpn : p.natDegree < n := by omega
    have hHn : (hermitePoly (d + 1)).natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hpn, coeff_eq_zero_of_natDegree_lt hHn,
        mul_zero, sub_zero]

/-- M6.1：次数至多为 d 的多项式有 Hermite 展开，系数在 d 以后全为零。 -/
theorem exists_hermite_expansion (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    ∃ a : ℕ → ℝ, (∀ n, d < n → a n = 0) ∧
      p = ∑ n ∈ Finset.range (d + 1), C (a n) * hermitePoly n := by
  induction d generalizing p with
  | zero =>
    refine ⟨fun n => if n = 0 then p.coeff 0 else 0, ?_, ?_⟩
    · intro n hn
      exact ite_eq_right (ne_of_gt hn)
    · have h0 : p.natDegree = 0 := by omega
      simpa [hermitePoly] using (eq_C_of_natDegree_eq_zero h0)
  | succ d ih =>
    let c : ℝ := p.coeff (d + 1)
    let q : Polynomial ℝ := p - C c * hermitePoly (d + 1)
    have hq : q.natDegree ≤ d := hermite_remove_top d p hp
    obtain ⟨b, hb, hsum⟩ := ih q hq
    let a : ℕ → ℝ := fun n => if n = d + 1 then c else b n
    refine ⟨a, ?_, ?_⟩
    · intro n hn
      have hne : n ≠ d + 1 := by omega
      have hdn : d < n := by omega
      simp only [a, ite_eq_right hne, hb n hdn]
    · have hlow : (∑ n ∈ Finset.range (d + 1), C (a n) * hermitePoly n) = q := by
        refine Eq.trans ?_ hsum.symm
        refine Finset.sum_congr rfl ?_
        intro n hn
        have hne : n ≠ d + 1 := ne_of_lt (Finset.mem_range.mp hn)
        simp only [a, ite_eq_right hne]
      have ha : a (d + 1) = c := ite_eq_left rfl
      change p = ∑ n ∈ Finset.range ((d + 1) + 1), C (a n) * hermitePoly n
      rw [Finset.sum_range_succ, hlow, ha]
      exact (sub_add_cancel p (C c * hermitePoly (d + 1))).symm

-- M6.2：有限 Hermite 展开的唯一性（纯代数，不依赖 M5 的积分引理）。

/-- H₀ 到 H_{r-1} 的线性组合，在任意 n ≥ r 次上的系数都是零。 -/
private lemma hermite_sum_coeff_above (a : ℕ → ℝ) (r n : ℕ) (h : r ≤ n) :
    (∑ j ∈ Finset.range r, C (a j) * hermitePoly j).coeff n = 0 := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk : k < n := h
    have hdeg : (hermitePoly k).natDegree < n := by
      rw [(hermitePoly_monic_deg k).2]
      exact hk
    rw [Finset.sum_range_succ, coeff_add, ih (Nat.le_of_lt hk),
        coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, zero_add]

/-- 截止到 H_k 的展开中，X^k 的系数恰好是 a k，即便 a k = 0 也成立。 -/
lemma hermite_sum_top_coeff (a : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), C (a j) * hermitePoly j).coeff k = a k := by
  obtain ⟨hm, hd⟩ := hermitePoly_monic_deg k
  have htop : (hermitePoly k).coeff k = 1 := by
    have h := hm.leadingCoeff
    rw [leadingCoeff, hd] at h
    exact h
  rw [Finset.sum_range_succ, coeff_add, hermite_sum_coeff_above a k k le_rfl,
      coeff_C_mul, htop, mul_one, zero_add]

/-- 两个长度为 N 的展开相同，则所有下标小于 N 的系数相同。 -/
theorem hermite_expansion_inj (N : ℕ) (a b : ℕ → ℝ)
    (h : (∑ j ∈ Finset.range N, C (a j) * hermitePoly j) =
         (∑ j ∈ Finset.range N, C (b j) * hermitePoly j)) :
    ∀ i : ℕ, i < N → a i = b i := by
  induction N with
  | zero =>
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    have hk : a k = b k := by
      calc
        a k = (∑ j ∈ Finset.range (k + 1), C (a j) * hermitePoly j).coeff k :=
          (hermite_sum_top_coeff a k).symm
        _ = (∑ j ∈ Finset.range (k + 1), C (b j) * hermitePoly j).coeff k :=
          congrArg (fun p : Polynomial ℝ => p.coeff k) h
        _ = b k := hermite_sum_top_coeff b k
    simp only [Finset.sum_range_succ, hk] at h
    have hprev := add_right_cancel h
    intro i hi
    by_cases he : i = k
    · subst i
      exact hk
    · exact ih hprev i (by omega)

/-- M6.1 + M6.2：固定次数上界 d，并要求越界系数为零，得到唯一的系数函数。 -/
theorem existsUnique_hermite_expansion (d : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ d) :
    ∃! a : ℕ → ℝ, (∀ n, d < n → a n = 0) ∧
      p = ∑ n ∈ Finset.range (d + 1), C (a n) * hermitePoly n := by
  obtain ⟨a, ha, ea⟩ := exists_hermite_expansion d p hp
  refine ⟨a, ⟨ha, ea⟩, ?_⟩
  rintro b ⟨hb, eb⟩
  funext n
  by_cases hn : n < d + 1
  · exact hermite_expansion_inj (d + 1) b a (eb.symm.trans ea) n hn
  · have hdn : d < n := by omega
    rw [hb n hdn, ha n hdn]
