import SharpKLS.Base

noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 800000

/-- 高斯总质量 `√(2π)`。 -/
def Z : ℝ := Real.sqrt (2 * Real.pi)

/-- `He_n` 在 `w(x) = e^{-x²/2}` 下的平方范数。 -/
def hnormSq (n : ℕ) : ℝ := (n.factorial : ℝ) * Z

lemma Z_pos : 0 < Z := by
  unfold Z
  exact Real.sqrt_pos.mpr (by positivity)

lemma hnormSq_pos (n : ℕ) : 0 < hnormSq n := by
  unfold hnormSq
  exact mul_pos (by positivity) Z_pos

lemma hnormSq_succ (n : ℕ) : hnormSq (n + 1) = ((n : ℝ) + 1) * hnormSq n := by
  unfold hnormSq
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma ipair_eq_ite (n m : ℕ) :
    ipair n m = if n = m then hnormSq n else 0 := by
  by_cases h : n = m
  · subst h
    rw [ite_eq_left rfl, ipair_diag, ipair_zero_zero]
    rfl
  · have h0 : ipair n m = 0 := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact ipair_eq_zero_of_lt m n hlt
      · rw [ipair_comm]
        exact ipair_eq_zero_of_lt n m hgt
    rw [ite_eq_right h, h0]

/-- 展开式与 `He_n` 的积分：只留下 `n` 对应的系数。 -/
lemma integral_hermite_sum_mul (s : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) :
    (∫ x, ((∑ j ∈ s, C (c j) * hermitePoly j).eval x) *
        (hermitePoly n).eval x * wfun x)
      = ∑ j ∈ s, c j * ipair j n := by
  have hfun : (fun x : ℝ => ((∑ j ∈ s, C (c j) * hermitePoly j).eval x) *
      (hermitePoly n).eval x * wfun x)
      = fun x : ℝ => ∑ j ∈ s, c j *
          ((hermitePoly j).eval x * (hermitePoly n).eval x * wfun x) := by
    funext x
    rw [Polynomial.eval_finsetSum]
    simp only [eval_mul, eval_C]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfun]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
    rfl
  · intro j hj
    exact (integrable_hermite_mul j n).const_mul (c j)

/-- 反过来，任意多项式乘展开式。 -/
lemma integral_poly_hermite_sum_mul (s : Finset ℕ) (c : ℕ → ℝ)
    (p : Polynomial ℝ) :
    (∫ x, p.eval x * ((∑ j ∈ s, C (c j) * hermitePoly j).eval x) * wfun x)
      = ∑ j ∈ s, c j * (∫ x, p.eval x * (hermitePoly j).eval x * wfun x) := by
  have hfun : (fun x : ℝ => p.eval x *
      ((∑ j ∈ s, C (c j) * hermitePoly j).eval x) * wfun x)
      = fun x : ℝ => ∑ j ∈ s, c j *
          (p.eval x * (hermitePoly j).eval x * wfun x) := by
    funext x
    rw [Polynomial.eval_finsetSum]
    simp only [eval_mul, eval_C]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfun]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
  · intro j hj
    have h : Integrable (fun x : ℝ => p.eval x * (hermitePoly j).eval x * wfun x) := by
      have h' : (fun x : ℝ => p.eval x * (hermitePoly j).eval x * wfun x)
          = fun x : ℝ => (p * hermitePoly j).eval x * wfun x := by
        funext x
        simp [eval_mul]
      rw [h']
      exact integrable_poly_mul_wfun _
    exact h.const_mul (c j)

/-- 任一 Hermite 展开与 `He_n` 配对只留下第 `n` 个系数。 -/
lemma integral_expansion_mul_eq (d : ℕ) (hp : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : hp = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j) (n : ℕ) :
    (∫ x, hp.eval x * (hermitePoly n).eval x * wfun x)
      = if n ≤ d then a n * hnormSq n else 0 := by
  have h1 : (∫ x, hp.eval x * (hermitePoly n).eval x * wfun x)
      = ∫ x, ((∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j).eval x) *
          (hermitePoly n).eval x * wfun x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hsum]
  rw [h1, integral_hermite_sum_mul]
  by_cases hn : n ≤ d
  · rw [ite_eq_left hn]
    have hmem : n ∈ Finset.range (d + 1) := by simpa using hn
    rw [Finset.sum_eq_single n]
    · rw [ipair_eq_ite, ite_eq_left rfl]
    · intro j hj hjn
      rw [ipair_eq_ite, ite_eq_right hjn, mul_zero]
    · intro hnot
      exact (hnot hmem).elim
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j ≠ n := by
      intro h
      subst h
      exact hn (by simpa using hj)
    rw [ipair_eq_ite, ite_eq_right hjn, mul_zero]

/-- 用任意 Hermite 系数表达多项式平方的积分（Parseval）。 -/
lemma integral_hermite_sum_sq (s : Finset ℕ) (c : ℕ → ℝ) :
    (∫ x, ((∑ j ∈ s, C (c j) * hermitePoly j).eval x) ^ 2 * wfun x)
      = ∑ j ∈ s, (c j) ^ 2 * hnormSq j := by
  let p : Polynomial ℝ := ∑ j ∈ s, C (c j) * hermitePoly j
  have hleft : (∫ x, (p.eval x) ^ 2 * wfun x)
      = ∫ x, p.eval x * ((∑ j ∈ s, C (c j) * hermitePoly j).eval x) * wfun x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [p]
    ring
  rw [hleft, integral_poly_hermite_sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hint : (∫ x, p.eval x * (hermitePoly j).eval x * wfun x)
      = ∑ i ∈ s, c i * ipair i j := by
    exact integral_hermite_sum_mul s c j
  rw [hint]
  have hsum : (∑ i ∈ s, c i * ipair i j) = c j * hnormSq j := by
    rw [Finset.sum_eq_single j]
    · rw [ipair_eq_ite, ite_eq_left rfl]
    · intro i hi hij
      rw [ipair_eq_ite, ite_eq_right hij, mul_zero]
    · intro hnot
      exact (hnot hj).elim
  rw [hsum]
  ring

lemma integral_sq_expansion (d : ℕ) (hp : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : hp = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j) :
    (∫ x, (hp.eval x) ^ 2 * wfun x)
      = ∑ j ∈ Finset.range (d + 1), (a j) ^ 2 * hnormSq j := by
  rw [hsum]
  exact integral_hermite_sum_sq (Finset.range (d + 1)) a

/-- 三阶递推的导数展开。 -/
lemma derivative_expansion (d : ℕ) (a : ℕ → ℝ) :
    derivative (∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j)
      = ∑ j ∈ Finset.range d, C (a (j + 1) * ((j : ℝ) + 1)) * hermitePoly j := by
  induction d with
  | zero => simp [hermitePoly]
  | succ d ih =>
    rw [Finset.sum_range_succ, derivative_add, ih]
    have hder : derivative (C (a (d + 1)) * hermitePoly (d + 1))
        = C (a (d + 1) * ((d : ℝ) + 1)) * hermitePoly d := by
      rw [derivative_C_mul, (hermitePoly_derivative_pair d).1, ← mul_assoc, ← map_mul]
    rw [hder, Finset.sum_range_succ]

/-- 导数的平方积分。 -/
lemma integral_derivative_sq_expansion (d : ℕ) (a : ℕ → ℝ) :
    (∫ x, ((derivative (∑ j ∈ Finset.range (d + 1),
        C (a j) * hermitePoly j)).eval x) ^ 2 * wfun x)
      = ∑ j ∈ Finset.range d,
          (a (j + 1) * ((j : ℝ) + 1)) ^ 2 * hnormSq j := by
  rw [derivative_expansion]
  exact integral_hermite_sum_sq (Finset.range d) (fun j => a (j + 1) * ((j : ℝ) + 1))

lemma integral_expansion_w (d : ℕ) (p : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j) :
    (∫ x, p.eval x * wfun x) = a 0 * Z := by
  have h := integral_expansion_mul_eq d p a hsum 0
  have h0 : (∫ x, p.eval x * (hermitePoly 0).eval x * wfun x)
      = (∫ x, p.eval x * wfun x) := by
    simp [hermitePoly]
  rw [h0] at h
  rw [ite_eq_left (Nat.zero_le d)] at h
  have hZ : hnormSq 0 = Z := by
    unfold hnormSq
    simp
  simpa [hZ] using h

lemma sum_range_succ_zero_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), f j)
      = f 0 + ∑ j ∈ Finset.range d, f (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- 方差按 Hermite 系数展开。 -/
lemma variance_expansion (d : ℕ) (p : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j) :
    (∫ x, (p.eval x) ^ 2 * wfun x) - (∫ x, p.eval x * wfun x) ^ 2 / Z
      = ∑ j ∈ Finset.range d, (a (j + 1)) ^ 2 * hnormSq (j + 1) := by
  rw [integral_sq_expansion d p a hsum, integral_expansion_w d p a hsum]
  rw [sum_range_succ_zero_split (fun j => (a j) ^ 2 * hnormSq j) d]
  have hZ : hnormSq 0 = Z := by
    unfold hnormSq
    simp
  have hcancel : (a 0) ^ 2 * hnormSq 0 = (a 0 * Z) ^ 2 / Z := by
    rw [hZ]
    field_simp [Z_pos.ne']
  rw [hcancel]
  ring

/-- 严格间隙：能量减方差。 -/
lemma energy_sub_variance_expansion (d : ℕ) (p : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j) :
    (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
        - ((∫ x, (p.eval x) ^ 2 * wfun x)
            - (∫ x, p.eval x * wfun x) ^ 2 / Z)
      = ∑ j ∈ Finset.range d,
          (j : ℝ) * ((j : ℝ) + 1) * (a (j + 1)) ^ 2 * hnormSq j := by
  have henergy : (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
      = ∑ j ∈ Finset.range d,
          (a (j + 1) * ((j : ℝ) + 1)) ^ 2 * hnormSq j := by
    rw [hsum]
    exact integral_derivative_sq_expansion d a
  rw [henergy, variance_expansion d p a hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hnormSq_succ j]
  ring

/-- M6.3：高斯 Poincaré 不等式（多项式版，未归一化权 `e^{-x²/2}`）。 -/
theorem gaussian_poincare_poly (p : Polynomial ℝ) :
    (∫ x, (p.eval x) ^ 2 * wfun x) - (∫ x, p.eval x * wfun x) ^ 2 / Z
      ≤ ∫ x, ((derivative p).eval x) ^ 2 * wfun x := by
  let d : ℕ := p.natDegree
  obtain ⟨a, -, hsum⟩ := exists_hermite_expansion d p le_rfl
  have hvar := variance_expansion d p a hsum
  have hder : (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
      = ∑ j ∈ Finset.range d,
          (a (j + 1) * ((j : ℝ) + 1)) ^ 2 * hnormSq j := by
    rw [hsum]
    exact integral_derivative_sq_expansion d a
  rw [hvar, hder]
  apply Finset.sum_le_sum
  intro j hj
  have hX : 0 ≤ (a (j + 1)) ^ 2 * hnormSq j :=
    mul_nonneg (sq_nonneg _) (hnormSq_pos j).le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hge : ((j : ℝ) + 1) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
  have hstep : (a (j + 1)) ^ 2 * hnormSq (j + 1)
      = ((j : ℝ) + 1) * ((a (j + 1)) ^ 2 * hnormSq j) := by
    rw [hnormSq_succ j]
    ring
  calc
    (a (j + 1)) ^ 2 * hnormSq (j + 1)
        = ((j : ℝ) + 1) * ((a (j + 1)) ^ 2 * hnormSq j) := hstep
    _ ≤ ((j : ℝ) + 1) ^ 2 * ((a (j + 1)) ^ 2 * hnormSq j) :=
      mul_le_mul_of_nonneg_right hge hX
    _ = (a (j + 1) * ((j : ℝ) + 1)) ^ 2 * hnormSq j := by ring

/-- M6.4：等号仅在次数至多 1（仿射函数）时成立。 -/
theorem gaussian_poincare_poly_eq_iff (p : Polynomial ℝ) :
    ((∫ x, (p.eval x) ^ 2 * wfun x) - (∫ x, p.eval x * wfun x) ^ 2 / Z
        = ∫ x, ((derivative p).eval x) ^ 2 * wfun x) ↔ p.natDegree ≤ 1 := by
  let d : ℕ := p.natDegree
  obtain ⟨a, -, hsum⟩ := exists_hermite_expansion d p le_rfl
  have hdef := energy_sub_variance_expansion d p a hsum
  have hnonneg : ∀ j ∈ Finset.range d,
      0 ≤ (j : ℝ) * ((j : ℝ) + 1) * (a (j + 1)) ^ 2 * hnormSq j := by
    intro j hj
    have h1 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have h2 : 0 ≤ (j : ℝ) + 1 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)) (hnormSq_pos j).le
  have ha_d_ne : d ≠ 0 → a d ≠ 0 := by
    intro hd0
    have hpcoeff : p.coeff d = a d := by
      rw [hsum]
      exact hermite_sum_top_coeff a d
    have hlead : p.coeff d = p.leadingCoeff := by
      change p.coeff p.natDegree = p.leadingCoeff
      exact Polynomial.coeff_natDegree
    have hpne : p ≠ 0 := by
      intro hp0
      apply hd0
      change p.natDegree = 0
      rw [hp0]
      simp
    have hne : p.leadingCoeff ≠ 0 := (Polynomial.leadingCoeff_ne_zero).2 hpne
    intro hzero
    rw [hzero] at hpcoeff
    exact hne (by rw [← hlead, hpcoeff])
  constructor
  · intro heq
    by_contra hd1
    have hd2 : 2 ≤ d := by omega
    have hzero : (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
        - ((∫ x, (p.eval x) ^ 2 * wfun x)
            - (∫ x, p.eval x * wfun x) ^ 2 / Z) = 0 := by linarith
    rw [hdef] at hzero
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hzero
      (d - 1) (by simp; omega)
    have hsub : (d - 1 : ℕ) + 1 = d := by omega
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      exact_mod_cast hsub
    rw [hsub, hcast] at hterm
    have hpos : 0 < ((d - 1 : ℕ) : ℝ) * (d : ℝ) * hnormSq (d - 1) := by
      have hd1pos : 0 < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hdp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      exact mul_pos (mul_pos hd1pos hdp) (hnormSq_pos (d - 1))
    have hprod : (((d - 1 : ℕ) : ℝ) * (d : ℝ) * hnormSq (d - 1)) * (a d) ^ 2 = 0 := by
      ring_nf at hterm ⊢
      exact hterm
    have hsq : (a d) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hprod with hl | hr
      · exact absurd hl (ne_of_gt hpos)
      · exact hr
    have had : a d = 0 := by simpa using hsq
    exact ha_d_ne (by omega) had
  · intro hd1
    have hzero : (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
        - ((∫ x, (p.eval x) ^ 2 * wfun x)
            - (∫ x, p.eval x * wfun x) ^ 2 / Z) = 0 := by
      rw [hdef]
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : j = 0 := by
        have := Finset.mem_range.mp hj
        omega
      subst hj0
      simp
    linarith

lemma expansion_coeff_eq_zero_of_natDegree_lt (d : ℕ) (p : Polynomial ℝ)
    (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j)
    (hd : p.natDegree < d) : a d = 0 := by
  have hpcoeff : p.coeff d = a d := by
    rw [hsum]
    exact hermite_sum_top_coeff a d
  rw [← hpcoeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hd

lemma sum_range_sub_first_two {M : Type*} [AddCommGroup M] (f : ℕ → M) (d : ℕ)
    (hd : 1 ≤ d) :
    (∑ j ∈ Finset.range (d + 1), f j) - (f 0 + f 1)
      = ∑ j ∈ Finset.range (d - 1), f (j + 2) := by
  have hsub : (d - 1) + 1 = d := by omega
  have h1 : (∑ j ∈ Finset.range (d + 1), f j)
      = f 0 + ∑ j ∈ Finset.range d, f (j + 1) :=
    sum_range_succ_zero_split f d
  have h2 : (∑ j ∈ Finset.range d, f (j + 1))
      = f 1 + ∑ j ∈ Finset.range (d - 1), f (j + 2) := by
    conv_lhs => rw [← hsub]
    rw [sum_range_succ_zero_split (fun j => f (j + 1)) (d - 1)]
  rw [h1, h2]
  abel

def gaussMean (p : Polynomial ℝ) : ℝ :=
  (∫ x, p.eval x * wfun x) / Z

def gaussLinearCoeff (p : Polynomial ℝ) : ℝ :=
  (∫ x, p.eval x * x * wfun x) / Z

def affineProjection (p : Polynomial ℝ) : Polynomial ℝ :=
  C (gaussMean p) + C (gaussLinearCoeff p) * X

lemma gaussMean_eq_expansion_coeff (d : ℕ) (p : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j) :
    gaussMean p = a 0 := by
  unfold gaussMean
  rw [integral_expansion_w d p a hsum]
  field_simp [Z_pos.ne']

lemma integral_expansion_x_mul (d : ℕ) (p : Polynomial ℝ) (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j)
    (hd : 1 ≤ d) :
    (∫ x, p.eval x * x * wfun x) = a 1 * Z := by
  have h := integral_expansion_mul_eq d p a hsum 1
  have hx : ∀ x : ℝ, (hermitePoly 1).eval x = x := by
    intro x
    simp [hermitePoly]
  have h' : (∫ x, p.eval x * x * wfun x)
      = (∫ x, p.eval x * (hermitePoly 1).eval x * wfun x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hx]
  rw [h', h]
  rw [ite_eq_left hd]
  have hZ : hnormSq 1 = Z := by
    unfold hnormSq
    simp
  rw [hZ]

lemma gaussLinearCoeff_eq_expansion_coeff (d : ℕ) (p : Polynomial ℝ)
    (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j)
    (hd : 1 ≤ d) :
    gaussLinearCoeff p = a 1 := by
  unfold gaussLinearCoeff
  rw [integral_expansion_x_mul d p a hsum hd]
  field_simp [Z_pos.ne']

/-- M6.5：定量稳定性。高次 Hermite 部分的 `L²` 范数被 Poincaré 亏格控制。 -/
theorem gaussian_poincare_stability (p : Polynomial ℝ) :
    (∫ x, ((p - affineProjection p).eval x) ^ 2 * wfun x)
      ≤ (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
          - ((∫ x, (p.eval x) ^ 2 * wfun x)
              - (∫ x, p.eval x * wfun x) ^ 2 / Z) := by
  let d : ℕ := p.natDegree + 1
  have hd1 : 1 ≤ d := by omega
  have hdlt : p.natDegree < d := by omega
  obtain ⟨a, -, hsum⟩ := exists_hermite_expansion d p (by omega)
  have had : a d = 0 := expansion_coeff_eq_zero_of_natDegree_lt d p a hsum hdlt
  have hmean := gaussMean_eq_expansion_coeff d p a hsum
  have hlin := gaussLinearCoeff_eq_expansion_coeff d p a hsum hd1
  have haff : affineProjection p = C (a 0) + C (a 1) * X := by
    unfold affineProjection
    rw [hmean, hlin]
  have hhigh : p - affineProjection p
      = ∑ j ∈ Finset.range (d - 1), C (a (j + 2)) * hermitePoly (j + 2) := by
    rw [haff, hsum]
    have hf0 : C (a 0) = C (a 0) * hermitePoly 0 := by simp [hermitePoly]
    have hf1 : C (a 1) * X = C (a 1) * hermitePoly 1 := by simp [hermitePoly]
    rw [hf0, hf1]
    have hsplit := sum_range_sub_first_two
      (fun j => C (a j) * hermitePoly j) d hd1
    rw [← hsplit]
  have hhighIco : p - affineProjection p
      = ∑ m ∈ Finset.Ico 2 (d + 1), C (a m) * hermitePoly m := by
    rw [hhigh,
      Finset.sum_Ico_eq_sum_range
      (fun m => C (a m) * hermitePoly m) 2 (d + 1)]
    have hsub : d + 1 - 2 = d - 1 := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j + 2 = 2 + j := by omega
    rw [h]
  have hdist : (∫ x, ((p - affineProjection p).eval x) ^ 2 * wfun x)
      = ∑ m ∈ Finset.Ico 2 (d + 1), (a m) ^ 2 * hnormSq m := by
    rw [hhighIco]
    exact integral_hermite_sum_sq (Finset.Ico 2 (d + 1)) a
  have hdef := energy_sub_variance_expansion d p a hsum
  rw [hdist, hdef]
  have hshift : (∑ j ∈ Finset.range d,
        (j : ℝ) * ((j : ℝ) + 1) * (a (j + 1)) ^ 2 * hnormSq j)
      = ∑ m ∈ Finset.Ico 2 (d + 1),
          ((m : ℝ) - 1) * (a m) ^ 2 * hnormSq m := by
    have hsplit := sum_range_succ_zero_split
      (fun j => (j : ℝ) * ((j : ℝ) + 1) * (a (j + 1)) ^ 2 * hnormSq j) (d - 1)
    have hdsub : (d - 1) + 1 = d := by omega
    rw [hdsub] at hsplit
    rw [hsplit]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [Finset.sum_Ico_eq_sum_range
      (fun m => ((m : ℝ) - 1) * (a m) ^ 2 * hnormSq m) 2 (d + 1)]
    have hsub : d + 1 - 2 = d - 1 := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro j hj
    have h2j : (2 + j : ℕ) = j + 2 := by omega
    rw [h2j]
    have hc : ((j + 2 : ℕ) : ℝ) - 1 = (j : ℝ) + 1 := by
      push_cast
      ring
    have hn : hnormSq (j + 2) = ((j : ℝ) + 2) * hnormSq (j + 1) := by
      rw [show j + 2 = (j + 1) + 1 by omega, hnormSq_succ (j + 1)]
      push_cast
      ring
    rw [hc, hn]
    push_cast
    ring
  rw [hshift]
  apply Finset.sum_le_sum
  intro m hm
  have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
  have hX : 0 ≤ (a m) ^ 2 * hnormSq m :=
    mul_nonneg (sq_nonneg _) (hnormSq_pos m).le
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  calc
    (a m) ^ 2 * hnormSq m
        = 1 * ((a m) ^ 2 * hnormSq m) := by ring
    _ ≤ ((m : ℝ) - 1) * ((a m) ^ 2 * hnormSq m) := by
      exact mul_le_mul_of_nonneg_right h1 hX
    _ = ((m : ℝ) - 1) * (a m) ^ 2 * hnormSq m := by ring

lemma expansion_coeff_eq_zero_of_orthogonal (d : ℕ) (p : Polynomial ℝ)
    (a : ℕ → ℝ)
    (hsum : p = ∑ j ∈ Finset.range (d + 1), C (a j) * hermitePoly j)
    {n : ℕ} (hn : n ≤ d)
    (horth : (∫ x, p.eval x * (hermitePoly n).eval x * wfun x) = 0) :
    a n = 0 := by
  have h := integral_expansion_mul_eq d p a hsum n
  rw [ite_eq_left hn] at h
  rw [horth] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt (hnormSq_pos n))

/-- M8：高阶谱隙。与所有次数小于 `k` 的 Hermite 多项式正交的函数，
其导数能量至少是 `L²` 范数的 `k` 倍。 -/
theorem gaussian_higher_spectral_gap (k : ℕ) (hk : 1 ≤ k)
    (p : Polynomial ℝ)
    (horth : ∀ n < k,
      (∫ x, p.eval x * (hermitePoly n).eval x * wfun x) = 0) :
    (k : ℝ) * (∫ x, (p.eval x) ^ 2 * wfun x)
      ≤ ∫ x, ((derivative p).eval x) ^ 2 * wfun x := by
  let d : ℕ := p.natDegree
  obtain ⟨a, ha, hsum⟩ := exists_hermite_expansion d p le_rfl
  have ha0 : a 0 = 0 := by
    exact expansion_coeff_eq_zero_of_orthogonal d p a hsum (Nat.zero_le d)
      (horth 0 (by omega))
  have hmean0 : (∫ x, p.eval x * wfun x) = 0 := by
    rw [integral_expansion_w d p a hsum, ha0, zero_mul]
  have hp2 : (∫ x, (p.eval x) ^ 2 * wfun x)
      = ∑ j ∈ Finset.range d, (a (j + 1)) ^ 2 * hnormSq (j + 1) := by
    have hvar := variance_expansion d p a hsum
    rw [hmean0] at hvar
    simpa using hvar
  have hder : (∫ x, ((derivative p).eval x) ^ 2 * wfun x)
      = ∑ j ∈ Finset.range d,
          (a (j + 1) * ((j : ℝ) + 1)) ^ 2 * hnormSq j := by
    rw [hsum]
    exact integral_derivative_sq_expansion d a
  rw [hp2, hder, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjlt : j < d := Finset.mem_range.mp hj
  have hstep : (a (j + 1) * ((j : ℝ) + 1)) ^ 2 * hnormSq j
      = ((j : ℝ) + 1) * (a (j + 1)) ^ 2 * hnormSq (j + 1) := by
    rw [hnormSq_succ j]
    ring
  rw [hstep]
  by_cases hjk : j + 1 < k
  · have haj : a (j + 1) = 0 := by
      exact expansion_coeff_eq_zero_of_orthogonal d p a hsum (by omega)
        (horth (j + 1) hjk)
    rw [haj]
    simp
  · have hle : k ≤ j + 1 := by omega
    have hleR : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hle
    have hX : 0 ≤ (a (j + 1)) ^ 2 * hnormSq (j + 1) :=
      mul_nonneg (sq_nonneg _) (hnormSq_pos (j + 1)).le
    calc
      (k : ℝ) * ((a (j + 1)) ^ 2 * hnormSq (j + 1))
          ≤ ((j : ℝ) + 1) * ((a (j + 1)) ^ 2 * hnormSq (j + 1)) :=
        mul_le_mul_of_nonneg_right hleR hX
      _ = ((j : ℝ) + 1) * (a (j + 1)) ^ 2 * hnormSq (j + 1) := by ring
