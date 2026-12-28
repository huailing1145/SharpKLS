import SharpKLS.Elementary
import SharpKLS.Spectral

noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 800000

/-- 未归一化的高斯测度 `e^{-x²/2} dx`。 -/
def μw : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (wfun x))

lemma measurable_wfun_enn : Measurable (fun x : ℝ => ENNReal.ofReal (wfun x)) := by
  have hcont : Continuous (fun x : ℝ => wfun x) := by
    unfold wfun
    fun_prop
  exact ENNReal.measurable_ofReal.comp hcont.measurable

lemma integrable_wfun : Integrable wfun := by
  have h := integrable_pow_mul_wfun 0
  simpa using h

lemma measure_univ_muw : μw Set.univ = ENNReal.ofReal Z := by
  unfold μw
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_wfun
    (ae_of_all _ fun x => (wfun_pos x).le)]
  congr 1
  exact integral_wfun

instance : IsFiniteMeasure μw :=
  ⟨by rw [measure_univ_muw]; exact ENNReal.ofReal_lt_top⟩

/-- 对 `μw` 积分等于带高斯权的 Lebesgue 积分。 -/
lemma integral_wrt_wfun (f : ℝ → ℝ) :
    (∫ x, f x ∂μw) = ∫ x, f x * wfun x := by
  unfold μw
  rw [integral_withDensity_eq_integral_toReal_smul measurable_wfun_enn
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (wfun_pos x).le]
  ring

lemma integrable_muw_iff (f : ℝ → ℝ) :
    Integrable f μw ↔ Integrable (fun x : ℝ => f x * wfun x) := by
  unfold μw
  rw [integrable_withDensity_iff_integrable_smul' measurable_wfun_enn
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [show (fun x : ℝ => (ENNReal.ofReal (wfun x)).toReal • f x)
      = fun x : ℝ => f x * wfun x by
    funext x
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (wfun_pos x).le]
    ring]

lemma memLp_hermitePoly (n : ℕ) :
    MemLp (fun x : ℝ => (hermitePoly n).eval x) 2 μw := by
  rw [memLp_two_iff_integrable_sq]
  · rw [integrable_muw_iff]
    have h := integrable_hermite_mul n n
    convert h using 1
    funext x
    ring
  · exact (Polynomial.continuous (hermitePoly n)).aestronglyMeasurable

/-- `He_n` 视作 `L²(μw)` 中的元素。 -/
def hermiteLp (n : ℕ) : Lp ℝ 2 μw :=
  (memLp_hermitePoly n).toLp (fun x : ℝ => (hermitePoly n).eval x)

lemma inner_hermiteLp (n m : ℕ) :
    inner ℝ (hermiteLp n) (hermiteLp m)
      = if n = m then hnormSq n else 0 := by
  rw [L2.inner_def]
  have hrep : (fun x : ℝ => inner ℝ ((hermiteLp n : ℝ → ℝ) x)
      ((hermiteLp m : ℝ → ℝ) x))
      =ᵐ[μw] fun x : ℝ => (hermitePoly n).eval x * (hermitePoly m).eval x := by
    unfold hermiteLp
    filter_upwards [(MemLp.coeFn_toLp (memLp_hermitePoly n)),
      (MemLp.coeFn_toLp (memLp_hermitePoly m))] with x hx hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  calc
    (∫ x, inner ℝ ((hermiteLp n : ℝ → ℝ) x) ((hermiteLp m : ℝ → ℝ) x) ∂μw)
        = ∫ x, (hermitePoly n).eval x * (hermitePoly m).eval x ∂μw := by
      apply integral_congr_ae
      exact hrep
    _ = ∫ x, ((hermitePoly n).eval x * (hermitePoly m).eval x) * wfun x := by
      rw [integral_wrt_wfun]
    _ = ipair n m := rfl
    _ = if n = m then hnormSq n else 0 := ipair_eq_ite n m

/-- 归一化后的 Hermite 向量，预期在 `L²(μw)` 中正交归一。 -/
def hermiteBasisVec (n : ℕ) : Lp ℝ 2 μw :=
  (Real.sqrt (hnormSq n))⁻¹ • hermiteLp n

lemma hermiteBasisVec_orthonormal : Orthonormal ℝ hermiteBasisVec := by
  rw [orthonormal_iff_ite]
  intro n m
  unfold hermiteBasisVec
  rw [inner_smul_left, inner_smul_right, inner_hermiteLp]
  simp only [RCLike.conj_to_real]
  by_cases h : n = m
  · subst h
    simp only [ite_true]
    have hpos : 0 < hnormSq n := hnormSq_pos n
    have hs : Real.sqrt (hnormSq n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]
    rw [Real.sq_sqrt hpos.le]
  · rw [ite_eq_right h]
    simp [h]

lemma memLp_poly_eval (p : Polynomial ℝ) :
    MemLp (fun x : ℝ => p.eval x) 2 μw := by
  rw [memLp_two_iff_integrable_sq]
  · rw [integrable_muw_iff]
    have h := integrable_poly_mul_wfun (p * p)
    have hcongr : (fun x : ℝ => (p.eval x) ^ 2 * wfun x)
        = fun x : ℝ => (p * p).eval x * wfun x := by
      funext x
      rw [Polynomial.eval_mul]
      ring
    rw [hcongr]
    exact h
  · exact (Polynomial.continuous p).aestronglyMeasurable

lemma integrable_poly_mul_lp (p : Polynomial ℝ) (x : Lp ℝ 2 μw) :
    Integrable (fun y : ℝ => p.eval y * (x : ℝ → ℝ) y) μw := by
  have hp : MemLp (fun y : ℝ => p.eval y) 2 μw := memLp_poly_eval p
  have hx : MemLp (x : ℝ → ℝ) 2 μw := Lp.memLp x
  exact hp.integrable_mul hx

lemma inner_hermiteLp_right (n : ℕ) (x : Lp ℝ 2 μw) :
    inner ℝ (hermiteLp n) x
      = ∫ y, (hermitePoly n).eval y * (x : ℝ → ℝ) y ∂μw := by
  have hrep : (fun y : ℝ => inner ℝ ((hermiteLp n : ℝ → ℝ) y)
      ((x : ℝ → ℝ) y))
      =ᵐ[μw] fun y : ℝ => (hermitePoly n).eval y * (x : ℝ → ℝ) y := by
    unfold hermiteLp
    filter_upwards [MemLp.coeFn_toLp (memLp_hermitePoly n)] with y hy
    rw [hy]
    simp [RCLike.inner_apply, mul_comm]
  rw [L2.inner_def]
  apply integral_congr_ae
  exact hrep

lemma integral_poly_mul_lp_eq_zero {x : Lp ℝ 2 μw}
    (hx : ∀ n, inner ℝ (hermiteLp n) x = 0) (p : Polynomial ℝ) :
    (∫ y, p.eval y * (x : ℝ → ℝ) y ∂μw) = 0 := by
  let d : ℕ := p.natDegree
  obtain ⟨a, -, hsum⟩ := exists_hermite_expansion d p le_rfl
  have hp_eval : ∀ y : ℝ, p.eval y
      = ∑ j ∈ Finset.range (d + 1), a j * (hermitePoly j).eval y := by
    intro y
    rw [hsum]
    rw [Polynomial.eval_finsetSum]
    simp [eval_mul, eval_C]
  have hfun : (fun y : ℝ => p.eval y * (x : ℝ → ℝ) y)
      = fun y : ℝ => ∑ j ∈ Finset.range (d + 1),
          a j * ((hermitePoly j).eval y * (x : ℝ → ℝ) y) := by
    funext y
    rw [hp_eval y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfun]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j hj
    rw [integral_const_mul]
    rw [← inner_hermiteLp_right j x, hx j]
    ring
  · intro j hj
    exact (integrable_poly_mul_lp (hermitePoly j) x).const_mul (a j)

lemma integral_pow_mul_lp_eq_zero {x : Lp ℝ 2 μw}
    (hx : ∀ n, inner ℝ (hermiteLp n) x = 0) (k : ℕ) :
    (∫ y : ℝ, y ^ k * (x : ℝ → ℝ) y ∂μw) = 0 := by
  have h := integral_poly_mul_lp_eq_zero hx (Polynomial.X ^ k)
  simpa [Polynomial.eval_pow] using h

lemma integral_complex_poly_mul_lp_eq_zero {x : Lp ℝ 2 μw}
    (hx : ∀ n, inner ℝ (hermiteLp n) x = 0) (p : Polynomial ℂ) :
    (∫ y : ℝ, p.eval (y : ℂ) * ((x : ℝ → ℝ) y : ℂ) ∂μw) = 0 := by
  have hfun : (fun y : ℝ => p.eval (y : ℂ) * ((x : ℝ → ℝ) y : ℂ))
      = fun y : ℝ => ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (((y ^ k * (x : ℝ → ℝ) y : ℝ) : ℂ)) := by
    funext y
    rw [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [hfun]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k hk
    rw [integral_const_mul]
    have hreal : Integrable (fun y : ℝ => y ^ k * (x : ℝ → ℝ) y) μw := by
      have h := integrable_poly_mul_lp (Polynomial.X ^ k) x
      simpa [Polynomial.eval_pow] using h
    have hzero : (∫ y : ℝ, Complex.ofReal (y ^ k * (x : ℝ → ℝ) y) ∂μw) = 0 := by
      have hcast : (∫ y : ℝ, Complex.ofReal (y ^ k * (x : ℝ → ℝ) y) ∂μw)
          = Complex.ofReal (∫ y : ℝ, y ^ k * (x : ℝ → ℝ) y ∂μw) :=
        integral_ofReal
      rw [hcast, integral_pow_mul_lp_eq_zero hx k]
      simp
    rw [hzero, mul_zero]
  · intro k hk
    have hreal : Integrable (fun y : ℝ => y ^ k * (x : ℝ → ℝ) y) μw := by
      have h := integrable_poly_mul_lp (Polynomial.X ^ k) x
      simpa [Polynomial.eval_pow] using h
    exact hreal.ofReal.const_mul (p.coeff k)

lemma integrable_exp_abs_muw (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * |x|)) μw := by
  rw [integrable_muw_iff]
  have hbound : Integrable (fun x : ℝ => Real.exp (a ^ 2) * Real.exp (-(1 / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (Real.exp (a ^ 2))
  refine hbound.mono' ?_ ?_
  · have hcont : Continuous (fun x : ℝ => Real.exp (a * |x|) * wfun x) := by
      unfold wfun
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with x
    have hnonneg : 0 ≤ Real.exp (a * |x|) * wfun x :=
      mul_nonneg (Real.exp_pos _).le (wfun_pos x).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hineq : a * |x| - x ^ 2 / 2 ≤ a ^ 2 - (1 / 4) * x ^ 2 := by
      have hsq : 0 ≤ (a - |x| / 2) ^ 2 := sq_nonneg _
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [hsq, habs]
    have heq : Real.exp (a * |x|) * wfun x
        = Real.exp (a * |x| - x ^ 2 / 2) := by
      rw [wfun, ← Real.exp_add]
      congr 1
      ring
    have hrhs : Real.exp (a ^ 2 - (1 / 4) * x ^ 2)
        = Real.exp (a ^ 2) * Real.exp (-(1 / 4) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq, ← hrhs]
    exact Real.exp_le_exp.mpr hineq

lemma memLp_exp_abs_muw (a : ℝ) :
    MemLp (fun x : ℝ => Real.exp (a * |x|)) 2 μw := by
  rw [memLp_two_iff_integrable_sq]
  · convert integrable_exp_abs_muw (2 * a) using 1
    funext x
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (a * |x|))).aestronglyMeasurable

def expITaylorPoly (t : ℝ) (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range N,
    C (((t : ℂ) * Complex.I) ^ k / ((k.factorial : ℕ) : ℂ)) * X ^ k

lemma eval_expITaylorPoly (t : ℝ) (N : ℕ) (x : ℝ) :
    (expITaylorPoly t N).eval (x : ℂ)
      = ∑ k ∈ Finset.range N,
          (((t : ℂ) * Complex.I * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ)) := by
  unfold expITaylorPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_pow]
  ring

lemma hasSum_exp_div (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / ((n.factorial : ℕ) : ℂ)) (Complex.exp z) := by
  have h1 : NormedSpace.exp z
      = ∑' n : ℕ, z ^ n / ((n.factorial : ℕ) : ℂ) :=
    congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) z
  have h2 : Complex.exp z = NormedSpace.exp z := congrFun Complex.exp_eq_exp_ℂ z
  have htsum : (∑' n : ℕ, z ^ n / ((n.factorial : ℕ) : ℂ)) = Complex.exp z :=
    (h2.trans h1).symm
  have hs := (NormedSpace.expSeries_div_summable z).hasSum
  rwa [htsum] at hs

lemma tendsto_expITaylorPoly (t : ℝ) (x : ℝ) :
    Tendsto (fun N : ℕ => (expITaylorPoly t N).eval (x : ℂ)) atTop
      (𝓝 (Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)))) := by
  have hser := (hasSum_exp_div (((t : ℂ) * Complex.I) * (x : ℂ))).tendsto_sum_nat
  have heq : (fun N : ℕ => (expITaylorPoly t N).eval (x : ℂ))
      = fun N : ℕ => ∑ k ∈ Finset.range N,
          ((((t : ℂ) * Complex.I) * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ)) := by
    funext N
    rw [eval_expITaylorPoly]
  rw [heq]
  exact hser

lemma norm_expITaylorPoly_le (t : ℝ) (N : ℕ) (x : ℝ) :
    ‖(expITaylorPoly t N).eval (x : ℂ)‖ ≤ Real.exp (|t| * |x|) := by
  rw [eval_expITaylorPoly]
  have hsum_bound :
      ‖∑ k ∈ Finset.range N,
          (((t : ℂ) * Complex.I * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ))‖
        ≤ ∑ k ∈ Finset.range N,
          ‖(((t : ℂ) * Complex.I * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ))‖ :=
    norm_sum_le _ _
  have hnorm_sum :
      (∑ k ∈ Finset.range N,
          ‖(((t : ℂ) * Complex.I * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ))‖)
        = ∑ k ∈ Finset.range N, (|t| * |x|) ^ k / (k.factorial : ℝ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [norm_div, Complex.norm_pow, Complex.norm_natCast]
    have hz : ‖(t : ℂ) * Complex.I * (x : ℂ)‖ = |t| * |x| := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real]
      simp [Real.norm_eq_abs]
    rw [hz]
  calc
    ‖∑ k ∈ Finset.range N,
        (((t : ℂ) * Complex.I * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ))‖
        ≤ ∑ k ∈ Finset.range N,
            ‖(((t : ℂ) * Complex.I * (x : ℂ)) ^ k / ((k.factorial : ℕ) : ℂ))‖ := hsum_bound
    _ = ∑ k ∈ Finset.range N, (|t| * |x|) ^ k / (k.factorial : ℝ) := hnorm_sum
    _ ≤ Real.exp (|t| * |x|) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg (abs_nonneg t) (abs_nonneg x)) N

lemma gaussian_fourier_integral_eq_zero {x : Lp ℝ 2 μw}
    (hx : ∀ n, inner ℝ (hermiteLp n) x = 0) (t : ℝ) :
    (∫ y : ℝ, Complex.exp (((t : ℂ) * Complex.I) * (y : ℂ))
        * ((x : ℝ → ℝ) y : ℂ) ∂μw) = 0 := by
  have hbound_int : Integrable
      (fun y : ℝ => |(x : ℝ → ℝ) y| * Real.exp (|t| * |y|)) μw := by
    have hgabs : MemLp (fun y : ℝ => |(x : ℝ → ℝ) y|) 2 μw :=
      (Lp.memLp x).abs
    have he : MemLp (fun y : ℝ => Real.exp (|t| * |y|)) 2 μw :=
      memLp_exp_abs_muw (|t|)
    exact hgabs.integrable_mul he
  have hFmeas : ∀ N : ℕ,
      AEStronglyMeasurable (fun y : ℝ =>
        (expITaylorPoly t N).eval (y : ℂ) * ((x : ℝ → ℝ) y : ℂ)) μw := by
    intro N
    have hTcont : Continuous (fun y : ℝ => (expITaylorPoly t N).eval (y : ℂ)) :=
      (Polynomial.continuous (expITaylorPoly t N)).comp Complex.continuous_ofReal
    have hTmeas : AEStronglyMeasurable
        (fun y : ℝ => (expITaylorPoly t N).eval (y : ℂ)) μw :=
      hTcont.aestronglyMeasurable
    have hgmeas : AEStronglyMeasurable
        (fun y : ℝ => ((x : ℝ → ℝ) y : ℂ)) μw :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x)
    exact hTmeas.mul hgmeas
  have h_bound : ∀ N : ℕ, ∀ᵐ y : ℝ ∂μw,
      ‖(expITaylorPoly t N).eval (y : ℂ) * ((x : ℝ → ℝ) y : ℂ)‖
        ≤ |(x : ℝ → ℝ) y| * Real.exp (|t| * |y|) := by
    intro N
    filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_expITaylorPoly_le t N y) (abs_nonneg _)
  have h_lim : ∀ᵐ y : ℝ ∂μw,
      Tendsto (fun N : ℕ => (expITaylorPoly t N).eval (y : ℂ)
          * ((x : ℝ → ℝ) y : ℂ)) atTop
        (𝓝 (Complex.exp (((t : ℂ) * Complex.I) * (y : ℂ))
          * ((x : ℝ → ℝ) y : ℂ))) := by
    filter_upwards with y
    exact (tendsto_expITaylorPoly t y).mul tendsto_const_nhds
  have htend := tendsto_integral_of_dominated_convergence
    (bound := fun y : ℝ => |(x : ℝ → ℝ) y| * Real.exp (|t| * |y|))
    hFmeas hbound_int h_bound h_lim
  have hzero_seq : (fun N : ℕ => ∫ y : ℝ,
      (expITaylorPoly t N).eval (y : ℂ) * ((x : ℝ → ℝ) y : ℂ) ∂μw)
        = fun _ : ℕ => (0 : ℂ) := by
    funext N
    exact integral_complex_poly_mul_lp_eq_zero hx (expITaylorPoly t N)
  have htend0 : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop
      (𝓝 (∫ y : ℝ, Complex.exp (((t : ℂ) * Complex.I) * (y : ℂ))
        * ((x : ℝ → ℝ) y : ℂ) ∂μw)) := by
    simpa [hzero_seq] using htend
  exact tendsto_nhds_unique htend0 tendsto_const_nhds

/-- `e^{i t x}`，写成实变量的复值函数。 -/
def expChar (t : ℝ) : ℝ → ℂ :=
  fun y : ℝ => Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)

lemma expChar_norm (t y : ℝ) : ‖expChar t y‖ = 1 := by
  unfold expChar
  exact Complex.norm_exp_ofReal_mul_I (t * y)

lemma expChar_continuous (t : ℝ) : Continuous (expChar t) := by
  unfold expChar
  fun_prop

lemma eq_zero_of_forall_inner_hermiteLp_eq_zero {x : Lp ℝ 2 μw}
    (hx : ∀ n, inner ℝ (hermiteLp n) x = 0) : x = 0 := by
  let g : ℝ → ℝ := (x : ℝ → ℝ)
  let gp : ℝ → ℝ := fun y => max (g y) 0
  let gn : ℝ → ℝ := fun y => max (-g y) 0
  let dp : ℝ → ENNReal := fun y => ENNReal.ofReal (gp y)
  let dn : ℝ → ENNReal := fun y => ENNReal.ofReal (gn y)
  let νp : Measure ℝ := μw.withDensity dp
  let νn : Measure ℝ := μw.withDensity dn
  have hg_mem : MemLp g 2 μw := Lp.memLp x
  have hg_int : Integrable g μw := hg_mem.integrable (by norm_num)
  have hint_abs : Integrable (fun y : ℝ => |g y|) μw := by
    have h := hg_int.norm
    simpa [Real.norm_eq_abs] using h
  have hgp_aem : AEMeasurable gp μw := by
    have hcont : Continuous (fun r : ℝ => max r 0) := by fun_prop
    exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x)).aemeasurable
  have hgn_aem : AEMeasurable gn μw := by
    have hcont : Continuous (fun r : ℝ => max (-r) 0) := by fun_prop
    exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x)).aemeasurable
  have hdp_aem : AEMeasurable dp μw :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgp_aem
  have hdn_aem : AEMeasurable dn μw :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgn_aem
  have hlin_abs : (∫⁻ y : ℝ, ENNReal.ofReal |g y| ∂μw) ≠ ⊤ := by
    have hlin : (∫⁻ y : ℝ, ENNReal.ofReal |g y| ∂μw)
        = ENNReal.ofReal (∫ y : ℝ, |g y| ∂μw) :=
      (ofReal_integral_eq_lintegral_ofReal hint_abs
        (ae_of_all _ fun y => abs_nonneg (g y))).symm
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have hfin_p_lin : (∫⁻ y : ℝ, dp y ∂μw) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hlin_abs
    apply lintegral_mono
    intro y
    exact ENNReal.ofReal_le_ofReal
      (max_le (le_abs_self (g y)) (abs_nonneg (g y)))
  have hfin_n_lin : (∫⁻ y : ℝ, dn y ∂μw) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hlin_abs
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    dsimp [gn]
    have h := max_le (le_abs_self (-g y)) (abs_nonneg (-g y))
    simpa [abs_neg] using h
  have : IsFiniteMeasure νp := isFiniteMeasure_withDensity hfin_p_lin
  have : IsFiniteMeasure νn := isFiniteMeasure_withDensity hfin_n_lin
  have hE_norm : ∀ (t y : ℝ), ‖expChar t y‖ = 1 := expChar_norm
  have hchar : charFun νp = charFun νn := by
    funext t
    have hgpE_meas : AEStronglyMeasurable
        (fun y : ℝ => Complex.ofReal (gp y) * expChar t y) μw := by
      have h1 : AEStronglyMeasurable (fun y : ℝ => Complex.ofReal (gp y)) μw :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hgp_aem.aestronglyMeasurable
      exact h1.mul (expChar_continuous t).aestronglyMeasurable
    have hgnE_meas : AEStronglyMeasurable
        (fun y : ℝ => Complex.ofReal (gn y) * expChar t y) μw := by
      have h1 : AEStronglyMeasurable (fun y : ℝ => Complex.ofReal (gn y)) μw :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hgn_aem.aestronglyMeasurable
      exact h1.mul (expChar_continuous t).aestronglyMeasurable
    have hgpE_int : Integrable
        (fun y : ℝ => Complex.ofReal (gp y) * expChar t y) μw := by
      refine hint_abs.mono' hgpE_meas ?_
      filter_upwards with y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm t y, mul_one,
        abs_of_nonneg (le_max_right (g y) 0)]
      exact max_le (le_abs_self (g y)) (abs_nonneg (g y))
    have hgnE_int : Integrable
        (fun y : ℝ => Complex.ofReal (gn y) * expChar t y) μw := by
      refine hint_abs.mono' hgnE_meas ?_
      filter_upwards with y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm t y, mul_one,
        abs_of_nonneg (le_max_right (-g y) 0)]
      have h := max_le (le_abs_self (-g y)) (abs_nonneg (-g y))
      simpa [abs_neg] using h
    have hFourier : (∫ y : ℝ, Complex.ofReal (g y) * expChar t y ∂μw) = 0 := by
      have h0 := gaussian_fourier_integral_eq_zero hx t
      rw [← h0]
      apply integral_congr_ae
      filter_upwards with y
      have harg : ((t : ℂ) * Complex.I) * (y : ℂ)
          = ((t * y : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg]
      simp [expChar, g, mul_comm]
    have hsplit : ∀ y : ℝ, g y = gp y - gn y := by
      intro y
      by_cases h : 0 ≤ g y
      · have hgp : gp y = g y := max_eq_left h
        have hgn : gn y = 0 := by
          dsimp [gn]
          exact max_eq_right (by linarith)
        rw [hgp, hgn]
        ring
      · have hle : g y ≤ 0 := le_of_not_ge h
        have hgp : gp y = 0 := by
          dsimp [gp]
          exact max_eq_right hle
        have hgn : gn y = -g y := by
          dsimp [gn]
          exact max_eq_left (by linarith)
        rw [hgp, hgn]
        ring
    have hdiff : ∀ y : ℝ, Complex.ofReal (g y) * expChar t y
        = Complex.ofReal (gp y) * expChar t y
          - Complex.ofReal (gn y) * expChar t y := by
      intro y
      rw [hsplit y]
      push_cast
      ring
    have hgp_eq_gn : (∫ y : ℝ, Complex.ofReal (gp y) * expChar t y ∂μw)
        = ∫ y : ℝ, Complex.ofReal (gn y) * expChar t y ∂μw := by
      have hsub : (∫ y : ℝ, Complex.ofReal (g y) * expChar t y ∂μw)
          = (∫ y : ℝ, Complex.ofReal (gp y) * expChar t y ∂μw)
            - (∫ y : ℝ, Complex.ofReal (gn y) * expChar t y ∂μw) := by
        rw [show (fun y : ℝ => Complex.ofReal (g y) * expChar t y)
            = fun y : ℝ => Complex.ofReal (gp y) * expChar t y
                - Complex.ofReal (gn y) * expChar t y by
          funext y
          exact hdiff y]
        exact integral_sub hgpE_int hgnE_int
      rw [hsub] at hFourier
      exact sub_eq_zero.mp hFourier
    have hchar_p : charFun νp t
        = ∫ y : ℝ, Complex.ofReal (gp y) * expChar t y ∂μw := by
      rw [charFun_apply]
      change (∫ y : ℝ, Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)
          ∂(μw.withDensity dp))
        = ∫ y : ℝ, Complex.ofReal (gp y) * expChar t y ∂μw
      rw [integral_withDensity_eq_integral_toReal_smul₀ hdp_aem
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [dp, gp]
      rw [ENNReal.toReal_ofReal (le_max_right (g y) 0)]
      simp [expChar]
    have hchar_n : charFun νn t
        = ∫ y : ℝ, Complex.ofReal (gn y) * expChar t y ∂μw := by
      rw [charFun_apply]
      change (∫ y : ℝ, Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)
          ∂(μw.withDensity dn))
        = ∫ y : ℝ, Complex.ofReal (gn y) * expChar t y ∂μw
      rw [integral_withDensity_eq_integral_toReal_smul₀ hdn_aem
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [dn, gn]
      rw [ENNReal.toReal_ofReal (le_max_right (-g y) 0)]
      simp [expChar]
    rw [hchar_p, hchar_n, hgp_eq_gn]
  have hνeq : νp = νn := Measure.ext_of_charFun hchar
  have hdens : dp =ᵐ[μw] dn :=
    (withDensity_eq_iff_of_sigmaFinite hdp_aem hdn_aem).mp hνeq
  have hmax_eq : gp =ᵐ[μw] gn := by
    filter_upwards [hdens] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (le_max_right (g y) 0)
      (le_max_right (-g y) 0)).mp hy
  have hgzero : g =ᵐ[μw] 0 := by
    filter_upwards [hmax_eq] with y hy
    by_cases h : 0 ≤ g y
    · have h1 : gp y = g y := max_eq_left h
      have h2 : gn y = 0 := by
        dsimp [gn]
        exact max_eq_right (by linarith)
      rw [h1, h2] at hy
      exact hy
    · have hle : g y ≤ 0 := le_of_not_ge h
      have h1 : gp y = 0 := by
        dsimp [gp]
        exact max_eq_right hle
      have h2 : gn y = -g y := by
        dsimp [gn]
        exact max_eq_left (by linarith)
      rw [h1, h2] at hy
      linarith
  have hgzero' : ((x : ℝ → ℝ)) =ᵐ[μw] (0 : ℝ → ℝ) := by
    simpa [g] using hgzero
  exact Lp.ext (hgzero'.trans (Lp.coeFn_zero ℝ 2 μw).symm)

/-! ## M7.3–M7.6：Hilbert 基、Parseval 与一般函数的 Poincaré 不等式 -/

/-- Hermite 正交系的闭包是全部 `L²(μw)`。 -/
theorem hermiteBasisVec_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range hermiteBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  apply eq_zero_of_forall_inner_hermiteLp_eq_zero
  intro n
  have hmem : hermiteBasisVec n ∈ Submodule.span ℝ (Set.range hermiteBasisVec) :=
    Submodule.subset_span ⟨n, rfl⟩
  have hxb : inner ℝ (hermiteBasisVec n) x = 0 := hx _ hmem
  unfold hermiteBasisVec at hxb
  rw [inner_smul_left] at hxb
  simp only [RCLike.conj_to_real] at hxb
  have hne : (Real.sqrt (hnormSq n))⁻¹ ≠ 0 := by
    exact inv_ne_zero (Real.sqrt_pos.mpr (hnormSq_pos n)).ne'
  exact (mul_eq_zero.mp hxb).resolve_left hne

/-- 归一化 Hermite 系给出的 `L²(μw)` Hilbert 基。 -/
def hermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 μw) :=
  HilbertBasis.mkOfOrthogonalEqBot hermiteBasisVec_orthonormal
    hermiteBasisVec_orthogonal_eq_bot

/-- Parseval 的单个系数项，用归一化基向量表示。 -/
lemma parseval_term_eq_basis (x : Lp ℝ 2 μw) (n : ℕ) :
    (inner ℝ (hermiteLp n) x) ^ 2 / hnormSq n
      = ‖inner ℝ (hermiteHilbertBasis n) x‖ ^ 2 := by
  have hb : hermiteHilbertBasis n = hermiteBasisVec n := by
    simp [hermiteHilbertBasis]
  rw [hb]
  simp only [hermiteBasisVec, inner_smul_left, RCLike.conj_to_real,
    Real.norm_eq_abs, sq_abs]
  have hH : 0 < hnormSq n := hnormSq_pos n
  rw [mul_pow, inv_pow, Real.sq_sqrt hH.le]
  field_simp [hH.ne']

/-- M7.3：Hermite–Parseval 恒等式。 -/
theorem parseval_hermite (x : Lp ℝ 2 μw) :
    (∑' n : ℕ, (inner ℝ (hermiteLp n) x) ^ 2 / hnormSq n) = ‖x‖ ^ 2 := by
  rw [← hermiteHilbertBasis.tsum_norm_inner_sq x]
  exact tsum_congr (parseval_term_eq_basis x)

lemma summable_parseval_hermite (x : Lp ℝ 2 μw) :
    Summable fun n : ℕ => (inner ℝ (hermiteLp n) x) ^ 2 / hnormSq n :=
  (hermiteHilbertBasis.summable_norm_inner_sq x).congr
    (fun n => (parseval_term_eq_basis x n).symm)

/-- `L²(μw)` 范数平方等于对测度 `μw` 的平方积分。 -/
lemma norm_sq_eq_integral_sq (x : Lp ℝ 2 μw) :
    ‖x‖ ^ 2 = ∫ y : ℝ, ((x : ℝ → ℝ) y) ^ 2 ∂μw := by
  rw [← real_inner_self_eq_norm_sq x, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  simp [sq]

/-- 零阶 Hermite 系数就是函数的均值积分。 -/
lemma mean_eq_inner_hermiteLp_zero (x : Lp ℝ 2 μw) :
    (∫ y : ℝ, (x : ℝ → ℝ) y ∂μw) = inner ℝ (hermiteLp 0) x := by
  rw [inner_hermiteLp_right 0 x]
  simp [hermitePoly]

/-- M7.3：方差的 Parseval 展开。 -/
theorem variance_parseval_hermite (x : Lp ℝ 2 μw) :
    (∫ y : ℝ, ((x : ℝ → ℝ) y) ^ 2 ∂μw)
        - (∫ y : ℝ, (x : ℝ → ℝ) y ∂μw) ^ 2 / Z
      = ∑' n : ℕ, (inner ℝ (hermiteLp (n + 1)) x) ^ 2 / hnormSq (n + 1) := by
  have hnorm := norm_sq_eq_integral_sq x
  have hsum := summable_parseval_hermite x
  have hzero : (inner ℝ (hermiteLp 0) x) ^ 2 / hnormSq 0
      = (∫ y : ℝ, (x : ℝ → ℝ) y ∂μw) ^ 2 / Z := by
    rw [← mean_eq_inner_hermiteLp_zero x]
    simp [hnormSq]
  rw [← hnorm, ← parseval_hermite x]
  rw [hsum.tsum_eq_zero_add, hzero]
  ring

/-- M7.4：谱移位形式的 Poincaré 不等式。 -/
theorem poincare_l2_spectral (x y : Lp ℝ 2 μw)
    (hxy : ∀ n : ℕ,
      inner ℝ (hermiteLp n) y = inner ℝ (hermiteLp (n + 1)) x) :
    (∫ z : ℝ, ((x : ℝ → ℝ) z) ^ 2 ∂μw)
        - (∫ z : ℝ, (x : ℝ → ℝ) z ∂μw) ^ 2 / Z ≤ ‖y‖ ^ 2 := by
  rw [variance_parseval_hermite x, ← parseval_hermite y]
  have hxsum : Summable fun n : ℕ =>
      (inner ℝ (hermiteLp (n + 1)) x) ^ 2 / hnormSq (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_parseval_hermite x)
  have hysum := summable_parseval_hermite y
  apply Summable.tsum_le_tsum ?_ hxsum hysum
  intro n
  rw [hxy n]
  have hnum : 0 ≤ (inner ℝ (hermiteLp (n + 1)) x) ^ 2 := sq_nonneg _
  have hle : hnormSq n ≤ hnormSq (n + 1) := by
    rw [hnormSq_succ n]
    nlinarith [hnormSq_pos n]
  exact div_le_div_of_nonneg_left hnum (hnormSq_pos n) hle

lemma inner_hermiteLp_toLp (n : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 μw) :
    inner ℝ (hermiteLp n) (hf.toLp f)
      = ∫ y : ℝ, (hermitePoly n).eval y * f y ∂μw := by
  rw [inner_hermiteLp_right]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

lemma integral_toLp {f : ℝ → ℝ} (hf : MemLp f 2 μw) :
    (∫ y : ℝ, (hf.toLp f : ℝ → ℝ) y ∂μw) = ∫ y : ℝ, f y ∂μw := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

lemma norm_sq_toLp {f : ℝ → ℝ} (hf : MemLp f 2 μw) :
    ‖hf.toLp f‖ ^ 2 = ∫ y : ℝ, (f y) ^ 2 ∂μw := by
  rw [norm_sq_eq_integral_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

/-- M7.5：一般函数的 Poincaré 不等式（以分部积分关系为假设）。 -/
theorem gaussian_poincare_general (f f' : ℝ → ℝ)
    (hf : MemLp f 2 μw) (hf' : MemLp f' 2 μw)
    (hibp : ∀ n : ℕ,
      (∫ y : ℝ, f' y * (hermitePoly n).eval y ∂μw)
        = ∫ y : ℝ, f y * (hermitePoly (n + 1)).eval y ∂μw) :
    (∫ x : ℝ, (f x) ^ 2 ∂μw) - (∫ x : ℝ, f x ∂μw) ^ 2 / Z
      ≤ ∫ x : ℝ, (f' x) ^ 2 ∂μw := by
  let x : Lp ℝ 2 μw := hf.toLp f
  let y : Lp ℝ 2 μw := hf'.toLp f'
  have hxy : ∀ n : ℕ,
      inner ℝ (hermiteLp n) y = inner ℝ (hermiteLp (n + 1)) x := by
    intro n
    rw [show y = hf'.toLp f' from rfl, inner_hermiteLp_toLp n hf',
      inner_hermiteLp_toLp (n + 1) hf]
    calc
      (∫ z : ℝ, (hermitePoly n).eval z * f' z ∂μw)
          = ∫ z : ℝ, f' z * (hermitePoly n).eval z ∂μw := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = ∫ z : ℝ, f z * (hermitePoly (n + 1)).eval z ∂μw := hibp n
      _ = ∫ z : ℝ, (hermitePoly (n + 1)).eval z * f z ∂μw := by
        apply integral_congr_ae
        filter_upwards with z
        ring
  have h := poincare_l2_spectral x y hxy
  have hny : ‖y‖ ^ 2 = ∫ z : ℝ, (f' z) ^ 2 ∂μw := norm_sq_toLp hf'
  have hix : (∫ z : ℝ, (x : ℝ → ℝ) z ∂μw) = ∫ z : ℝ, f z ∂μw := integral_toLp hf
  have hsx : (∫ z : ℝ, ((x : ℝ → ℝ) z) ^ 2 ∂μw)
      = ∫ z : ℝ, (f z) ^ 2 ∂μw := by
    rw [← norm_sq_eq_integral_sq x, norm_sq_toLp hf]
  rw [← hsx, ← hny, ← hix]
  exact h

/-- M7.6 的积分分部恒等式。 -/
lemma integral_deriv_mul_hermite_eq (f : ℝ → ℝ)
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (deriv f x) x)
    (hf : MemLp f 2 μw) (hf' : MemLp (deriv f) 2 μw)
    (hbot : ∀ n : ℕ,
      Tendsto (fun x : ℝ => f x * (hermitePoly n).eval x * wfun x) atBot (𝓝 0))
    (htop : ∀ n : ℕ,
      Tendsto (fun x : ℝ => f x * (hermitePoly n).eval x * wfun x) atTop (𝓝 0))
    (n : ℕ) :
    (∫ x : ℝ, deriv f x * (hermitePoly n).eval x ∂μw)
      = ∫ x : ℝ, f x * (hermitePoly (n + 1)).eval x ∂μw := by
  have hμ1 : Integrable (fun x : ℝ => deriv f x * (hermitePoly n).eval x) μw :=
    hf'.integrable_mul (memLp_hermitePoly n)
  have hμ2 : Integrable (fun x : ℝ => f x * (hermitePoly (n + 1)).eval x) μw :=
    hf.integrable_mul (memLp_hermitePoly (n + 1))
  have h1vol : Integrable
      (fun x : ℝ => deriv f x * (hermitePoly n).eval x * wfun x) volume :=
    (integrable_muw_iff (fun x : ℝ => deriv f x * (hermitePoly n).eval x)).mp hμ1
  have h2vol : Integrable
      (fun x : ℝ => f x * (hermitePoly (n + 1)).eval x * wfun x) volume :=
    (integrable_muw_iff (fun x : ℝ => f x * (hermitePoly (n + 1)).eval x)).mp hμ2
  have hF'_int : Integrable
      (fun x : ℝ => (deriv f x * (hermitePoly n).eval x
        - f x * (hermitePoly (n + 1)).eval x) * wfun x) volume := by
    have hsub := h1vol.sub h2vol
    convert hsub using 1
    funext x
    simp only [Pi.sub_apply]
    ring
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => f y * (hermitePoly n).eval y * wfun y)
        ((deriv f x * (hermitePoly n).eval x
          - f x * (hermitePoly (n + 1)).eval x) * wfun x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => f y * (hermitePoly n).eval y)
        (deriv f x * (hermitePoly n).eval x
          + f x * (derivative (hermitePoly n)).eval x) x :=
      (hf_deriv x).mul (hermitePoly_eval_hasDerivAt (hermitePoly n) x)
    have h2 := h1.mul (hasDerivAt_wfun x)
    have hpt := eval_derivative_sub_X_mul n x
    convert h2 using 1
    symm
    calc
      (deriv f x * (hermitePoly n).eval x
          + f x * (derivative (hermitePoly n)).eval x) * wfun x
          + f x * (hermitePoly n).eval x * (-x * wfun x)
          = (deriv f x * (hermitePoly n).eval x
              + f x * ((derivative (hermitePoly n)).eval x
                - x * (hermitePoly n).eval x)) * wfun x := by ring
      _ = (deriv f x * (hermitePoly n).eval x
            - f x * (hermitePoly (n + 1)).eval x) * wfun x := by
        rw [hpt]
        ring
  have hzero : (∫ x : ℝ, (deriv f x * (hermitePoly n).eval x
      - f x * (hermitePoly (n + 1)).eval x) * wfun x) = 0 := by
    have hmain := integral_of_hasDerivAt_of_tendsto hF_deriv hF'_int
      (hbot n) (htop n)
    simpa using hmain
  have hzero' : (∫ x : ℝ, deriv f x * (hermitePoly n).eval x * wfun x)
      - (∫ x : ℝ, f x * (hermitePoly (n + 1)).eval x * wfun x) = 0 := by
    have hconv : (∫ x : ℝ, (deriv f x * (hermitePoly n).eval x * wfun x)
        - (f x * (hermitePoly (n + 1)).eval x * wfun x)) = 0 := by
      have hcongr : (∫ x : ℝ, (deriv f x * (hermitePoly n).eval x * wfun x)
          - (f x * (hermitePoly (n + 1)).eval x * wfun x))
          = ∫ x : ℝ, (deriv f x * (hermitePoly n).eval x
              - f x * (hermitePoly (n + 1)).eval x) * wfun x := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      rw [hcongr, hzero]
    rw [integral_sub h1vol h2vol] at hconv
    exact hconv
  rw [integral_wrt_wfun, integral_wrt_wfun]
  exact sub_eq_zero.mp hzero'

/-- M7.6：在边界项消失的光滑版本。 -/
theorem gaussian_poincare_general_smooth (f : ℝ → ℝ)
    (hf : MemLp f 2 μw)
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (deriv f x) x)
    (hf' : MemLp (deriv f) 2 μw)
    (hbot : ∀ n : ℕ,
      Tendsto (fun x : ℝ => f x * (hermitePoly n).eval x * wfun x) atBot (𝓝 0))
    (htop : ∀ n : ℕ,
      Tendsto (fun x : ℝ => f x * (hermitePoly n).eval x * wfun x) atTop (𝓝 0)) :
    (∫ x : ℝ, (f x) ^ 2 ∂μw) - (∫ x : ℝ, f x ∂μw) ^ 2 / Z
      ≤ ∫ x : ℝ, (deriv f x) ^ 2 ∂μw := by
  apply gaussian_poincare_general f (deriv f) hf hf'
  intro n
  exact integral_deriv_mul_hermite_eq f hf_deriv hf hf' hbot htop n
