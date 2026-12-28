import AdS5CFT4.Localization.FermiPolynomialLimit
import AdS5CFT4.Localization.FermiPolynomialEnvelope

/-! # Actual macroscopic fugacity limit
For each fixed source and positive fugacity, the log of the actual
finite-rank Weyl generating polynomial divided by N converges to the
semicircle log-fugacity functional. There is no Gaussian eigenvalue
cutoff and the expectation/log distinction is quantitatively controlled. -/
open Real Set Filter MeasureTheory Finset Matrix Polynomial
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.FermiSpectrum

private theorem log_cont (u : ℝ) {y : ℝ} (hy : 0≤y) :
    Continuous (fun x ↦ logTest y (exp (sqrt u*x))) := by
  unfold logTest;fun_prop (disch := intro x;positivity)

private theorem target_mono (u : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous (fun x ↦ f (exp (sqrt u*x)))) (hg : Continuous (fun x ↦ g (exp (sqrt u*x))))
    (h : ∀ z∈Icc 0 (exp (2*sqrt u)), f z≤g z) : target u f≤target u g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ)≤1/(2*π))
  apply intervalIntegral.integral_mono_on (by norm_num : (-2:ℝ)≤2)
    (by apply Continuous.intervalIntegrable;exact (by fun_prop : Continuous (fun x : ℝ ↦ sqrt (4-x^2))).mul hf)
    (by apply Continuous.intervalIntegrable;exact (by fun_prop : Continuous (fun x : ℝ ↦ sqrt (4-x^2))).mul hg)
  intro x hx;apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact h _ ⟨(exp_pos _).le,exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx.2 (sqrt_nonneg u)])⟩

private theorem target_shift (u c : ℝ) (f : ℝ → ℝ) (hf : Continuous (fun x ↦ f (exp (sqrt u*x)))) :
    target u (fun x ↦ f x+c)=target u f+c := by
  have hi : IntervalIntegrable (fun x ↦ sqrt (4-x^2)*f (exp (sqrt u*x))) volume (-2) 2 :=
    ((by fun_prop : Continuous (fun x : ℝ ↦ sqrt (4-x^2))).mul hf).intervalIntegrable ..
  have oj := semicircle_mass
  unfold semicircle at oj
  simp only [mul_one] at oj
  unfold target semicircle
  simp only [mul_add]
  rw [intervalIntegral.integral_add hi (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_mul_const]
  rw [mul_add, ←mul_assoc,oj,one_mul]

theorem linear_planar_limit {u y : ℝ} (hu : 0≤u) (hy : 0≤y) :
    Tendsto (fun N : ℕ ↦ linear N (sqrt (u/N)) y/N) atTop (𝓝 (target u (logTest y))) := by
  rw [Metric.tendsto_nhds];intro ε hε
  obtain ⟨p,q,pq,sm⟩ := log_envelope (exp_pos (2*sqrt u)) hy (show 0<ε/8 by positivity)
  have bound (N : ℕ) (s : ℝ) : avg N s p.eval ≤ linear N s y/N ∧ linear N s y/N≤avg N s q.eval := by
    constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    · apply sum_le_sum;intro j _
      exact integral_mono (avg_poly_int N s j p) (rotated_log_int N s hy j) (fun x ↦
        mul_le_mul_of_nonneg_left (pq _ (exp_pos _).le).1 (sq_nonneg _))
    · apply sum_le_sum;intro j _
      exact integral_mono (rotated_log_int N s hy j) (avg_poly_int N s j q) (fun x ↦
        mul_le_mul_of_nonneg_left (pq _ (exp_pos _).le).2 (sq_nonneg _))
  have c_p : Continuous (fun x ↦ p.eval (exp (sqrt u*x))) := by fun_prop
  have c_q : Continuous (fun x ↦ q.eval (exp (sqrt u*x))) := by fun_prop
  have l := target_mono u c_p (log_cont u hy) (fun z hz ↦ (pq z hz.1).1)
  have h := target_mono u (log_cont u hy) c_q (fun z hz ↦ (pq z hz.1).2)
  have both := target_mono u c_q (c_p.add continuous_const) (fun z hz ↦ (by linarith [sm z hz] : q.eval z≤p.eval z+4*(ε/8)))
  rw [target_shift _ _ _ c_p] at both
  have lp := (polynomial_limit hu p).eventually (lt_mem_nhds (show target u p.eval-ε/8<target u p.eval by linarith))
  have hq := (polynomial_limit hu q).eventually (gt_mem_nhds (show target u q.eval<target u q.eval+ε/8 by linarith))
  filter_upwards [lp,hq] with N hn hN
  rw [Real.dist_eq,abs_lt]
  have z := bound N (sqrt (u/N));constructor <;> linarith [z.1,z.2]

theorem annealed_grand_limit {u y : ℝ} (hu : 0≤u) (hy : 0≤y) :
    Tendsto (fun N : ℕ ↦ annealed N (sqrt (u/N)) y/N) atTop (𝓝 (target u (logTest y))) := by
  have V : Tendsto (fun N : ℕ ↦ (annealed N (sqrt (u/N)) y-linear N (sqrt (u/N)) y)/N) atTop (𝓝 0) := by
    have T := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (y^2*(4*u*exp (6*u)))
    simp only [mul_zero] at T
    apply squeeze_zero' _ _ T
    · filter_upwards [eventually_ge_atTop 1] with N h using (annealed_planar_gap h hu hy).1
    · filter_upwards [eventually_ge_atTop 1] with N h;exact (annealed_planar_gap h hu hy).2.trans_eq (by ring)
  have H := V.add (linear_planar_limit hu hy)
  simp only [zero_add] at H
  exact H.congr fun N ↦ by ring

#print axioms annealed_grand_limit
end AdS5CFT4.Localization.FermiSpectrum
