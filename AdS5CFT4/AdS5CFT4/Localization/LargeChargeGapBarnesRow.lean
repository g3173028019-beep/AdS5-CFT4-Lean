import AdS5CFT4.Localization.LargeChargeGapLoss
import AdS5CFT4.Localization.LargeChargeBarnesMode
/-! Actual arbitrary-rank joint heavy Cartan/positive Schwinger
measure for the true Barnes curvature. The already verified
single-mode Fourier-Laplace transform is applied before taking
any heavy-state limits. -/
noncomputable section
open Real Finset MeasureTheory Filter Set
namespace AdS5CFT4.Localization.LargeChargeGap
open MassKernel LargeChargeRadial
abbrev halfLine:Measure ℝ:=volume.restrict (Ioi (0:ℝ))
def gammaWeight(n t:ℝ):ℝ:=modeWeight n t*t^2

theorem gamma_integrable{n:ℝ}(N:0<n):Integrable (gammaWeight n) halfLine:=by
  have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=(3:ℝ)) (by norm_num) (by norm_num) N
  simp only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one] at H
  have E(t:ℝ):gammaWeight n t=(2*n)*(t^3*exp (-n*t)):=by unfold gammaWeight modeWeight;ring
  rw [show gammaWeight n=(fun t:ℝ↦(2*n)*(t^3*exp (-n*t))) from funext E]
  exact H.const_mul _

theorem gamma_integral{n:ℝ}(N:0<n):(∫t,gammaWeight n t ∂halfLine)=12/n^3:=by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=n) (by norm_num) N
  norm_num at H
  have E(t:ℝ):gammaWeight n t=(2*n)*(t^3*exp (-n*t)):=by unfold gammaWeight modeWeight;ring
  simp_rw [E]
  rw [integral_const_mul]
  change (2*n)*(∫t in Ioi (0:ℝ),t^3*exp (-n*t))=_
  have J:(∫t in Ioi (0:ℝ),t^3*exp (-n*t))=6/n^4:=by
    simpa [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,
      Real.Gamma_nat_eq_factorial,div_eq_mul_inv,mul_comm] using H
  rw [J];field_simp [N.ne']
  ring

theorem arg_scale{N:ℕ}(c t:ℝ)(j:ℕ)(x:cartan N)(i k:Fin N):
    arg (c*t) j x i k=arg c j x i k*t:=by unfold arg;ring

theorem positive_first_scale{N:ℕ}(c t:ℝ)(j:ℕ)(x:cartan N):
    positiveMoment (c*t) j 1 x=positiveMoment c j 1 x*t^2:=by
  unfold positiveMoment
  rw [arg_moment,arg_moment]
  norm_num
  ring

def joint{N:ℕ}(m:ℕ)(c:ℝ)(j:ℕ)(z:cartan N×ℝ):ℝ:=
  modeWeight (p m) z.2*(density j z.1*deficit (c*z.2) j z.1)

theorem joint_integrable{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ):
    Integrable (joint (N:=N) m c j) ((weylMeasure N).prod halfLine):=by
  have I:Integrable (fun z:cartan N×ℝ↦positiveMoment c j 1 z.1*gammaWeight (p m) z.2)
      ((weylMeasure N).prod halfLine):=(positive_integrable N2 c j 1).mul_prod (gamma_integrable (p_pos m))
  have A0:Measurable (modeWeight (p m)):=by unfold modeWeight;fun_prop
  have A:Measurable (fun z:cartan N×ℝ↦modeWeight (p m) z.2):=A0.comp measurable_snd
  have B:Measurable (fun z:cartan N×ℝ↦density j z.1*deficit (c*z.2) j z.1):=by
    apply Measurable.mul ((density_meas j).comp measurable_fst)
    unfold deficit
    apply Finset.measurable_sum;intro i _
    apply Finset.measurable_sum;intro k _
    unfold arg
    fun_prop
  have M:Measurable (joint (N:=N) m c j):=A.mul B
  have T:∀ᵐt:ℝ ∂halfLine,0<t:=ae_restrict_mem measurableSet_Ioi
  have L:∀ᵐz:cartan N×ℝ ∂(weylMeasure N).prod halfLine,
      ‖joint m c j z‖≤positiveMoment c j 1 z.1*gammaWeight (p m) z.2:=by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae T] with z Z
    unfold joint gammaWeight
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg (p_pos m) Z) (loss_point N2 _ _ _).1)]
    have H:=(loss_point N2 (c*z.2) j z.1).2
    rw [positive_first_scale] at H
    exact (mul_le_mul_of_nonneg_left H (weight_nonneg (p_pos m) Z)).trans_eq (by ring)
  exact I.mono' M.aestronglyMeasurable L

def rowAverage(N m:ℕ)(c:ℝ)(j:ℕ):ℝ:=
  ∫x:cartan N,density j x*∑i:Fin N,∑k:Fin N,curvature m (arg c j x i k) ∂weylMeasure N

theorem joint_inner{N:ℕ}(m:ℕ)(c:ℝ)(j:ℕ)(x:cartan N):
    (∫t:ℝ,joint m c j (x,t) ∂halfLine)=
      density j x*∑i:Fin N,∑k:Fin N,curvature m (arg c j x i k):=by
  have E(t:ℝ):joint m c j (x,t)=density j x*∑i:Fin N,∑k:Fin N,modeIntegrand (p m) (arg c j x i k) t:=by
    unfold joint deficit modeIntegrand
    simp_rw [arg_scale,←mul_sum]
    ring
  simp_rw [E,integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun k _↦mode_integrable (p_pos m) _))]
  apply sum_congr rfl;intro i _
  rw [integral_finsetSum _ (fun k _↦mode_integrable (p_pos m) _)]
  simp_rw [←curvature_fourier]

theorem row_fubini{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ):
    rowAverage N m c j=∫t:ℝ,modeWeight (p m) t*loss N (c*t) j ∂halfLine:=by
  unfold rowAverage
  simp_rw [←joint_inner]
  have J:=integral_integral_swap (f:=fun (x:cartan N) (t:ℝ)↦joint m c j (x,t)) (joint_integrable N2 m c j)
  rw [J]
  apply integral_congr_ae
  filter_upwards with t
  change (∫x:cartan N,modeWeight (p m) t*(density j x*deficit (c*t) j x) ∂weylMeasure N)=_
  rw [integral_const_mul]
  rfl
#print axioms gamma_integral
#print axioms row_fubini
end AdS5CFT4.Localization.LargeChargeGap
