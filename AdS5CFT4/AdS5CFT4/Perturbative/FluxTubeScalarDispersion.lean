import AdS5CFT4.Perturbative.FluxTubeScalarKernel
import AdS5CFT4.Perturbative.BFKLCharacteristic

/-! The real scalar light-ray Hamiltonian integral independently folds
to the odd thermal bands shared with the forward dipole kernel.
The reference value at zero momentum has the opposite sign to the
Regge intercept; this is an identity of measured kernels, not a
hypothesis equating their underlying physical observables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Set Filter
open scoped Topology

theorem baseline_integral : (∫t in Ioi (0:ℝ),1/(1+exp t))=log 2:=by
  let P:ℝ→ℝ:=fun t=> -log (1+exp (-t))
  have J (t:ℝ):HasDerivAt P (1/(1+exp t)) t:=by
    apply ((((hasDerivAt_id t).neg.exp.const_add 1).log (by dsimp;positivity)).neg).congr_deriv
    change -(exp (-t)* -1/(1+exp (-t)))=1/(1+exp t)
    rw [exp_neg];field_simp [(exp_pos _).ne'];ring
  have T:Tendsto P atTop (𝓝 0):=by
    have K:Tendsto (fun t:ℝ=>1+exp (-t)) atTop (𝓝 (1+0)):=tendsto_exp_neg_atTop_nhds_zero.const_add 1
    have F:=K.log (by norm_num)
    simpa only [P,add_zero,log_one,neg_zero] using F.neg
  have M:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun t _=>J t) (fun t _=>by positivity) T
  norm_num [P] at M ⊢;exact M

theorem fold_thermal(p:ℝ){t:ℝ}(T:0<t):
    foldDensity p t=4*(Regge.excess p t-1/(1+exp t)):=by
  have Q:0<exp t:=exp_pos _
  have E:1<exp t:=one_lt_exp_iff.mpr T
  have A:0<sinh t:=sinh_pos_iff.mpr T
  have M:exp t^2-1≠0:=by nlinarith [sq_nonneg (exp t-1)]
  unfold foldDensity Regge.excess
  rw [sinh_eq,exp_neg]
  field_simp [Q.ne',M,show exp t-1≠0 by linarith,show 1+exp t≠0 by positivity]
  <;>ring

theorem scalar_band_integral(p:ℝ):
    (∫t in Ioi 0,foldDensity p t)=4*((∑'n,Regge.band (Regge.oddFreq n) p)-log 2):=by
  have A:IntegrableOn (fun t=>1/(1+exp t)) (Ioi (0:ℝ)):=by
    apply Integrable.of_integral_ne_zero
    rw [baseline_integral]
    exact (log_pos (by norm_num)).ne'
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t T=>fold_thermal p T),
    integral_const_mul,integral_sub (Regge.measure_bands p).1 A,
    (Regge.measure_bands p).2,baseline_integral]

theorem actual_scalar_bands(g p:ℝ):
    gamma g p= -8*g^2*log 2+8*g^2*(∑'n,Regge.band (Regge.oddFreq n) p):=by
  unfold gamma;rw [scalar_band_integral];ring

theorem actual_kernel_bridge(g p:ℝ):gamma g p= -2*g^2*Regge.coeff p:=by
  rw [actual_scalar_bands,Regge.coeff];ring

theorem actual_minimum(g p:ℝ):gamma g 0≤gamma g p:=by
  rw [actual_scalar_bands,actual_scalar_bands]
  have N:0≤∑'n,Regge.band (Regge.oddFreq n) p:=tsum_nonneg (fun n=>Regge.band_nonneg (Regge.oddFreq_pos n) p)
  have E:(∑'n,Regge.band (Regge.oddFreq n) 0)=0:=by simp [Regge.band]
  rw [E];nlinarith [mul_nonneg (sq_nonneg g) N]

theorem actual_small_momentum(g p:ℝ):
    0≤(-8*g^2*log 2+7*g^2*Konishi.zeta 3*p^2)-gamma g p ∧
    (-8*g^2*log 2+7*g^2*Konishi.zeta 3*p^2)-gamma g p≤(31/4)*g^2*Konishi.zeta 5*p^4:=by
  obtain ⟨L,U⟩:=Regge.diffusion_error (p/2)
  rw [show 2*(p/2)=p by ring] at L U
  rw [actual_kernel_bridge]
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg g) L]
  · have A:=mul_le_mul_of_nonneg_left U (sq_nonneg g)
    nlinarith only [A]

#print axioms actual_scalar_bands
#print axioms actual_small_momentum
end AdS5CFT4.Perturbative.FluxTube
