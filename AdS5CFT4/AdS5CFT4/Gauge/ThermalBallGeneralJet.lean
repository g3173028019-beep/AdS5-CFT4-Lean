import AdS5CFT4.Gauge.ThermalBallJacobi
import AdS5CFT4.Gauge.ThermalBallTrialLimit
/-! The actual quadratic Jacobi density for ANY fixed value and slope
of the infinitesimal polar shape, not just the selected polynomial.
At a fixed interior t the exact square-root rationalization and
exponential derivative prove the second area coefficient. The
quadratic variational theorem can thus use the original density.
No exchange with the endpoint integral for an arbitrary profile. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Filter Set
open scoped Topology
def generalLoad (m t v:ℝ):ℝ:=m*t^4*exp (4*m*v)
def generalMid (m t v d:ℝ):ℝ:=
  ((2*t*d+m*t^2*d^2)*exp (4*m*v)+(exp (4*m*v)-1)/m+t^4*exp (4*m*v))/
    (1-generalLoad m t v)
def generalQuad (m t v d:ℝ):ℝ:=(1-t^2)*(d^2+t^4*generalMid m t v d)
def generalQuad0 (t v d:ℝ):ℝ:=(1-t^2)*(d^2+t^4*(2*t*d+4*v+t^4))
theorem general_load_eq (m t v:ℝ):massLoad m t (m*v)=generalLoad m t v:=by
  unfold massLoad generalLoad
  rw [show 4*(m*v)=4*m*v by ring];ring
theorem generalG_exact {m t v d:ℝ} (hm:0<m) (h:generalLoad m t v<1):
    polarG m t (m*v) (m*d)=1+m*linCoeff t+m^2*generalQuad m t v d:=by
  rw [polarG,general_load_eq]
  unfold linCoeff generalQuad generalMid
  have A:1-generalLoad m t v≠0:=by linarith
  field_simp [hm.ne',A]
  unfold generalLoad
  ring
theorem general_quad_limit (t v d:ℝ):
    Tendsto (fun m:ℝ=>generalQuad m t v d) (𝓝[>] (0:ℝ)) (𝓝 (generalQuad0 t v d)):=by
  have M:Tendsto (fun m:ℝ=>m) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have J:HasDerivAt (fun m:ℝ=>exp (4*m*v)) (4*v) 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).const_mul 4).mul_const v).exp).congr_deriv
    simp
  have E:Tendsto (fun m:ℝ=>exp (4*m*v)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using J.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have S:Tendsto (fun m:ℝ=>(exp (4*m*v)-1)/m) (𝓝[>] (0:ℝ)) (𝓝 (4*v)):=by
    simpa only [zero_add,mul_zero,zero_mul,exp_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using J.tendsto_slope_zero_right
  have A:Tendsto (fun m:ℝ=>2*t*d+m*t^2*d^2) (𝓝[>] (0:ℝ)) (𝓝 (2*t*d)):=by
    simpa using ((M.mul_const (t^2)).mul_const (d^2)).const_add (2*t*d)
  have N:=((A.mul E).add S).add (E.const_mul (t^4))
  have D:Tendsto (fun m:ℝ=>1-m*t^4*exp (4*m*v)) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((M.mul_const (t^4)).mul E)
  have B:Tendsto (fun m:ℝ=>generalMid m t v d) (𝓝[>] (0:ℝ)) (𝓝 (2*t*d+4*v+t^4)):=by
    unfold generalMid generalLoad
    simpa only [mul_one,div_one,Pi.div_def] using N.div D one_ne_zero
  unfold generalQuad generalQuad0
  exact ((B.const_mul (t^4)).const_add (d^2)).const_mul (1-t^2)
theorem general_load_small (t v:ℝ):∀ᶠ m:ℝ in 𝓝[>] (0:ℝ), generalLoad m t v<1:=by
  have C:ContinuousAt (fun m:ℝ=>generalLoad m t v) 0:=by unfold generalLoad;fun_prop
  have H:Tendsto (fun m:ℝ=>generalLoad m t v) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [generalLoad] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact H.eventually (Iio_mem_nhds zero_lt_one)
theorem generalG_limit (t v d:ℝ):
    Tendsto (fun m:ℝ=>polarG m t (m*v) (m*d)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have M:Tendsto (fun m:ℝ=>m) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Z:Tendsto (fun m:ℝ=>1+m*linCoeff t+m^2*generalQuad m t v d) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using ((M.mul_const (linCoeff t)).const_add 1).add ((M.pow 2).mul (general_quad_limit t v d))
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin,general_load_small t v] with m hm hs
  exact (generalG_exact hm hs).symm
def generalResidual (m t v d:ℝ):ℝ:=
  generalQuad m t v d/(sqrt (polarG m t (m*v) (m*d))+1)-
    linCoeff t*(linCoeff t+m*generalQuad m t v d)/(2*(sqrt (polarG m t (m*v) (m*d))+1)^2)
theorem general_residual_limit (t v d:ℝ):
    Tendsto (fun m:ℝ=>generalResidual m t v d) (𝓝[>] (0:ℝ))
      (𝓝 (generalQuad0 t v d/2-(linCoeff t)^2/8)):=by
  have M:Tendsto (fun m:ℝ=>m) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have S:Tendsto (fun m:ℝ=>sqrt (polarG m t (m*v) (m*d))+1) (𝓝[>] (0:ℝ)) (𝓝 (2:ℝ)):=by
    have H:=(generalG_limit t v d).sqrt.add_const 1
    norm_num at H
    exact H
  have B:=general_quad_limit t v d
  have A:Tendsto (fun m:ℝ=>linCoeff t*(linCoeff t+m*generalQuad m t v d)) (𝓝[>] (0:ℝ)) (𝓝 ((linCoeff t)^2)):=by
    simpa only [zero_mul,add_zero,pow_two] using (((M.mul B).const_add (linCoeff t)).const_mul (linCoeff t))
  have E:Tendsto (fun m:ℝ=>linCoeff t*(linCoeff t+m*generalQuad m t v d)/(2*(sqrt (polarG m t (m*v) (m*d))+1)^2))
    (𝓝[>] (0:ℝ)) (𝓝 ((linCoeff t)^2/8)):=by
    convert A.div ((S.pow 2).const_mul 2) (by norm_num) using 1 <;> norm_num
  exact (B.div S (by norm_num)).sub E
theorem general_residual_identity {t m v d:ℝ} (ht:t∈Ioo (0:ℝ) 1) (hm:0<m) (hs:generalLoad m t v<1):
    (polarDensity m t (m*v) (m*d)-angularWeight t-m*firstDensity t)/m^2=
      angularWeight t*generalResidual m t v d:=by
  have P:0≤1-t^2:=(sqrt_pos.mp (ang_pos ht)).le
  have U:0≤generalLoad m t v:=by unfold generalLoad;positivity
  have G:1≤polarG m t (m*v) (m*d):=by
    rw [polarG,general_load_eq]
    linarith [mul_nonneg P (sq_nonneg (m*d)),
      mul_nonneg (mul_nonneg P (sq_nonneg (1+t*(m*d)))) (div_nonneg U (by linarith:0≤1-generalLoad m t v))]
  let S:=sqrt (polarG m t (m*v) (m*d))
  have Sp:0<S:=sqrt_pos.mpr (zero_lt_one.trans_le G)
  have S2:S^2=polarG m t (m*v) (m*d):=sq_sqrt (zero_le_one.trans G)
  have E:=generalG_exact (d:=d) hm hs
  have A:(S-1)*(S+1)=m*linCoeff t+m^2*generalQuad m t v d:=by nlinarith [S2,E]
  unfold polarDensity firstDensity generalResidual
  change (angularWeight t*S-angularWeight t-m*(angularWeight t*linCoeff t/2))/m^2=
    angularWeight t*(generalQuad m t v d/(S+1)-linCoeff t*(linCoeff t+m*generalQuad m t v d)/(2*(S+1)^2))
  field_simp [hm.ne',show S+1≠0 by positivity]
  linear_combination angularWeight t*(2*(S+1)-m*linCoeff t)*A
theorem general_second_density {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) (v d:ℝ):
    Tendsto (fun m:ℝ=>(polarDensity m t (m*v) (m*d)-angularWeight t-m*firstDensity t)/m^2)
      (𝓝[>] (0:ℝ)) (𝓝 (quadraticDensity t v d)):=by
  have F:angularWeight t*(generalQuad0 t v d/2-(linCoeff t)^2/8)=quadraticDensity t v d:=by
    unfold angularWeight generalQuad0 linCoeff quadraticDensity
    field_simp [ht.1.ne']
    have E:=ang_sq ht
    rw [show ang t^3=ang t*(ang t)^2 by ring,E]
    ring
  have H:=(general_residual_limit t v d).const_mul (angularWeight t)
  rw [F] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,general_load_small t v] with m hm hs
  exact (general_residual_identity ht hm hs).symm
#print axioms generalG_exact
#print axioms general_second_density
end AdS5CFT4.Gauge.ThermalBall

