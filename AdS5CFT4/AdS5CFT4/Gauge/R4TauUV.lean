import AdS5CFT4.Gauge.R4TauHorizon
import AdS5CFT4.Gauge.R4KappaUV
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! Real and imaginary response of the radial logarithmic derivative with a fixed counterterm convention. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter
open AdS5CFT4.Gauge.R4Current (f interior_f)
open AdS5CFT4.Gauge.R4Kappa (BA1 actual_BA1 bD)
open scoped Topology
def physicalSlope(γ ω u:ℝ):ℂ:=
  (γ:ℂ)*(bD u:ℂ)+Complex.I*(ω:ℂ)*(l1 u:ℂ)+(γ:ℂ)*Complex.I*(ω:ℂ)*(l11 u:ℂ)-
    (ω:ℂ)^2*(l2 u:ℂ)-(γ:ℂ)*(ω:ℂ)^2*(l21 u:ℂ)
def realSlope(γ p u:ℝ):ℝ:=γ*bD u-p*l2 u-γ*p*l21 u
theorem actual_physical_real(γ ω u:ℝ):(physicalSlope γ ω u).re=realSlope γ (ω^2) u:=by
  unfold physicalSlope realSlope
  simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,pow_two]
theorem actual_physical_imag(γ ω u:ℝ):(physicalSlope γ ω u).im=ω*(l1 u+γ*l11 u):=by
  unfold physicalSlope
  simp [Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,pow_two] <;>ring
def Aw(u:ℝ):ℝ:= -22*u^4
def Bw(u:ℝ):ℝ:= -96*u^4
def BAω(u:ℝ):ℝ:=Bw u-Aw u
def radialWeight(γ p u:ℝ):ℝ:= -wt u+γ*BA1 u+γ*p*BAω u
def radialReal(γ p u:ℝ):ℝ:=radialWeight γ p u*realSlope γ p u
def radialP(γ u:ℝ):ℝ:=(-wt u+γ*BA1 u)*(-l2 u-γ*l21 u)+γ*BAω u*(γ*bD u)
theorem actual_radial_p_jet(γ u:ℝ):HasDerivAt (fun p=>radialReal γ p u) (radialP γ u) 0:=by
  have A:HasDerivAt (fun p=>radialWeight γ p u) (γ*BAω u) 0:=by
    unfold radialWeight
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (γ*BAω u)).const_add (-wt u+γ*BA1 u)) using 1 <;>first | rfl | (funext t;ring) | ring
  have B:HasDerivAt (fun p=>realSlope γ p u) (-l2 u-γ*l21 u) 0:=by
    unfold realSlope
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (-l2 u-γ*l21 u)).const_add (γ*bD u)) using 1 <;>first | rfl | (funext t;ring) | ring
  apply (A.fun_mul B).congr_deriv
  unfold radialP radialWeight realSlope
  norm_num
  ring
theorem actual_radial_gamma_jet( u:ℝ):
    radialP 0 u=wt u*l2 u ∧
    HasDerivAt (fun γ=>radialP γ u) (wt u*l21 u-BA1 u*l2 u) 0:=by
  constructor
  · simp [radialP]
  · have A:=((hasDerivAt_id' (0:ℝ)).mul_const (BA1 u)).const_add (-wt u)
    have B:=((hasDerivAt_id' (0:ℝ)).mul_const (-l21 u)).const_add (-l2 u)
    have C:=((hasDerivAt_id' (0:ℝ)).mul_const (BAω u)).fun_mul ((hasDerivAt_id' (0:ℝ)).mul_const (bD u))
    convert (A.fun_mul B).add C using 1
    · funext γ;unfold radialP;simp only [Pi.add_apply];ring
    · norm_num;ring
theorem base_UV_finite:
    Tendsto (fun u=>radialP 0 u+1/u) (𝓝[>] (0:ℝ)) (𝓝 (1-log 2)):=by
  have E:ContinuousAt (fun u:ℝ=>log (1+u)+1-log 2) 0:=by fun_prop (disch:=norm_num)
  have T:Tendsto (fun u:ℝ=>log (1+u)+1-log 2) (𝓝[>] 0) (𝓝 (1-log 2)):=by
    simpa using E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
  rw [(actual_radial_gamma_jet u).1,actual_l2_flux ⟨up,uh⟩]
  unfold flux2;ring
theorem actual_mixed_UV_finite:
    Tendsto (fun u=>deriv (fun γ=>radialP γ u) 0) (𝓝[>] (0:ℝ)) (𝓝 (995/2-165*log 2)):=by
  have C:ContinuousAt (fun u=>flux21 u-BA1 u*(n2 u/f u)) 0:=by
    have A:ContinuousAt flux21 0:=(actual_flux21_jet (by norm_num:(-1:ℝ)<0)).continuousAt
    have B:ContinuousAt BA1 0:=by unfold BA1 AdS5CFT4.Gauge.R4Kappa.A1 AdS5CFT4.Gauge.R4Kappa.B1;fun_prop
    have N:ContinuousAt n2 0:=by unfold n2;fun_prop (disch:=norm_num)
    have F:ContinuousAt f 0:=by unfold f;fun_prop
    exact A.sub (B.mul (N.div F (by norm_num [f])))
  have E: flux21 0-BA1 0*(n2 0/f 0)=995/2-165*log 2:=by
    rw [actual_UV_primitive]
    norm_num [BA1,AdS5CFT4.Gauge.R4Kappa.A1,AdS5CFT4.Gauge.R4Kappa.B1]
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
  rw [(actual_radial_gamma_jet u).2.deriv,actual_l21_flux ⟨up,uh⟩,actual_l2_value ⟨up,uh⟩]
def radialIm(γ u:ℝ):ℝ:=(-wt u+γ*BA1 u)*(l1 u+γ*l11 u)
theorem actual_first_frequency_gamma(u:ℝ):
    HasDerivAt (fun γ=>radialIm γ u) (-wt u*l11 u+BA1 u*l1 u) 0:=by
  have A:=((hasDerivAt_id' (0:ℝ)).mul_const (BA1 u)).const_add (-wt u)
  have B:=((hasDerivAt_id' (0:ℝ)).mul_const (l11 u)).const_add (l1 u)
  apply (A.fun_mul B).congr_deriv
  norm_num;ring
theorem actual_first_frequency_base {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):radialIm 0 u= -1:=by
  unfold radialIm
  simp only [zero_mul,add_zero,neg_mul]
  rw [actual_l1_flux hu];rfl
theorem actual_first_frequency_UV:
    Tendsto (fun u=>deriv (fun γ=>radialIm γ u) 0) (𝓝[>] (0:ℝ)) (𝓝 (-180:ℝ)):=by
  have C:ContinuousAt (fun u=> -flux11 u+BA1 u*(u/f u)) 0:=by
    unfold flux11 BA1 AdS5CFT4.Gauge.R4Kappa.A1 AdS5CFT4.Gauge.R4Kappa.B1 f
    fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have H:(-flux11 0+BA1 0*(0/f 0))= -180:=by norm_num [flux11,f,BA1,AdS5CFT4.Gauge.R4Kappa.A1,AdS5CFT4.Gauge.R4Kappa.B1]
  change Tendsto _ _ (𝓝 (-flux11 0+BA1 0*(0/f 0))) at T
  rw [H] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
  rw [(actual_first_frequency_gamma u).deriv,neg_mul,actual_l11_flux ⟨up,uh⟩]
  rfl
def Cw(u:ℝ):ℝ:= -(104*u^3+872*u^5)/(4*f u)
def ct0(u:ℝ):ℝ:=1/(u*sqrt (f u))
def ct1(u:ℝ):ℝ:= -(15/2)*u*(3*u^4-5*u^2-5)/sqrt (f u)
theorem actual_Aw_jet(u:ℝ):HasDerivAt Aw (-88*u^3) u:=by
  convert (hasDerivAt_pow 4 u).const_mul (-22) using 1
  · rfl
  · ring
theorem actual_ct0_finite {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    ct0 u-1/u=u/(sqrt (f u)*(1+sqrt (f u))):=by
  have P:=interior_f hu
  have S:=Real.sq_sqrt P.le
  unfold ct0
  field_simp [hu.1.ne',(Real.sqrt_pos.mpr P).ne',show 1+sqrt (f u)≠0 by positivity]
  unfold f at S ⊢
  linear_combination -S
theorem actual_local_terms:
    Tendsto (fun u=>Cw u-deriv Aw u) (𝓝[>] (0:ℝ)) (𝓝 0)∧
    Tendsto (fun u=>ct0 u-1/u) (𝓝[>] (0:ℝ)) (𝓝 0)∧
    Tendsto ct1 (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:ContinuousAt (fun u=>Cw u+88*u^3) 0:=by unfold Cw f;fun_prop (disch:=norm_num)
  have D:ContinuousAt (fun u:ℝ=>u/(sqrt (f u)*(1+sqrt (f u)))) 0:=by unfold f;fun_prop (disch:=norm_num)
  have E:ContinuousAt ct1 0:=by unfold ct1 f;fun_prop (disch:=norm_num)
  refine ⟨?_,?_,?_⟩
  · have F:(fun u=>Cw u-deriv Aw u)=(fun u=>Cw u+88*u^3):=by funext u;rw [(actual_Aw_jet u).deriv];ring
    rw [F];simpa [Cw,f] using A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have T:Tendsto (fun u:ℝ=>u/(sqrt (f u)*(1+sqrt (f u)))) (𝓝[>] 0) (𝓝 0):=by
      simpa [f] using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
    exact (actual_ct0_finite ⟨up,uh⟩).symm
  · simpa [ct1,f] using E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
#print axioms actual_radial_p_jet
#print axioms actual_mixed_UV_finite
#print axioms actual_first_frequency_UV
#print axioms actual_local_terms
end AdS5CFT4.Gauge.R4Tau
