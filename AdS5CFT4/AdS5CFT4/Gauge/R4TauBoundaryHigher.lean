import AdS5CFT4.Gauge.R4TauUVRegular
import AdS5CFT4.Gauge.R4TauUV
/-! Original Appendix A.5–A.6 higher derivative boundary
coefficients and Eq3.20 normalized ratios. All actual
terms vanish at the UV cutoff in this selected jet.
They were not discarded from the reduced original radial
equation. Independently check the unit counterterm's
cancellation versus the apparent half-factor in print. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter
open AdS5CFT4.Gauge.R4Current (f interior_f actual_f_jet)
open scoped Topology
def E1(γ u:ℝ):ℝ:=37*γ*u^5*(f u)^2
def ED(γ u:ℝ):ℝ:=37*γ*(5*u^4*(f u)^2-4*u^6*f u)
def F1(γ u:ℝ):ℝ:=2*γ*u^4*f u*(11-37*u^2)
def FD(γ u:ℝ):ℝ:=2*γ*((4*u^3*f u-2*u^5)*(11-37*u^2)-74*u^5*f u)
def p1(u:ℝ):ℝ:= -(u^2+1)/(u*f u)
def p0(z u:ℝ):ℝ:= -z^2/(u*(f u)^2)
theorem E_jet (γ u:ℝ):HasDerivAt (E1 γ) (ED γ u) u:=by
  have X:=(((hasDerivAt_pow 5 u).fun_mul ((actual_f_jet u).pow 2)).const_mul (37*γ))
  convert X using 1
  · funext t;unfold E1;simp only [Pi.pow_apply];ring
  · unfold ED
    norm_num <;>ring <;>simp
theorem F_jet (γ u:ℝ):HasDerivAt (F1 γ) (FD γ u) u:=by
  have X:=((((hasDerivAt_pow 4 u).fun_mul (actual_f_jet u)).fun_mul
    (((hasDerivAt_pow 2 u).const_mul 37).const_sub 11))).const_mul (2*γ)
  convert X using 1
  · funext t;unfold F1;ring
  · unfold FD;norm_num <;>ring <;>simp
theorem actual_Ep1 {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ:ℝ):
    E1 γ u*p1 u= -37*γ*u^4*f u*(u^2+1):=by
  unfold E1 p1
  field_simp [hu.1.ne',(interior_f hu).ne'] <;>ring
theorem actual_Ep0 {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    E1 γ u*p0 z u= -37*γ*u^4*z^2:=by
  unfold E1 p0
  field_simp [hu.1.ne',(interior_f hu).ne'] <;>ring
theorem actual_E_limit(γ:ℝ):Tendsto (E1 γ) (𝓝[>] 0) (𝓝 0):=by
  have J:ContinuousAt (E1 γ) 0:=by unfold E1 f;fun_prop
  simpa [E1] using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem actual_ED_limit(γ:ℝ):Tendsto (fun u=>deriv (E1 γ) u) (𝓝[>] 0) (𝓝 0):=by
  have J:ContinuousAt (ED γ) 0:=by unfold ED f;fun_prop
  simp_rw [(E_jet γ _).deriv]
  change Tendsto (ED γ) _ _
  simpa [ED] using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem actual_FD_limit(γ:ℝ):Tendsto (fun u=>deriv (F1 γ) u) (𝓝[>] 0) (𝓝 0):=by
  have J:ContinuousAt (FD γ) 0:=by unfold FD f;fun_prop
  simp_rw [(F_jet γ _).deriv]
  change Tendsto (FD γ) _ _
  simpa [FD] using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem actual_Ep1_limit(γ:ℝ):Tendsto (fun u=>E1 γ u*p1 u) (𝓝[>] 0) (𝓝 0):=by
  have J:ContinuousAt (fun u:ℝ=> -37*γ*u^4*f u*(u^2+1)) 0:=by unfold f;fun_prop
  have T:Tendsto (fun u:ℝ=> -37*γ*u^4*f u*(u^2+1)) (𝓝[>] 0) (𝓝 0):=by simpa using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
  exact (actual_Ep1 ⟨up,uh⟩ γ).symm
theorem actual_Ep0_limit(γ z:ℝ):Tendsto (fun u=>E1 γ u*p0 z u) (𝓝[>] 0) (𝓝 0):=by
  have J:ContinuousAt (fun u:ℝ=> -37*γ*u^4*z^2) 0:=by fun_prop
  have T:Tendsto (fun u:ℝ=> -37*γ*u^4*z^2) (𝓝[>] 0) (𝓝 0):=by simpa using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
  exact (actual_Ep0 ⟨up,uh⟩ γ z).symm
def R1(γ z u:ℝ):ℝ:=deriv (field γ z) u/field γ z u
def R2(γ z u:ℝ):ℝ:=deriv (deriv (field γ z)) u/field γ z u
def R3(γ z u:ℝ):ℝ:=deriv (deriv (deriv (field γ z))) u/field γ z u
def higherResponse(γ z u:ℝ):ℝ:=
  -(deriv (E1 γ) u)*R2 γ z u+E1 γ u*R2 γ z u*R1 γ (-z) u-E1 γ u*R3 γ z u-
   (deriv (F1 γ) u)/2*R1 γ z u+E1 γ u*p1 u*R1 γ z u*R1 γ (-z) u+
    2*(E1 γ u*p0 z u)*R1 γ (-z) u
theorem actual_higher_response_zero(γ z:ℝ):
    Tendsto (higherResponse γ z) (𝓝[>] 0) (𝓝 0):=by
  have J:=actual_finite_ratio_limits γ z
  have K:=actual_finite_ratio_limits γ (-z)
  have W:=actual_E_limit γ
  have A: Tendsto (fun u=> -(deriv (E1 γ) u)*R2 γ z u) (𝓝[>] 0) (𝓝 0):=by
    simpa only [R1,R2,R3,neg_zero,zero_mul] using (actual_ED_limit γ).neg.mul J.2.1
  have B:Tendsto (fun u=>E1 γ u*R2 γ z u*R1 γ (-z) u) (𝓝[>] 0) (𝓝 0):=by
    simpa only [R1,R2,R3,zero_mul] using (W.mul J.2.1).mul K.1
  have C:Tendsto (fun u=>E1 γ u*R3 γ z u) (𝓝[>] 0) (𝓝 0):=by
    simpa only [R1,R2,R3,zero_mul] using W.mul J.2.2
  have D:Tendsto (fun u=>deriv (F1 γ) u/2*R1 γ z u) (𝓝[>] 0) (𝓝 0):=by
    simpa only [R1,R2,R3,zero_div,zero_mul] using ((actual_FD_limit γ).div_const 2).mul J.1
  have E:Tendsto (fun u=>E1 γ u*p1 u*R1 γ z u*R1 γ (-z) u) (𝓝[>] 0) (𝓝 0):=by
    simpa only [R1,R2,R3,zero_mul] using ((actual_Ep1_limit γ).mul J.1).mul K.1
  have F:Tendsto (fun u=>2*(E1 γ u*p0 z u)*R1 γ (-z) u) (𝓝[>] 0) (𝓝 0):=by
    simpa only [R1,R2,R3,mul_zero,zero_mul] using ((actual_Ep0_limit γ z).const_mul 2).mul K.1
  unfold higherResponse
  simpa only [add_zero,sub_zero] using ((((A.add B).sub C).sub D).add E).add F
theorem actual_ct_variation (T a:ℝ):HasDerivAt (fun t:ℝ=>T*t^2) (2*T*a) a:=by
  convert (hasDerivAt_pow 2 a).const_mul T using 1 <;>ring
theorem literal_half_ct_divergence:
    Tendsto (fun u=>u*(radialP 0 u+ct0 u/2)) (𝓝[>] 0) (𝓝 (-1/2:ℝ)):=by
  have Z:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=Z.mul base_UV_finite
  have B:=Z.mul actual_local_terms.2.1
  have Q:=A.add (B.div_const 2)
  simp only [zero_mul,zero_div,add_zero] at Q
  have W:=Q.sub_const (1/2:ℝ)
  simp only [zero_sub] at W
  norm_num at W ⊢
  apply W.congr'
  filter_upwards [self_mem_nhdsWithin] with u up
  have P:0<u:=up
  field_simp [P.ne'];ring
#print axioms actual_higher_response_zero
#print axioms actual_ct_variation
#print axioms literal_half_ct_divergence
end AdS5CFT4.Gauge.R4Tau
