import AdS5CFT4.Gauge.CCLPPageUV
/-! Actual angular pullback of CCLP Page subtraction F∧A/√3.
At fixed cutoff radius, use the genuine θ derivatives of the two
angular gauge potentials. The common radial/angle denominator
derivative cancels in the wedge; its UV limit is zero. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real Filter MeasureTheory
open scoped Topology
def angA(a b q r θ:ℝ)(j:Ang):ℝ:=Aform a b q (r^2) (sin θ^2) (unit j)
def csDensity(a b q r θ:ℝ):ℝ:=angA a b q r θ 3*deriv (fun t=>angA a b q r t 2) θ-
    angA a b q r θ 2*deriv (fun t=>angA a b q r t 3) θ
theorem angleA_phi(a b q r θ:ℝ):
    angA a b q r θ 2= -(sqrt 3*q*a/xi a)*(sin θ^2)/rho a b (r^2) (sin θ^2):=by
  unfold angA Aform electricForm omega
  norm_num [unit]
  ring
theorem angleA_psi(a b q r θ:ℝ):
    angA a b q r θ 3= -(sqrt 3*q*b/xi b)*(1-sin θ^2)/rho a b (r^2) (sin θ^2):=by
  unfold angA Aform electricForm omega
  norm_num [unit]
  ring
theorem angle_rho_derivative(a b r θ:ℝ):
    HasDerivAt (fun t=>rho a b (r^2) (sin t^2)) ((b^2-a^2)*(2*sin θ*cos θ)) θ:=by
  have S:HasDerivAt (fun t=>sin t^2) (2*sin θ*cos θ) θ:=by
    convert (hasDerivAt_sin θ).fun_pow 2 using 1
    ring
  have E:∀t:ℝ,rho a b (r^2) (sin t^2)=r^2+a^2+(b^2-a^2)*sin t^2:=by intro t;unfold rho;ring
  simp_rw [E]
  exact (S.const_mul _).const_add _
theorem actual_cs_density {a b q r θ:ℝ}(R:rho a b (r^2) (sin θ^2)≠0):
    csDensity a b q r θ=3*q^2*a*b*(2*sin θ*cos θ)/(xi a*xi b*(rho a b (r^2) (sin θ^2))^2):=by
  have S:HasDerivAt (fun t=>sin t^2) (2*sin θ*cos θ) θ:=by
    convert (hasDerivAt_sin θ).fun_pow 2 using 1
    ring
  have C:=S.const_sub 1
  have D:=angle_rho_derivative a b r θ
  have P:HasDerivAt (fun t=>angA a b q r t 2)
      (-(sqrt 3*q*a/xi a)*((2*sin θ*cos θ)*rho a b (r^2) (sin θ^2)-
         sin θ^2*((b^2-a^2)*(2*sin θ*cos θ)))/(rho a b (r^2) (sin θ^2))^2) θ:=by
    simp_rw [angleA_phi]
    convert S.const_mul (-(sqrt 3*q*a/xi a)) |>.div D R using 1
    ring
  have Q:HasDerivAt (fun t=>angA a b q r t 3)
      (-(sqrt 3*q*b/xi b)*(-(2*sin θ*cos θ)*rho a b (r^2) (sin θ^2)-
         (1-sin θ^2)*((b^2-a^2)*(2*sin θ*cos θ)))/(rho a b (r^2) (sin θ^2))^2) θ:=by
    simp_rw [angleA_psi]
    convert C.const_mul (-(sqrt 3*q*b/xi b)) |>.div D R using 1
    ring
  unfold csDensity
  rw [P.deriv,Q.deriv,angleA_phi,angleA_psi]
  by_cases A:xi a=0
  · simp [A]
  by_cases B:xi b=0
  · simp [B]
  field_simp [R,A,B]
  rw [sq_sqrt (by norm_num:0≤(3:ℝ))]
  ring
theorem UV_cs_zero(a b q θ:ℝ)(A:xi a≠0)(B:xi b≠0):
    Tendsto (fun r:ℝ=>csDensity a b q r θ) atTop (𝓝 0):=by
  have sp:0≤sin θ^2:=sq_nonneg _
  have su:sin θ^2≤1:=by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  let F:=fun y:ℝ=>3*q^2*a*b*(2*sin θ*cos θ)*y^2/(xi a*xi b*(rhoBar a b (sin θ^2) y)^2)
  have H:ContinuousAt F 0:=by
    unfold F rhoBar
    fun_prop (disch:=simp [A,B])
  have F0:F 0=0:=by simp [F]
  have y0:Tendsto (fun r:ℝ=>(r^2)⁻¹) atTop (𝓝 0):=by
    simpa only [←inv_pow,zero_pow (by decide:2≠0)] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have E:=H.tendsto.comp y0
  rw [F0] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  have R:0<rho a b (r^2) (sin θ^2):=rho_pos (sq_pos_of_pos rp) sp su
  change F ((r^2)⁻¹)=csDensity a b q r θ
  rw [actual_cs_density R.ne']
  have E:rhoBar a b (sin θ^2) (r^2)⁻¹=rho a b (r^2) (sin θ^2)/r^2:=by unfold rhoBar rho;field_simp [rp.ne'];ring
  unfold F
  rw [E]
  field_simp [rp.ne',R.ne',A,B]
  <;>ring
def rawPage(a b m q r θ:ℝ):ℝ:=rawElectric a b m q r (sin θ^2)-csDensity a b q r θ/sqrt 3
theorem actual_page_UV {a b m q θ:ℝ}(A:0<xi a)(B:0<xi b)(th:θ∈Set.Ioo (0:ℝ) (π/2)):
    Tendsto (fun r:ℝ=>rawPage a b m q r θ) atTop (𝓝 (2*sqrt 3*q*sin θ*cos θ/(xi a*xi b))):=by
  have SN:0<sin θ:=sin_pos_of_mem_Ioo ⟨th.1,by linarith [th.2,pi_pos]⟩
  have CN:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [th.1,pi_pos],th.2⟩
  have sp:0<sin θ^2:=sq_pos_of_pos SN
  have su:sin θ^2<1:=by nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_pos CN]
  have D:=dtheta_pos A B sp.le su.le
  unfold rawPage
  have H:=(actual_UV_electric (m:=m) (q:=q) A B D sp su).sub ((UV_cs_zero a b q θ A.ne' B.ne').div_const (sqrt 3))
  rw [boundary_theta_density A B th,zero_div,sub_zero] at H
  exact H
#print axioms actual_cs_density
#print axioms actual_page_UV
end AdS5CFT4.Gauge.CCLP
