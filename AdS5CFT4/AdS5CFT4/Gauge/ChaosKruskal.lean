import AdS5CFT4.Moduli.D3BlackThermal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # Actual Kruskal chart for the planar D3 membrane
Use V=(H/L²)v, X=(H/L²)x and x=r/H. The cap scale is one and the
dimensionless surface gravity is two. The arctangent term in the
proper tortoise primitive is specific to five bulk dimensions. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open Real Filter AdS5CFT4.Moduli.Black
open scoped Topology
def scale (L H:ℝ) : Ix→ℝ | .v | .x _=>L^2/H | .r=>H
theorem metric_rescale {L H:ℝ} (hl:L≠0) (hh:H≠0) (u:ℝ) (hu:u≠0) (a b:Ix):
    scale L H a*scale L H b*metric L (H*u) (lapse L H (H*u)) a b=L^2*metric 1 u (lapse 1 1 u) a b:=by
  cases a <;>cases b <;>simp [scale,metric,lapse,mul_pow] 
  all_goals try split_ifs
  all_goals field_simp [hl,hh,hu] <;>ring
def modF (r:ℝ):=lapse 1 1 r
def tortoise (r:ℝ):=log ((r-1)/(r+1))/4+arctan r/2
theorem tortoise_deriv {r:ℝ} (hr:1<r):HasDerivAt tortoise (1/modF r) r:=by
  have r0:0<r:=by linarith
  have a:r-1≠0:=by linarith
  have c:r+1≠0:=by linarith
  have h: (r-1)/(r+1)≠0:=div_ne_zero a c
  have x:=hasDerivAt_id' r
  have D:=(((((x.sub_const 1).div (x.add_const 1) c).log h).div_const 4)).add ((hasDerivAt_arctan r).div_const 2)
  apply D.congr_deriv
  simp only [Pi.div_apply,id_eq];unfold modF lapse
  have z:r^2-1^4/r^2≠0:=by intro h;field_simp [r0.ne'] at h;have b:=pow_lt_pow_left₀ hr (by norm_num:0≤(1:ℝ)) (by decide:4≠0);nlinarith
  have z4:r^4-1≠0:=by have b:=pow_lt_pow_left₀ hr (by norm_num:0≤(1:ℝ)) (by decide:4≠0);norm_num at b;linarith
  field_simp [r0.ne',c,a,h,z,z4,show r^2+1≠0 by positivity,show 1+r^2≠0 by positivity] <;>ring
def smoothWeight (r:ℝ):=2/(r+1)*exp (2*(arctan r-π/4))
def rho (r:ℝ):=(1-r)*smoothWeight r
def coef (r:ℝ):= -(r+1)*(r^2+1)/(8*r^2*smoothWeight r)
theorem rho1:rho 1=0:=by simp [rho]
theorem rhoD:HasStrictDerivAt rho (-1) 1:=by
  have x:=hasStrictDerivAt_id (1:ℝ)
  have d:=((hasStrictDerivAt_const (1:ℝ) (2:ℝ)).div (x.add_const 1) (by norm_num)).mul
    ((HasStrictDerivAt.const_mul 2 ((hasStrictDerivAt_arctan 1).sub_const (π/4))).exp)
  have p:=(x.const_sub 1).mul d
  apply p.congr_deriv;norm_num [smoothWeight,arctan_one]
def radius:=rhoD.localInverse rho (-1) 1 (by norm_num)
theorem radius0:radius 0=1:=by
  have h:∀ᶠ r in 𝓝 (1:ℝ),radius (rho r)=r:=rhoD.eventually_left_inverse (by norm_num)
  simpa [rho1] using h.self_of_nhds
theorem radiusD:HasStrictDerivAt radius (-1) 0:=by simpa [radius,rho1] using rhoD.to_localInverse (by norm_num:(-1:ℝ)≠0)
theorem open_chart:(∀ᶠ r in 𝓝 (1:ℝ),radius (rho r)=r) ∧ (∀ᶠ z in 𝓝 (0:ℝ),rho (radius z)=z):=by
  refine ⟨rhoD.eventually_left_inverse (by norm_num),?_⟩;simpa [radius,rho1] using rhoD.eventually_right_inverse (by norm_num:(-1:ℝ)≠0)
theorem chart_from_tortoise {r:ℝ} (hr:1<r):rho r= -2*exp (-π/2)*exp (4*tortoise r) ∧ 8*rho r*coef r=modF r:=by
  have r0:0<r:=by linarith
  have c:0<r+1:=by linarith
  have q:0<(r-1)/(r+1):=div_pos (by linarith) c
  constructor
  · unfold rho smoothWeight tortoise
    rw [show 4*(log ((r-1)/(r+1))/4+arctan r/2)=log ((r-1)/(r+1))+2*arctan r by ring,exp_add,exp_log q,
        show 2*(arctan r-π/4)=-π/2+2*arctan r by ring,exp_add]
    field_simp [c.ne'] <;>ring
  · have p:smoothWeight r≠0:=by unfold smoothWeight;positivity
    unfold rho coef modF lapse;field_simp [r0.ne',p] <;>ring
def nullCoef (z:ℝ):=coef (radius z)
def warp (z:ℝ):=(radius z)^2
theorem horizon_data:nullCoef 0= -1/2 ∧ warp 0=1 ∧ HasDerivAt warp (-2) 0 ∧ DifferentiableAt ℝ nullCoef 0:=by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [nullCoef,radius0,coef,smoothWeight,arctan_one]
  · simp [warp,radius0]
  · have h:=(radiusD.hasDerivAt).pow 2;simpa [warp,radius0] using! h
  · apply DifferentiableAt.comp (g:=coef) (f:=radius)
    · rw [radius0];have atan:DifferentiableAt ℝ arctan 1:=differentiableAt_arctan _
      unfold coef smoothWeight;fun_prop (disch:=norm_num [Real.arctan_one])
    · exact radiusD.hasDerivAt.differentiableAt
theorem screening_from_chart:3*deriv warp 0/(2*nullCoef 0)=6:=by rw [horizon_data.1,horizon_data.2.2.1.deriv];norm_num
#print axioms open_chart
#print axioms screening_from_chart
end AdS5CFT4.Gauge.Chaos
