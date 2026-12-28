import AdS5CFT4.Localization.BetaTsTDilaton
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Genuine LM scalar radial coordinates and S⁵ angular measure
The real μ-frame has μ=(cos α,sin α cos θ,sin α sin θ).
Check its actual derivatives and radial Gram, independently of
the TsT angular computation. In the standard S⁵ coordinate
rectangle α,θ∈[0,π/2], three phases of period 2π, the radial
block is unchanged, and e^(−2φ) angular density invariance gives
the true integrated NS Einstein-term weight. No quantum anomaly
or full RR/BPS completion is inferred.
-/
open Real Matrix Finset MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.BetaSphereMeasure
open BetaTsT BetaTsTDilaton

def mu(a t:ℝ):Fin 3→ℝ:=![cos a,sin a*cos t,sin a*sin t]
def da(a t:ℝ):Fin 3→ℝ:=![-sin a,cos a*cos t,cos a*sin t]
def dt(a t:ℝ):Fin 3→ℝ:=![0,-sin a*sin t,sin a*cos t]
def dot(u v:Fin 3→ℝ):ℝ:=∑i,u i*v i
def frame(a t:ℝ):Matrix (Fin 3) (Fin 2) ℝ:=fun i j ↦ if j=0 then da a t i else dt a t i
def radial(R a t:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=R^2 •((frame a t)ᵀ*frame a t)

theorem actual_da(a t:ℝ)(i:Fin 3):HasDerivAt (fun x ↦mu x t i) (da a t i) a:=by
  fin_cases i
  · exact hasDerivAt_cos a
  · exact (hasDerivAt_sin a).mul_const (cos t)
  · exact (hasDerivAt_sin a).mul_const (sin t)

theorem actual_dt(a t:ℝ)(i:Fin 3):HasDerivAt (fun x ↦mu a x i) (dt a t i) t:=by
  fin_cases i
  · exact hasDerivAt_const _ _
  · simpa [mu,dt,mul_neg,neg_mul] using (hasDerivAt_cos t).const_mul (sin a)
  · exact (hasDerivAt_sin t).const_mul (sin a)

theorem sphere(a t:ℝ):dot (mu a t) (mu a t)=1:=by
  simp [dot,mu,Fin.sum_univ_succ]
  linear_combination sin a^2*(sin_sq_add_cos_sq t)+(sin_sq_add_cos_sq a)

theorem radial_gram(R a t:ℝ):radial R a t=!![R^2,0;0,R^2*sin a^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [radial,frame,da,dt,Matrix.mul_apply,Fin.sum_univ_succ]
  · linear_combination R^2*(sin_sq_add_cos_sq a)+R^2*cos a^2*(sin_sq_add_cos_sq t)
  · right;ring
  · right;ring
  · left
    linear_combination sin a^2*(sin_sq_add_cos_sq t)

theorem radial_density(R a t:ℝ)(A:a∈Icc (0:ℝ) (π/2)):
    sqrt (radial R a t).det=R^2*sin a:=by
  have S:0≤sin a:=sin_nonneg_of_mem_Icc ⟨A.1,A.2.trans (by linarith [pi_pos])⟩
  rw [radial_gram,Matrix.det_fin_two]
  change sqrt (R^2*(R^2*sin a^2)-0*0)=R^2*sin a
  simp only [mul_zero,sub_zero]
  rw [show R^2*(R^2*sin a^2)=(R^2*sin a)^2 by ring,sqrt_sq (by positivity)]

def radius(R a t:ℝ)(i:Fin 3):ℝ:=R^2*(mu a t i)^2
def densityFull(R a t g p:ℝ):ℝ:=sqrt (radial R a t).det*
  density (radius R a t 0) (radius R a t 1) (radius R a t 2) g p

theorem radius_nonneg(R a t:ℝ)(i:Fin 3):0≤radius R a t i:=by unfold radius;positivity

theorem full_density {R a t:ℝ}(R0:0<R)(A:a∈Icc (0:ℝ) (π/2))(T:t∈Icc (0:ℝ) (π/2))(g p:ℝ):
    densityFull R a t g p=exp (-2*p)*R^5*cos a*sin a^3*sin t*cos t:=by
  have SA:0≤sin a:=sin_nonneg_of_mem_Icc ⟨A.1,A.2.trans (by linarith [pi_pos])⟩
  have CA:0≤cos a:=cos_nonneg_of_mem_Icc ⟨by linarith [A.1,pi_pos],A.2⟩
  have ST:0≤sin t:=sin_nonneg_of_mem_Icc ⟨T.1,T.2.trans (by linarith [pi_pos])⟩
  have CT:0≤cos t:=cos_nonneg_of_mem_Icc ⟨by linarith [T.1,pi_pos],T.2⟩
  rw [densityFull,radial_density R a t A,density_invariant (radius_nonneg R a t 0) (radius_nonneg R a t 1) (radius_nonneg R a t 2)]
  have H:sqrt (radius R a t 0*radius R a t 1*radius R a t 2)=R^3*cos a*sin a^2*sin t*cos t:=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity [radius_nonneg R a t 0,radius_nonneg R a t 1,radius_nonneg R a t 2])]
    simp [radius,mu]
    ring
  rw [H]
  ring

theorem primitive₁: (∫a in (0:ℝ)..π/2,cos a*sin a^3)=1/4:=by
  have H(a:ℝ):HasDerivAt (fun x ↦sin x^4/4) (cos a*sin a^3) a:=by
    convert (((hasDerivAt_sin a).pow 4).div_const 4) using 1 <;>simp <;>ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦H x) (by apply Continuous.intervalIntegrable;fun_prop)]
  simp

theorem primitive₂: (∫t in (0:ℝ)..π/2,sin t*cos t)=1/2:=by
  have H(t:ℝ):HasDerivAt (fun x ↦sin x^2/2) (sin t*cos t) t:=by
    convert (((hasDerivAt_sin t).pow 2).div_const 2) using 1 <;>simp <;>ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦H x) (by apply Continuous.intervalIntegrable;fun_prop)]
  simp

def fullIntegral(R g p:ℝ):ℝ:=(2*π)^3*(∫a in (0:ℝ)..π/2,∫t in (0:ℝ)..π/2,densityFull R a t g p)
theorem physical_volume {R:ℝ}(R0:0<R)(g p:ℝ):
    fullIntegral R g p=exp (-2*p)*π^3*R^5:=by
  have J(a:ℝ)(A:a∈uIcc (0:ℝ) (π/2)):
      (∫t in (0:ℝ)..π/2,densityFull R a t g p)=exp (-2*p)*R^5*cos a*sin a^3/2:=by
    have A':a∈Icc (0:ℝ) (π/2):=by simpa [uIcc_of_le (by positivity :0≤π/2)] using A
    have E:(∫t in (0:ℝ)..π/2,densityFull R a t g p)=
      exp (-2*p)*R^5*cos a*sin a^3*(∫t in (0:ℝ)..π/2,sin t*cos t):=by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t T
      have T':t∈Icc (0:ℝ) (π/2):=by simpa [uIcc_of_le (by positivity :0≤π/2)] using T
      change densityFull R a t g p=exp (-2*p)*R^5*cos a*sin a^3*(sin t*cos t)
      rw [full_density R0 A' T'];ring
    rw [E,primitive₂];ring
  unfold fullIntegral
  rw [intervalIntegral.integral_congr J]
  have E:(∫a in (0:ℝ)..π/2,exp (-2*p)*R^5*cos a*sin a^3/2)=
      (exp (-2*p)*R^5/2)*(∫a in (0:ℝ)..π/2,cos a*sin a^3):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a _;ring
  rw [E,primitive₁];ring

#print axioms radial_gram
#print axioms full_density
#print axioms physical_volume
end AdS5CFT4.Localization.BetaSphereMeasure
