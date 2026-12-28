import AdS5CFT4.Perturbative.CircularStringEnergy
import AdS5CFT4.Perturbative.MagnonCentralCharacter
import Mathlib.Analysis.Matrix.Normed
/-! # Reconstructed exact SU(2) frame of the archived circular string
Both entries are the original X₁+iX₂ and X₃+iX₄ of the actual D3 circular solution.
No new strong-spectrum assumption is introduced. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularCurve
open Matrix Complex MagnonRep CircularString
open scoped ComplexConjugate Matrix.Norms.Elementwise BigOperators
set_option backward.isDefEq.respectTransparency false
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℂ
theorem rr:(rad:ℂ)^2=1/2:=by rw [←Complex.ofReal_pow,rad_sq];norm_num
theorem phase_conj (x:ℝ):conj (phase x)=phase (-x):=by simp [phase,←Complex.exp_conj,map_mul,Complex.conj_I]
theorem phase_inv (x:ℝ):phase (-x)*phase x=1:=by rw [←phase_add,neg_add_cancel];simp [phase]
def rot (u:ℝ):Mat:=!![phase u,0;0,phase (-u)]
def gen (a b:ℂ):Mat:=!![I*a,I*b;I*b,-(I*a)]
def R:Mat:=!![(rad:ℂ),rad;-rad,rad]
def Ri:Mat:=!![(rad:ℂ),-rad;rad,rad]
theorem rot_zero:rot 0=1:=by ext i j;fin_cases i <;>fin_cases j <;>simp [rot,phase,Matrix.one_apply]
theorem rot_mul (x y:ℝ):rot x*rot y=rot (x+y):=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [rot,Matrix.mul_fin_two,phase_add,neg_add_rev,mul_comm]
theorem R_inv:R*Ri=1 ∧ Ri*R=1:=by
  constructor <;> ext i j <;>fin_cases i <;>fin_cases j <;>simp [R,Ri,Matrix.mul_fin_two,Matrix.one_apply] <;>
    ring_nf <;>simp [rr] <;>norm_num
def string (ω m t s:ℝ):Mat:=rot (ω*t)*R*rot (m*s)
def invString (ω m t s:ℝ):Mat:=rot (-(m*s))*Ri*rot (-(ω*t))
def coord (x:Penrose.Four):Mat:=!![(x 0:ℂ)+I*x 1,(x 2:ℂ)+I*x 3;-(x 2:ℂ)+I*x 3,(x 0:ℂ)-I*x 1]
theorem original_frame (ω m t s:ℝ):coord (X ω m t s)=string ω m t s:=by
  have E (u:ℝ):phase u=(Real.cos u:ℂ)+I*Real.sin u:=by simp only [phase,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos];ring
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [coord,X,alpha,beta,angle,inPlane,wave,string,rot,R,Matrix.mul_fin_two,←phase_add,neg_add_rev,neg_mul,E,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;>ring_nf <;>simp only [Complex.I_sq,show I^3= -I by rw [pow_succ,Complex.I_sq];ring] <;>ring
theorem inverse_frame (ω m t s:ℝ):string ω m t s*invString ω m t s=1 ∧ invString ω m t s*string ω m t s=1:=by
  have C (a:ℝ):rot a*rot (-a)=1:=by rw [rot_mul,add_neg_cancel,rot_zero]
  have D (a:ℝ):rot (-a)*rot a=1:=by rw [rot_mul,neg_add_cancel,rot_zero]
  unfold string invString
  constructor
  · calc _=rot (ω*t)*(R*((rot (m*s)*rot (-(m*s)))*(Ri*rot (-(ω*t))))):=by simp only [Matrix.mul_assoc]
         _=_:=by rw [C,Matrix.one_mul,←Matrix.mul_assoc R Ri,R_inv.1,Matrix.one_mul,C]
  · calc _=rot (-(m*s))*(Ri*((rot (-(ω*t))*rot (ω*t))*(R*rot (m*s)))):=by simp only [Matrix.mul_assoc]
         _=_:=by rw [D,Matrix.one_mul,←Matrix.mul_assoc Ri R,R_inv.2,Matrix.one_mul,D]
theorem original_velocity (ω m t s dt ds:ℝ):
    coord (V ω m t s dt ds)=rot (ω*t)*(gen (ω*dt) 0*R+R*gen (m*ds) 0)*rot (m*s):=by
  have E (u:ℝ):phase u=(Real.cos u:ℂ)+I*Real.sin u:=by simp only [phase,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos];ring
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [coord,V,alpha,beta,angle,inPlane,wave,rot,gen,R,Matrix.mul_fin_two,←phase_add,neg_add_rev,neg_mul,E,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;>ring_nf <;>simp only [Complex.I_sq,show I^3= -I by rw [pow_succ,Complex.I_sq];ring] <;>ring
theorem maurer (ω m t s dt ds:ℝ):
    invString ω m t s*coord (V ω m t s dt ds)=
    rot (-(m*s))*gen (m*ds) (ω*dt)*rot (m*s):=by
  rw [original_velocity];unfold invString
  have D:rot (-(ω*t))*rot (ω*t)=1:=by rw [rot_mul,neg_add_cancel,rot_zero]
  have K:Ri*(gen (ω*dt) 0*R+R*gen (m*ds) 0)=gen (m*ds) (ω*dt):=by
    ext i j;fin_cases i <;>fin_cases j <;>
      simp [Ri,R,gen,Matrix.mul_fin_two] <;>ring_nf <;>simp [rr] <;>ring
  calc _=rot (-(m*s))*((Ri*((rot (-(ω*t))*rot (ω*t))*(gen (ω*dt) 0*R+R*gen (m*ds) 0)))*rot (m*s)):=by simp only [Matrix.mul_assoc]
       _=_:=by rw [D,Matrix.one_mul,K,Matrix.mul_assoc]
theorem phase_deriv (a x:ℝ):HasDerivAt (fun t=>phase (a*t)) ((I*(a:ℂ))*phase (a*x)) x:=by
  unfold phase
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).const_mul a)
  simpa [Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using (D.mul_const I).cexp
end AdS5CFT4.Perturbative.CircularCurve
#print axioms AdS5CFT4.Perturbative.CircularCurve.original_frame
