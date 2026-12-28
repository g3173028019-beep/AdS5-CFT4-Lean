import AdS5CFT4.Localization.CurvatureNotebookSplus
import AdS5CFT4.Localization.CuspLaurentContour
import AdS5CFT4.Localization.CurvatureContourResidue
/-! Actual all-coupling reflection of the tilted S_+ kernel.
Only the original Bessel/sinh identity is used, not a physical
curvature assumption. The crucial constant-kernel moments
vanish on the measured circle by exact reflection symmetries. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.CurvatureContour (z zinv z_ne zinv_inv zprod w jac w_cont jac_cont int_char char_pow_nat circle_int)
open AdS5CFT4.Localization.SchurGas (circle)

def rAll(g φ t:ℝ):ℂ:=sourceS g φ t/(sourceI 1 g φ:ℂ)
def rhoAll(g φ:ℝ):ℂ:=(sourceI 2 g φ:ℂ)/(sourceI 1 g φ:ℂ)
def ePlus(g φ t:ℝ):ℂ:=Complex.exp (2*(g:ℂ)*(φ:ℂ)*jac t)
def eMinus(g φ t:ℝ):ℂ:=Complex.exp (-2*(g:ℂ)*(φ:ℂ)*jac t)

lemma sourceI1_ne {g φ:ℝ}(G:0<g)(H:|φ|<π):(sourceI 1 g φ:ℂ)≠0:=by
  rw [actual_tilted_Bessel _ _ _ H]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ G.ne') (norm1_pos _ _ H).ne')
lemma sourceS_bind(g φ t:ℝ):sourceS g φ t=Splus g φ (z t):=by
  unfold sourceS Splus
  apply tsum_congr
  intro n
  rw [←zinv_inv]
  unfold zinv
  rw [char_pow_nat]
  congr 2
  push_cast
  ring

lemma sourceS_abs_all {g φ:ℝ}(G:0<g)(H:|φ|<π):
    Summable (fun n:ℕ=>‖(sourceI (n+1) g φ:ℂ)‖):=by
  simpa [z,char] using (Splus_abs G H (z_ne 0))
lemma sourceS_cont {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (sourceS g φ):=by
  apply continuousOn_univ.mp
  unfold sourceS
  exact continuousOn_tsum (fun n=>((continuous_const.mul (char_cont _))).continuousOn)
    (sourceS_abs_all G H) (fun n t _=>by rw [norm_mul,char_norm,mul_one])
lemma sourceS_periodic(g φ:ℝ):Function.Periodic (sourceS g φ) 1:=by
  intro t
  unfold sourceS
  simp_rw [char_shift]
lemma rAll_cont {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (rAll g φ):=(sourceS_cont G H).div_const _
lemma rAll_periodic(g φ:ℝ):Function.Periodic (rAll g φ) 1:=by
  intro t
  unfold rAll
  rw [sourceS_periodic]
lemma w_periodic:Function.Periodic w 1:=by intro t;unfold w z zinv;rw [char_shift,char_shift]
lemma jac_periodic:Function.Periodic jac 1:=by intro t;unfold jac z zinv;rw [char_shift,char_shift]
lemma ePlus_periodic(g φ:ℝ):Function.Periodic (ePlus g φ) 1:=by intro t;unfold ePlus;rw [jac_periodic]
lemma eMinus_periodic(g φ:ℝ):Function.Periodic (eMinus g φ) 1:=by intro t;unfold eMinus;rw [jac_periodic]
lemma w_reflect(t:ℝ):w (reflect t)= -w t:=by
  unfold w z zinv
  rw [char_reflect_one,char_reflect_neg]
  ring
lemma jac_reflect(t:ℝ):jac (reflect t)=jac t:=by
  unfold jac z zinv
  rw [char_reflect_one,char_reflect_neg]
  ring
lemma ePlus_reflect(g φ t:ℝ):ePlus g φ (reflect t)=ePlus g φ t:=by unfold ePlus;rw [jac_reflect]
lemma eMinus_reflect(g φ t:ℝ):eMinus g φ (reflect t)=eMinus g φ t:=by unfold eMinus;rw [jac_reflect]

lemma sourceS_reflect(g φ t:ℝ)(G:0<g)(H:|φ|<π):
    (sourceS g φ t-sourceS g φ (reflect t))*ePlus g φ t=
      Complex.sinh (2*π*(g:ℂ)*w t):=by
  rw [sourceS_bind,sourceS_bind]
  have E:z (reflect t)= -(z t)⁻¹:=by
    change char 1 (reflect t)= -(z t)⁻¹
    rw [char_reflect_one,←zinv_inv]
    rfl
  rw [E,←actual_sinh_laurent g φ G H (z t) (z_ne t)]
  unfold sinhGenerator ePlus
  have A:w t=z t+(z t)⁻¹:=by unfold w;rw [zinv_inv]
  have B:jac t=z t-(z t)⁻¹:=by unfold jac;rw [zinv_inv]
  rw [←A,←B,mul_assoc,←Complex.exp_add]
  simp

lemma odd_ePlus(g φ:ℝ):(∫t,w t*ePlus g φ t ∂circle)=0:=by
  have A:=reflected_integral (fun t=>w t*ePlus g φ t) (w_periodic.mul (ePlus_periodic g φ))
  simp_rw [w_reflect,ePlus_reflect,neg_mul,integral_neg] at A
  linear_combination (-1/2:ℂ)*A
lemma odd_eMinus(g φ:ℝ):(∫t,w t*eMinus g φ t ∂circle)=0:=by
  have A:=reflected_integral (fun t=>w t*eMinus g φ t) (w_periodic.mul (eMinus_periodic g φ))
  simp_rw [w_reflect,eMinus_reflect,neg_mul,integral_neg] at A
  linear_combination (-1/2:ℂ)*A
lemma odd_j_eMinus(g φ:ℝ):(∫t,w t*jac t*eMinus g φ t ∂circle)=0:=by
  have A:=reflected_integral (fun t=>w t*jac t*eMinus g φ t) ((w_periodic.mul jac_periodic).mul (eMinus_periodic g φ))
  simp_rw [w_reflect,jac_reflect,eMinus_reflect,neg_mul,integral_neg] at A
  linear_combination (-1/2:ℂ)*A

lemma inversion_integral(f:ℝ→ℂ)(F:Function.Periodic f 1):
    (∫t,f (-t) ∂circle)=∫t,f t ∂circle:=by
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one]
  have A:=intervalIntegral.integral_comp_sub_left (f:=f) (a:=0) (b:=1) (d:=0)
  have B:=F.intervalIntegral_add_eq (-1) 0
  convert A.trans ?_ using 2 <;>norm_num
  convert B using 2 <;>norm_num

lemma w_inversion(t:ℝ):w (-t)=w t:=by
  unfold w z zinv char
  push_cast
  have A:(1:ℂ)*(2*Real.pi*I)*(-(t:ℂ))=(-1)*(2*Real.pi*I)*(t:ℂ):=by ring
  have B:(-1:ℂ)*(2*Real.pi*I)*(-(t:ℂ))=1*(2*Real.pi*I)*(t:ℂ):=by ring
  rw [A,B]
  ring
lemma jac_inversion(t:ℝ):jac (-t)= -jac t:=by
  unfold jac z zinv char
  push_cast
  have A:(1:ℂ)*(2*Real.pi*I)*(-(t:ℂ))=(-1)*(2*Real.pi*I)*(t:ℂ):=by ring
  have B:(-1:ℂ)*(2*Real.pi*I)*(-(t:ℂ))=1*(2*Real.pi*I)*(t:ℂ):=by ring
  rw [A,B]
  ring
lemma odd_sinh(g:ℝ):
    (∫t,w t*jac t*Complex.sinh (2*π*(g:ℂ)*w t) ∂circle)=0:=by
  have F:Function.Periodic (fun t=>w t*jac t*Complex.sinh (2*π*(g:ℂ)*w t)) 1:=by
    intro t
    dsimp only
    rw [w_periodic,jac_periodic]
  have A:=inversion_integral _ F
  simp_rw [w_inversion,jac_inversion,mul_neg,neg_mul,integral_neg] at A
  linear_combination (-1/2:ℂ)*A

theorem actual_odd_r(g φ:ℝ)(G:0<g)(H:|φ|<π):
    (∫t,w t*jac t*rAll g φ t*ePlus g φ t ∂circle)=0:=by
  have N:=sourceI1_ne G H
  have FI:Function.Periodic (fun t=>w t*jac t*rAll g φ t*ePlus g φ t) 1:=
    (((w_periodic.mul jac_periodic).mul (rAll_periodic g φ)).mul (ePlus_periodic g φ))
  have K:=reflected_integral _ FI
  simp_rw [w_reflect,jac_reflect,ePlus_reflect,neg_mul,integral_neg] at K
  have A:Integrable (fun t=>w t*jac t*rAll g φ t*ePlus g φ t) circle:=by
    apply circle_int
    exact ((w_cont.mul jac_cont).mul (rAll_cont G H)).mul (by unfold ePlus;fun_prop)
  have B:Integrable (fun t=>w t*jac t*rAll g φ (reflect t)*ePlus g φ t) circle:=by
    apply circle_int
    exact ((w_cont.mul jac_cont).mul ((rAll_cont G H).comp (by unfold reflect;fun_prop))).mul (by unfold ePlus;fun_prop)
  have E(t:ℝ):w t*jac t*rAll g φ t*ePlus g φ t-w t*jac t*rAll g φ (reflect t)*ePlus g φ t=
      (sourceI 1 g φ:ℂ)⁻¹*(w t*jac t*Complex.sinh (2*π*(g:ℂ)*w t)):=by
    unfold rAll
    rw [←sourceS_reflect g φ t G H]
    field_simp [N] <;> ring
  have L:(∫t,w t*jac t*rAll g φ t*ePlus g φ t ∂circle)-
      (∫t,w t*jac t*rAll g φ (reflect t)*ePlus g φ t ∂circle)=0:=by
    rw [←integral_sub A B]
    simp_rw [E]
    rw [integral_const_mul,odd_sinh,mul_zero]
  linear_combination (1/2:ℂ)*(L-K)

#print axioms sourceS_reflect
#print axioms actual_odd_r
end AdS5CFT4.Localization.CurvatureNotebookBessel
