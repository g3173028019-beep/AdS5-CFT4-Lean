import AdS5CFT4.Perturbative.QSCSmallSpinEvenHead
import AdS5CFT4.Perturbative.QSCSmallSpinTwistTwoAsymptotic
/-! All fixed positive even twists J=2(k+1): actual large-u
charge coefficients from the measured finite-g P functions,
using the regular tail and reversed finite Laurent head. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Set Filter
open scoped Topology

theorem even_Pone_z(k:ℕ)(ε:ℂ):
    Tendsto (fun x:ℝ=>(x:ℂ)^(k+1)*Pone (k+1) ε (x:ℂ)) atTop (𝓝 ε):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  unfold Pone
  rw [show (x:ℂ)^(k+1)*(ε*((x:ℂ)⁻¹)^(k+1))=ε*((x:ℂ)^(k+1)*((x:ℂ)⁻¹)^(k+1)) by ring,
    pow_inv_cancel _ Z, mul_one]

theorem even_Ptwo_z(c:ℝ)(k:ℕ)(ε:ℂ)(C:0<c):
    Tendsto (fun x:ℝ=>(x:ℂ)^(k+2)*Ptwo c (k+1) ε (x:ℂ)) atTop
      (𝓝 (-ε*Icoeff c (2*k+3))):=by
  have A:=((tail_atZero c (k+1) C).comp inv_real_atTop).const_mul (-ε)
  rw [show 2*(k+1)+1=2*k+3 by omega] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  unfold Ptwo
  rw [oddTail_factored]
  symm
  calc
    _=(-ε*tailRegular c (k+1) (x:ℂ)⁻¹)*
        (((x:ℂ)^(k+2)*(x:ℂ)^(k+1))*((x:ℂ)⁻¹)^(2*(k+1)+1)):=by ring
    _=_:=by simp only [Function.comp_apply];rw [←pow_add,show k+2+(k+1)=2*(k+1)+1 by omega,pow_inv_cancel _ Z,mul_one]

theorem even_Pthree_z(k:ℕ)(ε:ℂ):
    Tendsto (fun x:ℝ=>((x:ℂ)⁻¹)^(k+1)*Pthree (k+1) ε (x:ℂ)) atTop (𝓝 (-ε)):=by
  have H:2*(k+1)≠0:=by omega
  have A:Tendsto (fun x:ℝ=>ε*(((x:ℂ)⁻¹)^(2*(k+1))-1)) atTop (𝓝 (-ε)):=by
    simpa only [zero_pow H,zero_sub,mul_neg,mul_one] using
      ((inv_real_atTop.pow (2*(k+1))).sub_const 1).const_mul ε
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  unfold Pthree
  rw [show (2*(k+1))=(k+1)+(k+1) by omega,pow_add]
  have E:(x:ℂ)^(k+1)*((x:ℂ)⁻¹)^(k+1)=1:=pow_inv_cancel _ Z _
  symm
  calc
    _=ε*(((x:ℂ)⁻¹)^(k+1)*((x:ℂ)⁻¹)^(k+1)-(x:ℂ)^(k+1)*((x:ℂ)⁻¹)^(k+1)):=by ring
    _=_:=by rw [E]

theorem even_Pfour_z(c:ℝ)(k:ℕ)(ε:ℂ)(C:0<c):
    Tendsto (fun x:ℝ=>((x:ℂ)⁻¹)^k*Pfour c (k+1) ε (x:ℂ)) atTop
      (𝓝 (-ε*Icoeff c (2*k+1))):=by
  have A: Tendsto (fun x:ℝ=>((x:ℂ)⁻¹)^(2*(k+1))*tailRegular c (k+1) ((x:ℂ)⁻¹)) atTop (𝓝 0):=by
    simpa only [zero_pow (by omega:2*(k+1)≠0),zero_mul,Function.comp_def] using
      (inv_real_atTop.pow (2*(k+1))).mul ((tail_atZero c (k+1) C).comp inv_real_atTop)
  have B: Tendsto (fun x:ℝ=>oddMinus c (x:ℂ)) atTop (𝓝 0):=by
    unfold oddMinus
    have H:oddPlus c 0=0:=by
      unfold oddPlus
      simp
    simpa only [H,Function.comp_def] using ((oddPlus_entire c C 0).continuousAt.tendsto.comp inv_real_atTop)
  have D:Tendsto (fun x:ℝ=>((x:ℂ)⁻¹)^(2*k+1)*oddMinus c (x:ℂ)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (inv_real_atTop.pow (2*k+1)).mul B
  have R:Tendsto (fun x:ℝ=>reverseHead c k ((x:ℂ)⁻¹)) atTop (𝓝 (Icoeff c (2*k+1))):=by
    simpa only [Function.comp_def,reverseHead_zero] using
      ((reverseHead_cont c k).continuousAt.tendsto.comp inv_real_atTop)
  have T:=((A.sub D).sub R).const_mul ε
  apply (show Tendsto (fun x:ℝ=>ε*(((x:ℂ)⁻¹)^(2*(k+1))*tailRegular c (k+1) ((x:ℂ)⁻¹)-
      ((x:ℂ)⁻¹)^(2*k+1)*oddMinus c (x:ℂ)-reverseHead c k ((x:ℂ)⁻¹))) atTop
      (𝓝 (-ε*Icoeff c (2*k+1))) by simpa only [sub_self,zero_sub,mul_neg,neg_mul] using T).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  exact (Pfour_scaled c k ε (x:ℂ) C (Complex.ofReal_ne_zero.mpr X.ne')).symm

theorem even_Aone(g:ℝ)(k:ℕ)(ε:ℂ):
    Tendsto (fun x:ℝ=>(uniformU g (x:ℂ))^(k+1)*Pone (k+1) ε (x:ℂ)) atTop
      (𝓝 ((g:ℂ)^(k+1)*ε)):=by
  apply ((physicalU_ratio g).pow (k+1)).mul (even_Pone_z k ε) |>.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  change (uniformU g (x:ℂ)/(x:ℂ))^(k+1)*((x:ℂ)^(k+1)*Pone (k+1) ε (x:ℂ))=_
  rw [div_pow]
  field_simp [pow_ne_zero _ Z]

theorem even_Atwo(g:ℝ)(k:ℕ)(ε:ℂ)(G:0<g):
    Tendsto (fun x:ℝ=>(uniformU g (x:ℂ))^(k+2)*Ptwo (2*Real.pi*g) (k+1) ε (x:ℂ)) atTop
      (𝓝 ((g:ℂ)^(k+2)*(-ε*Icoeff (2*Real.pi*g) (2*k+3)))):=by
  have C:0<2*Real.pi*g:=by positivity
  apply (((physicalU_ratio g).pow (k+2)).mul (even_Ptwo_z (2*Real.pi*g) k ε C)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  change (uniformU g (x:ℂ)/(x:ℂ))^(k+2)*((x:ℂ)^(k+2)*Ptwo (2*Real.pi*g) (k+1) ε (x:ℂ))=_
  rw [div_pow]
  field_simp [pow_ne_zero _ Z]

theorem even_Athree(g:ℝ)(k:ℕ)(ε:ℂ)(G:0<g):
    Tendsto (fun x:ℝ=>Pthree (k+1) ε (x:ℂ)/(uniformU g (x:ℂ))^(k+1)) atTop
      (𝓝 (-ε/(g:ℂ)^(k+1))):=by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  apply ((even_Pthree_z k ε).div ((physicalU_ratio g).pow (k+1)) (pow_ne_zero _ N)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  change (((x:ℂ)⁻¹)^(k+1)*Pthree (k+1) ε (x:ℂ))/(uniformU g (x:ℂ)/(x:ℂ))^(k+1)=_
  rw [div_pow,inv_pow,show ((x:ℂ)^(k+1))⁻¹*Pthree (k+1) ε (x:ℂ)=
    Pthree (k+1) ε (x:ℂ)/(x:ℂ)^(k+1) by ring,div_div_div_cancel_right₀ (pow_ne_zero _ Z)]

theorem even_Afour(g:ℝ)(k:ℕ)(ε:ℂ)(G:0<g):
    Tendsto (fun x:ℝ=>Pfour (2*Real.pi*g) (k+1) ε (x:ℂ)/(uniformU g (x:ℂ))^k) atTop
      (𝓝 ((-ε*Icoeff (2*Real.pi*g) (2*k+1))/(g:ℂ)^k)):=by
  have C:0<2*Real.pi*g:=by positivity
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  apply ((even_Pfour_z (2*Real.pi*g) k ε C).div ((physicalU_ratio g).pow k) (pow_ne_zero _ N)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have Z:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr X.ne'
  change (((x:ℂ)⁻¹)^k*Pfour (2*Real.pi*g) (k+1) ε (x:ℂ))/(uniformU g (x:ℂ)/(x:ℂ))^k=_
  rw [div_pow,inv_pow,show ((x:ℂ)^k)⁻¹*Pfour (2*Real.pi*g) (k+1) ε (x:ℂ)=
    Pfour (2*Real.pi*g) (k+1) ε (x:ℂ)/(x:ℂ)^k by ring,div_div_div_cancel_right₀ (pow_ne_zero _ Z)]

#print axioms even_Aone
#print axioms even_Atwo
#print axioms even_Athree
#print axioms even_Afour
end AdS5CFT4.Perturbative.QSC.SmallSpin
