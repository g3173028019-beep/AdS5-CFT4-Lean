import AdS5CFT4.Localization.CurvatureAngleSlopeRegular
import AdS5CFT4.Localization.CurvatureCircleExpMeasure
import AdS5CFT4.Localization.CurvatureWeakKernelExpansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The true angular finite part in the scaled h=gφ chart.
For any fixed g>0, the two nonconstant coefficients are exactly
4i D and 2i D², with continuous actual measured remainder.
This is the physical angle-first order, not a weak-g limit
exchange. The opposite tilt uses D→−D. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureTiltKernel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (gammaKernel gammaKernel_cont circle_int)
open AdS5CFT4.Localization.SchurGas (circle circle_mass)

lemma regularK_cont:Continuous regularK:=gammaKernel_cont.add continuous_const
lemma regularK_even(u:ℝ):regularK (-u)=regularK u:=by
  unfold regularK
  rw [CurvatureGammaPhase.gammaKernel_exact,CurvatureGammaPhase.gammaKernel_exact]
  have E:CurvatureGammaPhase.regular (-u)=CurvatureGammaPhase.regular u:=by
    unfold CurvatureGammaPhase.regular CurvatureGammaPhase.regularTerm
    simp [neg_sq]
  rw [E]
  push_cast
  ring
lemma regularK_zero:regularK 0=0:=by
  unfold regularK
  rw [CurvatureGammaPhase.gammaKernel_exact]
  simp <;> ring

attribute [local irreducible] smoothSlope smoothSlopeTail regularK

def hKernelRem(g:ℝ)(D:Point→ℝ)(h:ℝ)(p:Point):ℂ:=
  (g:ℂ)⁻¹^3*(∫s,(s:ℂ)^2*smoothSlopeTail (g*D p) (h/g*s) ∂circle)
def hKernel(g:ℝ)(D:Point→ℝ)(h:ℝ)(p:Point):ℂ:=
  regularK (g*D p)+(h:ℂ)*(4*I*(D p:ℂ))+(h:ℂ)^2*(2*I*(D p:ℂ)^2+(h:ℂ)*hKernelRem g D h p)

lemma hKernelRem_cont(g:ℝ)(D:Point→ℝ)(C:Continuous D):
    Continuous (fun q:T=>hKernelRem g D q.1 q.2):=by
  unfold hKernelRem
  have U:Continuous (fun q:T×ℝ=>g*D q.1.2):=((C.comp (continuous_snd.comp continuous_fst)).const_mul _)
  have W:Continuous (fun q:T×ℝ=>q.1.1/g*q.2):=
    ((continuous_fst.comp continuous_fst).div_const _).mul continuous_snd
  have S:Continuous (fun q:T×ℝ=>(q.2:ℂ)):=Complex.continuous_ofReal.comp continuous_snd
  have P:Continuous (fun q:T×ℝ=>(g*D q.1.2,q.1.1/g*q.2)):=U.prodMk W
  have V:Continuous (fun q:T×ℝ=>smoothSlopeTail (g*D q.1.2) (q.1.1/g*q.2)):=smoothSlopeTail_cont.comp P
  have R:Continuous (fun q:T×ℝ=>(q.2:ℂ)^2*smoothSlopeTail (g*D q.1.2) (q.1.1/g*q.2)):=(S.pow 2).mul V
  exact (circle_param_cont R).const_mul _

def hKernelExpansion(r g:ℝ)(D:Point→ℝ)(C:Continuous D):
    Expansion r (hKernel g D) (fun p=>regularK (g*D p)) (fun p=>4*I*(D p:ℂ)) (fun p=>2*I*(D p:ℂ)^2) where
  rem:=fun h p=>(h:ℂ)*hKernelRem g D h p
  identity:=fun _ _ _=>rfl
  a_cont:=regularK_cont.comp (C.const_mul _)
  b_cont:=(Complex.continuous_ofReal.comp C).const_mul _
  c_cont:=((Complex.continuous_ofReal.comp C).pow 2).const_mul _
  rem_cont:=((Complex.continuous_ofReal.comp continuous_fst).mul (hKernelRem_cont g D C)).continuousOn
  rem_zero:=by intro p;simp

lemma circle_const_complex(c:ℂ):(∫_:ℝ,c ∂circle)=c:=by
  simp [integral_const,measureReal_def,circle_mass]
lemma circle_first_complex:(∫s:ℝ,(s:ℂ) ∂circle)=1/2:=by
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_ofReal (f:=fun s:ℝ=>s),integral_id]
  norm_num

lemma smooth_scaled_integral(g h d:ℝ)(G:0<g):
    (∫s,smoothSlope (g*d) (h/g*s) ∂circle)=
    4*I*(g:ℂ)*(d:ℂ)+2*I*(g:ℂ)*(d:ℂ)^2*(h:ℂ)+
      (((h/g:ℝ):ℂ)^2*(∫s,(s:ℂ)^2*smoothSlopeTail (g*d) (h/g*s) ∂circle)):=by
  have A:Integrable (fun _:ℝ=>4*I*(g:ℂ)*(d:ℂ)) circle:=integrable_const _
  have B:Integrable (fun s:ℝ=>4*I*((g:ℂ)*(d:ℂ))^2*((h/g:ℝ):ℂ)*(s:ℂ)) circle:=
    circle_int _ (Complex.continuous_ofReal.const_mul _)
  have P:Continuous (fun s:ℝ=>(g*d,h/g*s)):=continuous_const.prodMk (continuous_id.const_mul _)
  have C:Continuous (fun s:ℝ=>smoothSlopeTail (g*d) (h/g*s)):=smoothSlopeTail_cont.comp P
  have CC:Integrable (fun s:ℝ=>((h/g:ℝ):ℂ)^2*((s:ℂ)^2*smoothSlopeTail (g*d) (h/g*s))) circle:=
    circle_int _ (((Complex.continuous_ofReal.pow 2).mul C).const_mul _)
  have AB:Integrable (fun s:ℝ=>4*I*(g:ℂ)*(d:ℂ)+4*I*((g:ℂ)*(d:ℂ))^2*((h/g:ℝ):ℂ)*(s:ℂ)) circle:=A.add B
  have E(s:ℝ):smoothSlope (g*d) (h/g*s)=
      4*I*(g:ℂ)*(d:ℂ)+4*I*((g:ℂ)*(d:ℂ))^2*((h/g:ℝ):ℂ)*(s:ℂ)+
        ((h/g:ℝ):ℂ)^2*((s:ℂ)^2*smoothSlopeTail (g*d) (h/g*s)):=by
    unfold smoothSlope
    push_cast
    ring
  simp_rw [E]
  have BI:(∫s:ℝ,4*I*((g:ℂ)*(d:ℂ))^2*((h/g:ℝ):ℂ)*(s:ℂ) ∂circle)=
      (4*I*((g:ℂ)*(d:ℂ))^2*((h/g:ℝ):ℂ))*(∫s:ℝ,(s:ℂ) ∂circle):=integral_const_mul _ _
  have CI:(∫s:ℝ,((h/g:ℝ):ℂ)^2*((s:ℂ)^2*smoothSlopeTail (g*d) (h/g*s)) ∂circle)=
      ((h/g:ℝ):ℂ)^2*(∫s:ℝ,(s:ℂ)^2*smoothSlopeTail (g*d) (h/g*s) ∂circle):=integral_const_mul _ _
  rw [integral_add AB CC,integral_add A B,BI,CI,circle_const_complex,circle_first_complex]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne'] <;> ring

theorem hKernel_scaled_actual(g h:ℝ)(D:Point→ℝ)(p:Point)(G:0<g)(H:h≠0)(B:|h/g|≤1):
    hKernel g D h p=regularK (g*D p)+∫t in (0:ℝ)..(h/g),limitSlope (g*D p) t:=by
  have E:(h/g:ℝ)≠0:=div_ne_zero H G.ne'
  have M: (∫t in (0:ℝ)..(h/g),limitSlope (g*D p) t)=
      ((h/g:ℝ):ℂ)*(∫s,limitSlope (g*D p) (h/g*s) ∂circle):=by
    have H:=intervalIntegral.smul_integral_comp_mul_left
      (f:=limitSlope (g*D p)) (a:=(0:ℝ)) (b:=(1:ℝ)) (h/g)
    rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one] at H
    change ((h/g:ℝ):ℂ)*(∫s,limitSlope (g*D p) (h/g*s) ∂circle)=_ at H
    exact H.symm
  have L:(∫s,limitSlope (g*D p) (h/g*s) ∂circle)=
      ∫s,smoothSlope (g*D p) (h/g*s) ∂circle:=by
    apply integral_congr_ae
    unfold circle
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s S
    have T:h/g*s≠0:=mul_ne_zero E S.1.ne'
    have Q:|h/g*s|≤1:=by rw [abs_mul,abs_of_pos S.1];exact mul_le_one₀ B S.1.le S.2
    exact (smoothSlope_actual _ _ T Q).symm
  rw [M,L,smooth_scaled_integral g h (D p) G]
  unfold hKernel hKernelRem
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne'] <;> ring

lemma limitSlope_flip(u t:ℝ):limitSlope (-u) (-t)= -limitSlope u t:=by
  unfold limitSlope
  rw [Real.cos_neg,Real.sin_neg,show 2*(-t)*(-u)=2*t*u by ring]
  push_cast
  ring

theorem hKernel_flip(g h:ℝ)(G:0<g)(H:h≠0)(B:|h/g|≤1)(D E:Point→ℝ)(p q:Point)
    (P:E q= -D p):hKernel g E (-h) q=hKernel g D h p:=by
  have N:|(-h)/g|≤1:=by rw [neg_div,abs_neg];exact B
  rw [hKernel_scaled_actual g _ E q G (neg_ne_zero.mpr H) N,hKernel_scaled_actual g h D p G H B,P]
  rw [show g*(-D p)= -(g*D p) by ring,regularK_even,neg_div]
  have L:=intervalIntegral.integral_comp_neg (f:=limitSlope (-(g*D p))) (a:=(0:ℝ)) (b:=h/g)
  simp only [neg_zero] at L
  simp_rw [limitSlope_flip,intervalIntegral.integral_neg] at L
  -- The exact oriented negative interval carries an extra minus.
  have E':(∫t in (0:ℝ)..(-(h/g)),limitSlope (-(g*D p)) t)=
      ∫t in (0:ℝ)..(h/g),limitSlope (g*D p) t:=by
    rw [intervalIntegral.integral_symm (-(h/g)) (0:ℝ),←L,neg_neg]
  rw [E']

#print axioms hKernelExpansion
#print axioms hKernel_scaled_actual
end AdS5CFT4.Localization.CurvatureTiltKernel
