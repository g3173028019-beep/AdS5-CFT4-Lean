import AdS5CFT4.Gauge.ROpticalIngoing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Exact real-frequency spectral shape of the Maxwell source factor
Euler's independent reflection identity, applied twice, reduces the
complex-source norm to πw sinh(πw)/(cosh(πw)−cos(πw)). -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Real
open scoped ComplexConjugate

def spectralShape (w:ℝ):=Real.pi*w*Real.sinh (Real.pi*w)/(Real.cosh (Real.pi*w)-Real.cos (Real.pi*w))

private theorem mirror {z:ℂ} (n:z≠0):Complex.Gamma (1+z)*Complex.Gamma (1-z)=Real.pi*z/Complex.sin (Real.pi*z):=by
  rw [add_comm (1:ℂ),Complex.Gamma_add_one _ n,mul_assoc,Complex.Gamma_mul_Gamma_one_sub];ring

private theorem vertical_gamma {w:ℝ} (p:0<w):
    normSq (Complex.Gamma (1-(w:ℂ)*I))=Real.pi*w/Real.sinh (Real.pi*w):=by
  let z:= -(w:ℂ)*I
  have nz:z≠0:=mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr p.ne')) I_ne_zero
  have e:conj (1+z)=1-z:=by simp [z]
  have s:Complex.sin (Real.pi*z)= -(Real.sinh (Real.pi*w):ℂ)*I:=by
    rw [show (Real.pi:ℂ)*z= -(((Real.pi*w:ℝ):ℂ)*I) by dsimp [z];push_cast;ring,Complex.sin_neg,Complex.sin_mul_I,←ofReal_sinh];ring
  have n:Real.sinh (Real.pi*w)≠0:=(Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos p)).ne'
  have q:((normSq (Complex.Gamma (1+z)):ℝ):ℂ)=Real.pi*z/Complex.sin (Real.pi*z):=by
    rw [←mul_conj,←Complex.Gamma_conj,e,mirror nz]
  have V:1-(w:ℂ)*I=1+z:=by dsimp [z];ring
  apply ofReal_injective;rw [V,q,s];unfold z;push_cast;field_simp [ofReal_ne_zero.mpr n,I_ne_zero] <;> ring

private theorem diagonal_sine (w:ℝ):
    normSq (Complex.sin (Real.pi*aOpt w))=(Real.cosh (Real.pi*w)-Real.cos (Real.pi*w))/2:=by
  let u:=Real.pi*w/2
  have q:Real.pi*w=2*u:=by dsimp [u];ring
  have z:(Real.pi:ℂ)*aOpt w=(u:ℂ)+(-u:ℂ)*I:=by unfold aOpt;dsimp [u];push_cast;ring
  rw [z,Complex.sin_add_mul_I,Complex.cosh_neg,Complex.sinh_neg,←ofReal_sin,←ofReal_cosh,←ofReal_cos,←ofReal_sinh]
  rw [q,Real.cosh_two_mul,Real.cos_two_mul']
  rw [normSq_apply];simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    add_zero,sub_zero,zero_sub,one_mul,mul_one,zero_add,neg_zero,neg_re,neg_im]
  have c:=congrArg (fun z:ℝ=>2*Real.sinh u^2*z) (Real.sin_sq_add_cos_sq u)
  have h:=congrArg (fun z:ℝ=>(2*Real.sin u^2-1)*z) (Real.cosh_sq_sub_sinh_sq u)
  nlinarith [Real.sin_sq_add_cos_sq u,c,h]

theorem exact_shape {w:ℝ} (p:0<w):
    (normSq (connection (aOpt w) (bOpt w)))⁻¹=spectralShape w:=by
  let a:=aOpt (w:ℂ);let b:=bOpt (w:ℂ)
  have a0:a≠0:=by intro h;have e:=congrArg Complex.re h;simp [a,aOpt,mul_re] at e;linarith
  have c:1+a+b=1-(w:ℂ)*I:=by unfold a b aOpt bOpt;ring
  have B:1+b=conj (1-a):=by unfold b a bOpt aOpt;simp only [map_sub,map_one,map_div₀,map_mul,map_ofNat,conj_I,conj_ofReal];ring
  have A:normSq a=w^2/2:=by unfold a aOpt;rw [normSq_apply];simp [mul_re,mul_im];ring
  have N:normSq (Complex.Gamma (1+a)*Complex.Gamma (1+b))=
      Real.pi^2*(w^2/2)/((Real.cosh (Real.pi*w)-Real.cos (Real.pi*w))/2):=by
    rw [B,Complex.Gamma_conj,normSq_mul,normSq_conj,←normSq_mul,mirror a0,normSq_div,normSq_mul,
      normSq_ofReal,A,diagonal_sine]
    ring
  change (normSq (connection a b))⁻¹=_
  rw [connection,normSq_div,N,c,vertical_gamma p]
  unfold spectralShape
  have z:Real.pi*w≠0:=mul_ne_zero Real.pi_ne_zero p.ne'
  have h:Real.cosh (Real.pi*w)-Real.cos (Real.pi*w)≠0:=sub_ne_zero.mpr
    (ne_of_gt ((Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr z)))
  have s:Real.sinh (Real.pi*w)≠0:=(Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos p)).ne'
  field_simp [h,s,Real.pi_ne_zero,p.ne'] <;> ring
#print axioms exact_shape
end AdS5CFT4.Gauge.ROptics.Source
