import AdS5CFT4.Protected.TauDiskCoordinates
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Actual IIB G3 coupling to the axion-dilaton disk coordinate.
For two real original odd-form tensor slots F and H, the normalized
τ₀ complex mode is G=(F−(a+ib)H)/sqrt b. The *original* nonconstant
τ kinetic form |F−τH|²/Imτ gives precisely
((1+|w|²)|G|²−2 Re(conj w G²))/(1−|w|²).
The linear-in-w cubic is the true directional derivative, not a
charge assignment or a fitted effective vertex. Signature weights
are incorporated separately in the actual tensor-slot sum. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Filter Set
open AdS5CFT4.Protected.Tau.Disk
open scoped Classical Topology ComplexConjugate

def charge(a b f h:ℝ):ℂ:=((f:ℂ)-((a:ℂ)+Complex.I*(b:ℂ))*(h:ℂ))/(Real.sqrt b:ℂ)
def original(a b f h:ℝ)(w:ℂ):ℝ:=-(normSq ((f:ℂ)-cayley a b w*(h:ℂ)))/(2*(cayley a b w).im)
def charged(g w:ℂ):ℝ:= -((1+normSq w)*normSq g-2*(conj w*g^2).re)/(2*(1-normSq w))

lemma charge_identity(a:ℝ){b:ℝ}(hb:0<b)(f h:ℝ){w:ℂ}(hw:normSq w<1):
 ((f:ℂ)-cayley a b w*(h:ℂ))*(1-w)=(Real.sqrt b:ℂ)*(charge a b f h-w*conj (charge a b f h)):=by
 unfold charge cayley
 simp only [map_div₀,map_sub,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
 field_simp [(disk_den hw),(Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne')]
 ring

lemma norm_expand(g w:ℂ):
 normSq (g-w*conj g)=(1+normSq w)*normSq g-2*(conj w*g^2).re:=by
 simp only [normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
 -- use two explicit products for a square
 simp [pow_two,Complex.mul_re,Complex.mul_im]
 ring

theorem exact_disk_kinetic(a:ℝ){b:ℝ}(hb:0<b)(f h:ℝ){w:ℂ}(hw:normSq w<1):
 original a b f h w=charged (charge a b f h) w:=by
 have E:=congrArg normSq (charge_identity a hb f h hw)
 rw [normSq_mul,normSq_mul,normSq_ofReal,Real.mul_self_sqrt hb.le,norm_expand] at E
 unfold original charged
 rw [imag_read]
 have N:normSq (1-w)≠0:=(normSq_pos.mpr (disk_den hw)).ne'
 have D:1-normSq w≠0:=(sub_pos.mpr hw).ne'
 field_simp [N,D,hb.ne']
 linear_combination -E

lemma real_axis_norm(t:ℝ)(v:ℂ):normSq ((t:ℂ)*v)=t^2*normSq v:=by rw [normSq_mul,normSq_ofReal];ring
lemma real_axis_trilinear(t:ℝ)(g v:ℂ):(conj ((t:ℂ)*v)*g^2).re=t*(conj v*g^2).re:=by
 simp [map_mul,mul_assoc,Complex.mul_re]

lemma charged_derivative(g v:ℂ):
 HasDerivAt (fun t:ℝ=>charged g ((t:ℂ)*v)) (conj v*g^2).re 0:=by
 have N:HasDerivAt (fun t:ℝ=>(1+t^2*normSq v)*normSq g-2*t*(conj v*g^2).re) (-2*(conj v*g^2).re) 0:=by
  have H:=(((hasDerivAt_pow 2 (0:ℝ)).mul_const (normSq v)).const_add 1).mul_const (normSq g)
  have D:=((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (conj v*g^2).re
  convert H.sub D using 1
  simp
 have D:HasDerivAt (fun t:ℝ=>2*(1-t^2*normSq v)) 0 0:=by
  have H:=(((hasDerivAt_pow 2 (0:ℝ)).mul_const (normSq v)).const_sub 1).const_mul 2
  convert H using 1
  simp
 have H:=N.neg.div D (by norm_num)
 unfold charged
 simp_rw [real_axis_norm,real_axis_trilinear]
 convert H using 1
 · funext t;simp only [Pi.div_apply,Pi.neg_apply];congr 1;ring
 · norm_num <;>ring

/-- Genuine local scalar directional derivative, remaining in the
upper half-plane on the whole neighborhood needed for Leibniz. -/
theorem actual_charged_vertex(a:ℝ){b:ℝ}(hb:0<b)(f h:ℝ)(v:ℂ):
 HasDerivAt (fun t:ℝ=>original a b f h ((t:ℂ)*v)) (conj v*charge a b f h^2).re 0:=by
 have C:Continuous (fun t:ℝ=>normSq ((t:ℂ)*v)):=by fun_prop
 have P:normSq (((0:ℝ):ℂ)*v)<1:=by norm_num
 have E:∀ᶠ t:ℝ in 𝓝 0,normSq ((t:ℂ)*v)<1:=
   (C.continuousAt (x:=0)).tendsto.eventually (Iio_mem_nhds P)
 apply (charged_derivative (charge a b f h) v).congr_of_eventuallyEq
 filter_upwards [E] with t ht
 exact exact_disk_kinetic a hb f h ht

#print axioms exact_disk_kinetic
#print axioms actual_charged_vertex
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
