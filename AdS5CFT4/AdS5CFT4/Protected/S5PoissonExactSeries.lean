import AdS5CFT4.Protected.TenGreenProductTower
import AdS5CFT4.Protected.TenGreenZonalTrace

/-! The measured angular identity has a positive Abel/Poisson
regulator intrinsically on S⁵. Its true generating kernel is
(1−r²)/(π³(1−2r cosγ+r²)^3), independently of the prior ten-dimensional
massless Green function with quartic denominator. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.Poisson
open Complex Finset
open AdS5CFT4.Moduli.Multipoles
open TenGreen
open scoped BigOperators

def terms(z w:ℂ)(n:ℕ):ℂ:=convolution (indexPow 2 z) (indexPow 1 w) n+convolution (indexPow 1 z) (indexPow 2 w) n
lemma term_read{z w b c:ℂ}(sm:z+w=2*b)(pr:z*w=c)(n:ℕ):terms z w n=((n:ℂ)+2)*gegen n b c:=by
 unfold terms convolution;rw [←sum_add_distrib,roots_G n _ _ _ _ sm pr,Finset.mul_sum]
 apply sum_congr rfl;intro ij hij
 have H:ij.1+ij.2=n:=mem_antidiagonal.mp hij
 have E:(n:ℂ)=(ij.1:ℂ)+(ij.2:ℂ):=by exact_mod_cast H.symm
 unfold indexPow;rw [E];ring
lemma sum_terms{z w:ℂ}(hz:‖z‖<1)(hw:‖w‖<1):
 HasSum (terms z w) ((1+z)/(1-z)^3*(1/(1-w)^2)+(1/(1-z)^2)*((1+w)/(1-w)^3)):=by
 have A:=cauchy (has_two hz) (has_one hw) (abs_index 2 hz (fun h=>(has_two h).summable)) (abs_index 1 hw (fun h=>(has_one h).summable))
 have B:=cauchy (has_one hz) (has_two hw) (abs_index 1 hz (fun h=>(has_one h).summable)) (abs_index 2 hw (fun h=>(has_two h).summable))
 exact A.add B
lemma denominator{z w:ℂ}(hz:‖z‖<1)(hw:‖w‖<1):
 (1+z)/(1-z)^3*(1/(1-w)^2)+(1/(1-z)^2)*((1+w)/(1-w)^3)=2*(1-z*w)/((1-z)*(1-w))^3:=by
 field_simp [nonzero_den hz,nonzero_den hw];ring

theorem roots_Poisson {z w b c:ℂ}(hz:‖z‖<1)(hw:‖w‖<1)(sm:z+w=2*b)(pr:z*w=c):
 HasSum (fun n:ℕ=>((n:ℂ)+2)*gegen n b c) (2*(1-c)/(1-2*b+c)^3):=by
 have Q:=sum_terms hz hw
 rw [denominator hz hw,show (1-z)*(1-w)=1-2*b+c by rw [←sm,←pr];ring,pr] at Q
 convert Q using 1
 funext n;exact (term_read sm pr n).symm

theorem circle_expansion{t r:ℝ}(ht:|t|≤1)(hr:0<r)(h1:r<1):
 HasSum (fun n:ℕ=>((n:ℂ)+2)*gegen n (t:ℂ) 1*(r:ℂ)^n/(2*(Real.pi:ℂ)^3))
 (((1-(r:ℂ)^2))/((Real.pi:ℂ)^3*(1-2*(t:ℂ)*(r:ℂ)+(r:ℂ)^2)^3)):=by
 let u:=phase t (1^2)
 obtain ⟨sm,pr,nr⟩:=phase_properties (show 0≤(1:ℝ) by norm_num) ht
 change u+star u=2*(t:ℂ) at sm
 have pr':u*star u=1:=by simpa [u] using pr
 have nr':‖u‖=1:=nr
 have hz:‖(r:ℂ)*u‖<1:=by simpa [norm_mul,nr',Real.norm_of_nonneg hr.le] using h1
 have hw:‖(r:ℂ)*star u‖<1:=by simpa [norm_mul,nr',Real.norm_of_nonneg hr.le] using h1
 have M:(r:ℂ)*u+(r:ℂ)*star u=2*((t:ℂ)*(r:ℂ)):=by linear_combination (r:ℂ)*sm
 have P:(r:ℂ)*u*((r:ℂ)*star u)=(r:ℂ)^2:=by linear_combination (r:ℂ)^2*pr'
 have H:=roots_Poisson hz hw M P
 have e(n:ℕ):gegen n ((t:ℂ)*(r:ℂ)) ((r:ℂ)^2)=gegen n (t:ℂ) 1*(r:ℂ)^n:=by
  rw [roots_G n _ _ _ _ M P,roots_G n _ _ _ _ sm pr',Finset.sum_mul]
  apply sum_congr rfl;intro ij hij
  have E:ij.1+ij.2=n:=mem_antidiagonal.mp hij
  rw [←E,pow_add,mul_pow,mul_pow];ring
 have Q:=H.div_const (2*(Real.pi:ℂ)^3)
 convert Q using 1
 · funext n;rw [e];ring
 · simp only [div_eq_mul_inv,mul_inv_rev]
   ring

open RoundFive TenGreen.Zonal AdS5CFT4.Localization.InstantonComplexSphere

def cosValue(s t:S):ℝ:=(scalar (real6 s) (real6 t)).re
lemma cos_read(s t:S):scalar (real6 s) (real6 t)=(cosValue s t:ℂ):=by
 have H:=TenGreen.Product.physical_angle (image.symm s) (image.symm t)
 rw [image.apply_symm_apply,image.apply_symm_apply] at H
 unfold cosValue;rw [H,Complex.ofReal_re]
lemma cos_bound(s t:S):|cosValue s t|≤1:=by
 have H:=TenGreen.Product.physical_angle (image.symm s) (image.symm t)
 rw [image.apply_symm_apply,image.apply_symm_apply] at H
 unfold cosValue;rw [H,Complex.ofReal_re];exact TenGreen.Product.angular_bound _ _

def kernel(r:ℝ)(s t:S):ℝ:=(1-r^2)/(Real.pi^3*(1-2*r*cosValue s t+r^2)^3)
lemma kernel_pos {r:ℝ}(hr:0<r)(h1:r<1)(s t:S):0<kernel r s t:=by
 have C:=le_of_abs_le (cos_bound s t)
 have E:0<1-2*r*cosValue s t+r^2:=by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr C),sq_pos_of_pos (show 0<1-r by linarith)]
 unfold kernel;exact div_pos (by nlinarith [mul_pos (show 0<1-r by linarith) (show 0<1+r by positivity)]) (by positivity)

theorem actual_series{r:ℝ}(hr:0<r)(h1:r<1)(s t:S):
 HasSum (fun k:ℕ=>(r:ℂ)^k*projector s t k) (kernel r s t:ℂ):=by
 have H:=circle_expansion (cos_bound s t) hr h1
 unfold projector kernel
 simp_rw [value_is_gegen,cos_read]
 convert H using 1
 · funext k;ring
 · push_cast;ring

#print axioms roots_Poisson
#print axioms actual_series
end AdS5CFT4.Protected.S5Packet.Poisson
