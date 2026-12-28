import AdS5CFT4.Localization.CuspLaurentBase
/-! Exact compact circle Laurent residue of the normalized leading
literal curvature integrand. All eight terms are measured on the
ordinary two-circle product; no numerical quadrature or residue
fit is used. The binding to source jets is done independently. -/
noncomputable section
open Complex Real Set Filter MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.SchurGas

def z(t:ℝ):ℂ:=char 1 t
def zinv(t:ℝ):ℂ:=char (-1) t
def w(t:ℝ):ℂ:=z t+zinv t
def jac(t:ℝ):ℂ:=z t-zinv t
def circle2:Measure (ℝ×ℝ):=circle.prod circle

lemma z_ne(t:ℝ):z t≠0:=by
  intro H
  have E:=char_norm 1 t
  change ‖z t‖=1 at E
  rw [H,norm_zero] at E
  norm_num at E
lemma zprod(t:ℝ):z t*zinv t=1:=by unfold z zinv;rw [←char_add];norm_num [char_zero]
lemma zinv_inv(t:ℝ):zinv t=(z t)⁻¹:=by
  apply (mul_left_cancel₀ (z_ne t))
  rw [zprod,mul_inv_cancel₀ (z_ne t)]
@[fun_prop] lemma z_cont:Continuous z:=char_cont 1
@[fun_prop] lemma zinv_cont:Continuous zinv:=char_cont (-1)
@[fun_prop] lemma w_cont:Continuous w:=z_cont.add zinv_cont
@[fun_prop] lemma jac_cont:Continuous jac:=z_cont.sub zinv_cont

lemma char_pow_nat(d:ℤ)(t:ℝ)(n:ℕ):char d t^n=char ((n:ℤ)*d) t:=by
  induction n with
  | zero=>simp [char_zero]
  | succ n ih=>rw [pow_succ,ih,←char_add];congr;push_cast;ring

lemma int_char(n:ℤ):(∫t,char n t ∂circle)=if n=0 then 1 else 0:=by
  have H:=orthogonality n 0
  simp_rw [orbit_mixed,sub_zero] at H
  exact H

lemma circle_int(f:ℝ→ℂ)(F:Continuous f):Integrable f circle:=by
  unfold circle
  exact IntegrableOn.mono_set (F.continuousOn.integrableOn_compact isCompact_Icc) Ioc_subset_Icc_self
lemma int_w:(∫t,w t ∂circle)=0:=by
  unfold w z zinv
  rw [integral_add (circle_int _ (char_cont 1)) (circle_int _ (char_cont (-1))),int_char,int_char]
  norm_num

def leftA(t:ℝ):ℂ:=zinv t*z t*w t
def leftB(t:ℝ):ℂ:=jac t*z t*w t
def leftC(t:ℝ):ℂ:=jac t*z t*w t^2
def leftD(t:ℝ):ℂ:=jac t*w t*zinv t^2
@[fun_prop] lemma leftA_cont:Continuous leftA:=by unfold leftA;fun_prop
@[fun_prop] lemma leftB_cont:Continuous leftB:=by unfold leftB;fun_prop
@[fun_prop] lemma leftC_cont:Continuous leftC:=by unfold leftC;fun_prop
@[fun_prop] lemma leftD_cont:Continuous leftD:=by unfold leftD;fun_prop

lemma leftA_w(t:ℝ):leftA t=w t:=by
  unfold leftA
  rw [mul_comm (zinv t) (z t),zprod,one_mul]
lemma leftB_chars(t:ℝ):leftB t=char 3 t-char (-1) t:=by
  unfold leftB jac w z zinv
  rw [←show char 1 t^3=char 3 t by rw [char_pow_nat];norm_num]
  have H:=zinv_inv t
  change char (-1) t=(char 1 t)⁻¹ at H
  rw [H]
  field_simp [show char 1 t≠0 from z_ne t]
  ring
lemma leftC_chars(t:ℝ):leftC t=char 4 t+char 2 t-1-char (-2) t:=by
  unfold leftC jac w z zinv
  rw [←show char 1 t^4=char 4 t by rw [char_pow_nat];norm_num,
      ←show char 1 t^2=char 2 t by rw [char_pow_nat];norm_num,
      ←show char (-1) t^2=char (-2) t by rw [char_pow_nat];norm_num]
  have H:=zinv_inv t
  change char (-1) t=(char 1 t)⁻¹ at H
  rw [H]
  field_simp [show char 1 t≠0 from z_ne t]
  ring
lemma leftD_chars(t:ℝ):leftD t=1-char (-4) t:=by
  unfold leftD jac w z zinv
  rw [←show char (-1) t^4=char (-4) t by rw [char_pow_nat];norm_num]
  have H:=zinv_inv t
  change char (-1) t=(char 1 t)⁻¹ at H
  rw [H]
  field_simp [show char 1 t≠0 from z_ne t]
  ring

lemma int_A:(∫t,leftA t ∂circle)=0:=by simp_rw [leftA_w,int_w]
lemma int_B:(∫t,leftB t ∂circle)=0:=by
  simp_rw [leftB_chars]
  rw [integral_sub (circle_int _ (char_cont 3)) (circle_int _ (char_cont (-1))),int_char,int_char]
  norm_num
lemma int_C:(∫t,leftC t ∂circle)= -1:=by
  simp_rw [leftC_chars]
  have A:=circle_int _ (char_cont 4)
  have B:=circle_int _ (char_cont 2)
  have C:=circle_int _ (char_cont (-2))
  have E1:=integral_sub ((A.add B).sub (integrable_const (1:ℂ))) C
  have E2:=integral_sub (A.add B) (integrable_const (1:ℂ))
  have E3:=integral_add A B
  simp only [Pi.sub_apply,Pi.add_apply] at E1 E2 E3
  rw [E1,E2,E3,int_char,int_char,int_char,integral_const]
  norm_num [Measure.real,circle_mass]
lemma int_D:(∫t,leftD t ∂circle)=1:=by
  simp_rw [leftD_chars]
  rw [integral_sub (integrable_const _) (circle_int _ (char_cont (-4))),int_char,integral_const]
  norm_num [Measure.real,circle_mass]

def right0(t:ℝ):ℂ:=jac t*z t*w t^3
def right1(t:ℝ):ℂ:=jac t*w t^2*z t^2
def right2(t:ℝ):ℂ:=zinv t*w t^2
def right3(t:ℝ):ℂ:=jac t*w t*zinv t
def right4(t:ℝ):ℂ:=zinv t*w t*zinv t

@[fun_prop] lemma right0_cont:Continuous right0:=by unfold right0;fun_prop
@[fun_prop] lemma right1_cont:Continuous right1:=by unfold right1;fun_prop
@[fun_prop] lemma right2_cont:Continuous right2:=by unfold right2;fun_prop
@[fun_prop] lemma right3_cont:Continuous right3:=by unfold right3;fun_prop
@[fun_prop] lemma right4_cont:Continuous right4:=by unfold right4;fun_prop

def weakLeft:Fin 8→ℝ→ℂ:=![leftA,leftB,leftA,leftC,leftD,leftB,leftA,leftB]
def weakRight:Fin 8→ℝ→ℂ:=![right0,right0,right1,leftC,leftC,right2,right3,right4]
def weakCoeff:Fin 8→ℂ:=![4*I,16*I,4*I,-8*I,-16*I,-16*I,16*I,-16*I]
def weakDensity(p:ℝ×ℝ):ℂ:=∑j:Fin 8,weakCoeff j*weakLeft j p.1*weakRight j p.2

lemma weakLeft_cont(j:Fin 8):Continuous (weakLeft j):=by
  fin_cases j <;> simp [weakLeft] <;> fun_prop
lemma weakRight_cont(j:Fin 8):Continuous (weakRight j):=by
  fin_cases j <;> simp [weakRight,right0,right1,right2,right3,right4] <;> fun_prop

theorem literal_leading_residue:(∫p,weakDensity p ∂circle2)=8*I:=by
  classical
  have H(j:Fin 8):Integrable (fun p:ℝ×ℝ=>weakCoeff j*weakLeft j p.1*weakRight j p.2) circle2:=by
    have A:=circle_int _ (weakLeft_cont j)
    have B:=circle_int _ (weakRight_cont j)
    exact ((A.const_mul (weakCoeff j)).smul_prod B)
  unfold weakDensity
  rw [integral_finsetSum _ (fun j _=>H j)]
  have E(j:Fin 8):(∫p,weakCoeff j*weakLeft j p.1*weakRight j p.2 ∂circle2)=
      weakCoeff j*(∫t,weakLeft j t ∂circle)*(∫t,weakRight j t ∂circle):=by
    unfold circle2
    rw [integral_prod_mul (fun t=>weakCoeff j*weakLeft j t) (weakRight j),integral_const_mul]
  simp_rw [E]
  rw [Fin.sum_univ_succ] -- remaining finite eight-term sum
  norm_num [weakCoeff,weakLeft,weakRight,Fin.sum_univ_succ,int_A,int_B,int_C,int_D] <;> ring

#print axioms literal_leading_residue
end AdS5CFT4.Localization.CurvatureContour
