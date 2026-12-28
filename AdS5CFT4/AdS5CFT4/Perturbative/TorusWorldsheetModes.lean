import AdS5CFT4.Perturbative.TorusDomainVolume
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual world-sheet torus chart z=u+τv, local metric and
normalized coordinate measure. The Fourier modes in the
physical Green expansion are exp(2πi(mv−nu)); the quadratic
lattice denominator is derived from their actual Laplacian
eigenvalue, not defined as an arbitrary mode mass. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex Matrix MeasureTheory Finset Set
open scoped Matrix

def coordX(x u v:ℝ):ℝ:=u+x*v
def coordY(y u v:ℝ):ℝ:=y*v
def chartJ(x y:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1,x;0,y]
def chartMetric(x y:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=(chartJ x y)ᵀ*chartJ x y

theorem coord_jets(x y u v:ℝ):
    HasDerivAt (fun t=>coordX x t v) 1 u ∧
    HasDerivAt (fun t=>coordX x u t) x v ∧
    HasDerivAt (fun t=>coordY y t v) 0 u ∧
    HasDerivAt (fun t=>coordY y u t) y v:=by
  unfold coordX coordY
  refine ⟨(hasDerivAt_id u).add_const _,?_,hasDerivAt_const _ _,?_⟩
  · simpa using ((hasDerivAt_id v).const_mul x).const_add u
  · simpa using (hasDerivAt_id v).const_mul y

theorem chart_det(x y:ℝ):det (chartJ x y)=y:=by simp [chartJ,det_fin_two]
theorem chart_metric_entries(x y:ℝ):
    chartMetric x y=!![1,x;x,x^2+y^2]:=by
  ext i j
  rw [chartMetric,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Fin.sum_univ_two,chartJ]
  fin_cases i <;> fin_cases j <;> simp <;> ring

def inverseMetric(x y:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![(x^2+y^2)/y^2,-x/y^2;-x/y^2,1/y^2]

theorem measured_inverse(x y:ℝ)(hy:0<y):
    chartMetric x y*inverseMetric x y = 1:=by
  rw [chart_metric_entries]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_two,inverseMetric]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> field_simp [hy.ne'] <;>ring

theorem normalized_cell_mass(x y:ℝ)(hy:0<y):
    (∫u in (0:ℝ)..1,∫v in (0:ℝ)..1,det (chartJ x y)/y)=1:=by
  rw [chart_det,div_self hy.ne']
  simp

def coeff(k:ℤ):ℂ:=(k:ℂ)*(2*(Real.pi:ℂ)*I)
def character(k:ℤ)(t:ℝ):ℂ:=Complex.exp (coeff k*t)
def mode(m n:ℤ)(u v:ℝ):ℂ:=character (-n) u*character m v

theorem mode_formula(m n:ℤ)(u v:ℝ):
    mode m n u v=Complex.exp (2*(Real.pi:ℂ)*I*((m:ℂ)*v-(n:ℂ)*u)):=by
  unfold mode character coeff
  rw [←Complex.exp_add]
  push_cast
  ring_nf

theorem char_jet(k:ℤ)(t:ℝ):
    HasDerivAt (character k) (coeff k*character k t) t:=by
  unfold character
  have H:=((hasDerivAt_id (t:ℂ)).const_mul (coeff k)).comp_ofReal
  convert H.cexp using 1 <;> simp <;>ring

theorem char_unit_norm(k:ℤ)(t:ℝ):‖character k t‖=1:=by
  unfold character coeff
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem char_mean(k:ℤ):
    (∫ t in (0:ℝ)..1,character k t)=(if k=0 then 1 else 0):=by
  by_cases hk:k=0
  · subst k
    simp [character,coeff]
  · rw [if_neg hk]
    have N:coeff k≠0:=by
      unfold coeff
      exact mul_ne_zero (Int.cast_ne_zero.mpr hk) (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    unfold character
    rw [integral_exp_mul_complex N]
    simp only [Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,coeff,
      exp_int_mul_two_pi_mul_I,sub_self,zero_div]

def Laplacian(x y:ℝ)(f:ℝ→ℝ→ℂ)(u v:ℝ):ℂ:=
  (((x^2+y^2)/y^2:ℝ):ℂ)*deriv (fun s=>deriv (fun t=>f t v) s) u
  - ((2*x/y^2:ℝ):ℂ)*deriv (fun s=>deriv (fun t=>f s t) v) u
  + ((1/y^2:ℝ):ℂ)*deriv (fun s=>deriv (fun t=>f u t) s) v

theorem mode_jet_u(m n:ℤ)(u v:ℝ):
    HasDerivAt (fun t=>mode m n t v) (coeff (-n)*mode m n u v) u:=by
  convert (char_jet (-n) u).mul_const (character m v) using 1
  · rfl
  · unfold mode
    ring

theorem mode_jet_v(m n:ℤ)(u v:ℝ):
    HasDerivAt (mode m n u) (coeff m*mode m n u v) v:=by
  convert (char_jet m v).const_mul (character (-n) u) using 1
  · rfl
  · unfold mode
    ring

def momentumSq(x y:ℝ)(m n:ℤ):ℝ:=(m+x*n)^2+(y*n)^2

theorem momentum_pos(x y:ℝ)(hy:0<y)(m n:ℤ)(h:(m,n)≠(0,0)):
    0<momentumSq x y m n:=by
  by_cases hn:n=0
  · have hm:m≠0:=by intro E;apply h;simp [E,hn]
    simpa [momentumSq,hn] using sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm : (m:ℝ)≠0)
  · unfold momentumSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hy.ne' (Int.cast_ne_zero.mpr hn)))

theorem mode_laplace(x y:ℝ)(hy:0<y)(m n:ℤ)(u v:ℝ):
    Laplacian x y (mode m n) u v=
      ((-4*Real.pi^2*momentumSq x y m n/y^2:ℝ):ℂ)*mode m n u v:=by
  have U(s:ℝ):deriv (fun t=>mode m n t v) s=coeff (-n)*mode m n s v:=(mode_jet_u m n s v).deriv
  have V(s:ℝ):deriv (fun t=>mode m n u t) s=coeff m*mode m n u s:=(mode_jet_v m n u s).deriv
  have W(s:ℝ):deriv (fun t=>mode m n s t) v=coeff m*mode m n s v:=(mode_jet_v m n s v).deriv
  unfold Laplacian
  simp_rw [U,V,W]
  rw [((mode_jet_u m n u v).const_mul (coeff (-n))).deriv,
    ((mode_jet_u m n u v).const_mul (coeff m)).deriv,
    ((mode_jet_v m n u v).const_mul (coeff m)).deriv]
  unfold coeff momentumSq
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring_nf
  rw [I_sq]
  ring

theorem mode_mean(m n:ℤ):
    (∫u in (0:ℝ)..1,∫v in (0:ℝ)..1,mode m n u v)=if (m,n)=(0,0) then 1 else 0:=by
  unfold mode
  simp_rw [intervalIntegral.integral_const_mul,char_mean]
  rw [intervalIntegral.integral_mul_const,char_mean]
  by_cases hm:m=0 <;> by_cases hn:n=0 <;> simp [hm,hn]
#print axioms chart_metric_entries
#print axioms chart_det
#print axioms measured_inverse
#print axioms normalized_cell_mass
#print axioms mode_laplace
#print axioms mode_mean
end AdS5CFT4.Perturbative.Torus
