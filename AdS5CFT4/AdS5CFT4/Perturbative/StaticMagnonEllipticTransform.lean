import AdS5CFT4.Perturbative.StaticMagnonProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # Exact complementary-parameter K and E, tangent transform on a
nonsingular quarter patch. The endpoint singularity is isolated on a
fixed compact interval using reflection before the tangent change. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Elliptic
open Real Set MeasureTheory
open scoped Topology Interval

def Z(e q:ℝ):ℝ:=Real.sqrt (cos q^2+e*sin q^2)
def K(e:ℝ):ℝ:=∫q in 0..π/2,1/Z e q
def E(e:ℝ):ℝ:=∫q in 0..π/2,Z e q

theorem rad_pos {e:ℝ}(P:0<e)(q:ℝ):0<cos q^2+e*sin q^2:=by
  have C:=Real.sin_sq_add_cos_sq q
  rcases eq_or_ne (cos q) 0 with h|h
  · rw [h] at C ⊢
    norm_num at C ⊢
    rcases C with C|C <;>rw [C] <;>norm_num
    all_goals exact P
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)
theorem Z_pos {e:ℝ}(P:0<e)(q:ℝ):0<Z e q:=Real.sqrt_pos.mpr (rad_pos P q)
theorem Z_cont(e:ℝ):Continuous (Z e):=by unfold Z;fun_prop
theorem K_cont {e:ℝ}(P:0<e):Continuous (fun q=>1/Z e q):=continuous_const.div (Z_cont e) (fun q=>(Z_pos P q).ne')
theorem Z_sq {e:ℝ}(P:0<e)(q:ℝ):Z e q^2=cos q^2+e*sin q^2:=Real.sq_sqrt (rad_pos P q).le

def w1(e t:ℝ):ℝ:=1/(Real.sqrt (1+t^2)*Real.sqrt (1+e*t^2))
def w2(e t:ℝ):ℝ:=1/(Real.sqrt (1+t^2)*Real.sqrt (e+t^2))
theorem w1_cont {e:ℝ}(P:0<e):Continuous (w1 e):=by
  unfold w1
  have A:Continuous (fun t:ℝ=>Real.sqrt (1+t^2)):=by fun_prop
  have B:Continuous (fun t:ℝ=>Real.sqrt (1+e*t^2)):=by fun_prop
  exact continuous_const.div (A.mul B) (fun t=>mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr (by positivity)).ne')
theorem w2_cont {e:ℝ}(P:0<e):Continuous (w2 e):=by
  unfold w2
  have A:Continuous (fun t:ℝ=>Real.sqrt (1+t^2)):=by fun_prop
  have B:Continuous (fun t:ℝ=>Real.sqrt (e+t^2)):=by fun_prop
  exact continuous_const.div (A.mul B) (fun t=>mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr (by positivity)).ne')

theorem cos_pos_quarter {q:ℝ}(H:q∈uIcc (0:ℝ) (π/4)):0<cos q:=by
  rw [uIcc_of_le (by positivity:(0:ℝ)≤π/4)] at H
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [H.1,Real.pi_pos],by linarith [H.2,Real.pi_pos]⟩
theorem sqrt_tan {q a b:ℝ}(C:0<cos q)(A:0≤a)(B:0≤b):
    Real.sqrt (a+b*tan q^2)*cos q=Real.sqrt (a*cos q^2+b*sin q^2):=by
  have N:0≤a+b*tan q^2:=by positivity
  rw [←Real.sqrt_sq C.le,←Real.sqrt_mul N]
  congr 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [C.ne'] <;>simp [Real.sq_sqrt (sq_nonneg (cos q))]

theorem secant {q:ℝ}(C:0<cos q):Real.sqrt (1+tan q^2)*cos q=1:=by
  have H:=sqrt_tan C (a:=1) (b:=1) (by norm_num) (by norm_num)
  simpa [add_comm,Real.sin_sq_add_cos_sq q] using H

theorem jac1 {e q:ℝ}(P:0<e)(C:0<cos q):
    w1 e (tan q)*(1/cos q^2)=1/Z e q:=by
  have A:=secant C
  have B:=sqrt_tan C (a:=1) (b:=e) (by norm_num) P.le
  simp only [one_mul] at B
  change Real.sqrt (1+e*tan q^2)*cos q=Z e q at B
  have D:0<Real.sqrt (1+tan q^2):=Real.sqrt_pos.mpr (by positivity)
  have G:0<Real.sqrt (1+e*tan q^2):=Real.sqrt_pos.mpr (by positivity)
  calc
    _=1/((Real.sqrt (1+tan q^2)*cos q)*(Real.sqrt (1+e*tan q^2)*cos q)):=by
      unfold w1
      field_simp [C.ne',D.ne',G.ne'] <;>ring
    _=_:=by rw [A,B,one_mul]
theorem jac2 {e q:ℝ}(P:0<e)(C:0<cos q):
    w2 e (tan q)*(1/cos q^2)=1/Z e (π/2-q):=by
  have A:=secant C
  have B:=sqrt_tan C (a:=e) (b:=1) P.le (by norm_num)
  have J:Z e (π/2-q)=Real.sqrt (e*cos q^2+sin q^2):=by
    unfold Z
    rw [Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
    congr 1
    ring
  rw [J]
  simp only [one_mul] at B
  have D:0<Real.sqrt (1+tan q^2):=Real.sqrt_pos.mpr (by positivity)
  have G:0<Real.sqrt (e+tan q^2):=Real.sqrt_pos.mpr (by positivity)
  calc
    _=1/((Real.sqrt (1+tan q^2)*cos q)*(Real.sqrt (e+tan q^2)*cos q)):=by
      unfold w2
      field_simp [C.ne',D.ne',G.ne'] <;>ring
    _=_:=by rw [A,B,one_mul]

theorem tan_jet_cont:ContinuousOn (fun q:ℝ=>1/cos q^2) (uIcc (0:ℝ) (π/4)):=
  continuousOn_const.div ((Real.continuous_cos.pow 2).continuousOn) (fun q h=>pow_ne_zero 2 (cos_pos_quarter h).ne')
theorem tan_change(g:ℝ→ℝ)(C:Continuous g):
    (∫q in 0..π/4,g (tan q)*(1/cos q^2))=∫t in 0..1,g t:=by
  have H:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/4)
    (g:=g) (fun q h=>by simpa [one_div] using Real.hasDerivAt_tan (cos_pos_quarter h).ne') tan_jet_cont C
  rw [Real.tan_zero,Real.tan_pi_div_four] at H
  exact H

theorem transform {e:ℝ}(P:0<e):K e=(∫t in 0..1,w1 e t)+(∫t in 0..1,w2 e t):=by
  have A:(∫q in 0..π/4,1/Z e q)=∫t in 0..1,w1 e t:=by
    rw [←tan_change _ (w1_cont P)]
    apply intervalIntegral.integral_congr
    intro q h
    exact (jac1 P (cos_pos_quarter h)).symm
  have B:(∫q in 0..π/4,1/Z e (π/2-q))=∫t in 0..1,w2 e t:=by
    rw [←tan_change _ (w2_cont P)]
    apply intervalIntegral.integral_congr
    intro q h
    exact (jac2 P (cos_pos_quarter h)).symm
  have R:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/4) (fun q=>1/Z e q) (π/2)
  simp only [sub_zero,show π/2-π/4=π/4 by ring] at R
  unfold K
  rw [←intervalIntegral.integral_add_adjacent_intervals ((K_cont P).intervalIntegrable (μ:=volume) 0 (π/4))
    ((K_cont P).intervalIntegrable (μ:=volume) (π/4) (π/2)),A,←R,B]

end AdS5CFT4.Perturbative.StaticMagnon.Elliptic
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.transform
