import AdS5CFT4.Gauge.RCurrentColliderAmplitude
import AdS5CFT4.Gauge.HTLSphere
/-! Genuine S² angular normalization in the actual equal-area
momentum chart (prior Gram determinant 1). Compute every component
second moment from elementary definite integrals. This supplies
the independent angular mean for arbitrary complex current sources. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentCollider
open Real Complex MeasureTheory Set Finset
open AdS5CFT4.Gauge.Collider (S)
open AdS5CFT4.Gauge.HTL (spatial radius root_sq)
open scoped Interval

def az(i:S)(φ:ℝ):ℝ:=![Real.cos φ,Real.sin φ,1] i
def amp(u:ℝ)(i:S):ℝ:=if i=2 then u else radius u
def azMoment(i j:S):ℝ:=∫φ in (0:ℝ)..2*π,az i φ*az j φ
def phiMoment(u:ℝ)(i j:S):ℝ:=∫φ in (0:ℝ)..2*π,spatial u φ i*spatial u φ j
def average(F:ℝ→ℝ→ℝ):ℝ:=(∫u in (-1:ℝ)..1,∫φ in (0:ℝ)..2*π,F u φ)/(4*π)
def second(i j:S):ℝ:=average (fun u φ=>spatial u φ i*spatial u φ j)

theorem spatial_split(u φ:ℝ)(i:S):spatial u φ i=amp u i*az i φ:=by
  fin_cases i <;>norm_num [spatial,amp,az]

theorem azimuth_values(i j:S):
    azMoment i j=if i=j then if i=2 then 2*π else π else 0:=by
  fin_cases i <;> fin_cases j <;>norm_num [azMoment,az] <;>
    first
    | (simp_rw [←pow_two];rw [integral_cos_sq];norm_num [Real.cos_two_pi,Real.sin_two_pi] <;>ring)
    | (simp_rw [←pow_two];rw [integral_sin_sq];norm_num [Real.cos_two_pi,Real.sin_two_pi] <;>ring)
    | (rw [integral_sin_mul_cos₁];norm_num [Real.sin_two_pi])
    | (simp_rw [mul_comm (Real.cos _) (Real.sin _)];rw [integral_sin_mul_cos₁];norm_num [Real.sin_two_pi])
    | (rw [integral_cos];norm_num [Real.sin_two_pi])
    | (rw [integral_sin];norm_num [Real.cos_two_pi])
    | (rw [intervalIntegral.integral_const];norm_num;ring)

theorem phi_actual(u:ℝ)(i j:S):phiMoment u i j=amp u i*amp u j*azMoment i j:=by
  unfold phiMoment azMoment
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro φ _
  change spatial u φ i*spatial u φ j=_
  rw [spatial_split,spatial_split]
  ring

theorem phi_cont(i j:S):Continuous (fun u=>phiMoment u i j):=by
  simp_rw [phi_actual]
  have A(i:S):Continuous (fun u=>amp u i):=by unfold amp;split_ifs <;> first | exact continuous_id | (unfold radius;fun_prop)
  exact ((A i).mul (A j)).mul continuous_const

theorem phi_diagonal {u:ℝ}(hu:u∈Icc (-1:ℝ) 1)(i j:S):
    phiMoment u i j=if i=j then (if i=2 then 2*π*u^2 else π*(1-u^2)) else 0:=by
  have H:u^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤1+u by linarith [hu.1])]
  rw [phi_actual,azimuth_values]
  by_cases E:i=j
  · subst j
    by_cases h:i=2
    · simp [amp,h];ring
    · simp [amp,h]
      rw [show radius u*radius u=(radius u)^2 by ring,root_sq H];ring
  · simp [E]

theorem second_exact(i j:S):second i j=if i=j then (1:ℝ)/3 else 0:=by
  unfold second average
  change (∫u in (-1:ℝ)..1,phiMoment u i j)/(4*π)=_
  have A:(∫u in (-1:ℝ)..1,phiMoment u i j)=
      ∫u in (-1:ℝ)..1,if i=j then (if i=2 then 2*π*u^2 else π*(1-u^2)) else 0:=by
    apply intervalIntegral.integral_congr
    intro u hu
    exact phi_diagonal (by simpa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hu) i j
  rw [A]
  by_cases E:i=j
  · subst j
    by_cases h:i=2
    · simp only [h,if_true]
      rw [intervalIntegral.integral_const_mul,integral_pow]
      norm_num
      field_simp [Real.pi_ne_zero] <;>ring
    · simp only [if_true,if_neg h]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f:=fun _:ℝ=>1) (g:=fun u:ℝ=>u^2)
        (continuous_const.intervalIntegrable _ _) (continuous_pow 2 |>.intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_pow]
      norm_num
      field_simp [Real.pi_ne_zero] <;>ring
  · simp [E]

def coeff(ε:Pol)(i j:S):ℝ:=(ε i).re*(ε j).re+(ε i).im*(ε j).im
def dot(ε:Pol)(n:S→ℝ):ℂ:=∑i:S,ε i*(n i:ℂ)
def longitudinalAt(ε:Pol)(u φ:ℝ):ℝ:=Complex.normSq (dot ε (spatial u φ))

theorem actual_norm_expansion(ε:Pol)(n:S→ℝ):
    Complex.normSq (dot ε n)=∑i:S,∑j:S,coeff ε i j*n i*n j:=by
  simp [dot,coeff,Complex.normSq_apply,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im]
  ring

theorem coeff_diagonal (ε:Pol)(i:S):coeff ε i i=Complex.normSq (ε i):=by
  simp [coeff,Complex.normSq_apply]

theorem finite_integral {ι:Type*}[Fintype ι](f:ι→ℝ→ℝ)(C:∀i,Continuous (f i))(a b:ℝ):
    (∫u in a..b,∑i:ι,f i u)=∑i:ι,∫u in a..b,f i u:=
  intervalIntegral.integral_finsetSum (fun i _=>(C i).intervalIntegrable _ _)

theorem angular_longitudinal(ε:Pol):average (longitudinalAt ε)=norm2 ε/3:=by
  have c(i:S)(u:ℝ):Continuous (fun φ=>spatial u φ i):=by
    simp_rw [spatial_split]
    have A:Continuous (az i):=by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
      · exact continuous_const
    exact continuous_const.mul A
  have J(u:ℝ)(i j:S):
      (∫φ in (0:ℝ)..2*π,coeff ε i j*spatial u φ i*spatial u φ j)=coeff ε i j*phiMoment u i j:=by
    unfold phiMoment
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro φ _;ring
  have inner(u:ℝ):
      (∫φ in (0:ℝ)..2*π,longitudinalAt ε u φ)=∑i:S,∑j:S,coeff ε i j*phiMoment u i j:=by
    unfold longitudinalAt
    simp_rw [actual_norm_expansion]
    rw [finite_integral (fun i φ=>∑j:S,coeff ε i j*spatial u φ i*spatial u φ j)
      (fun i=>continuous_finsetSum _ (fun j _=>(continuous_const.mul (c i u)).mul (c j u))) _ _]
    congr 1
    ext i
    rw [finite_integral (fun j φ=>coeff ε i j*spatial u φ i*spatial u φ j)
      (fun j=>(continuous_const.mul (c i u)).mul (c j u)) _ _]
    simp_rw [J]
  have outer:
      (∫u in (-1:ℝ)..1,∑i:S,∑j:S,coeff ε i j*phiMoment u i j)=
        ∑i:S,∑j:S,coeff ε i j*(∫u in (-1:ℝ)..1,phiMoment u i j):=by
    rw [finite_integral (fun i u=>∑j:S,coeff ε i j*phiMoment u i j)
       (fun i=>continuous_finsetSum _ (fun j _=>continuous_const.mul (phi_cont i j))) _ _]
    congr 1;ext i
    rw [finite_integral (fun j u=>coeff ε i j*phiMoment u i j) (fun j=>continuous_const.mul (phi_cont i j)) _ _]
    simp_rw [intervalIntegral.integral_const_mul]
  have H(i j:S):(∫u in (-1:ℝ)..1,phiMoment u i j)=4*π*(if i=j then (1:ℝ)/3 else 0):=by
    have E:=second_exact i j
    unfold second average at E
    change (∫u in (-1:ℝ)..1,phiMoment u i j)/(4*π)=_ at E
    field_simp [Real.pi_ne_zero] at E ⊢
    linear_combination E
  unfold average
  simp_rw [inner]
  rw [outer]
  simp_rw [H]
  norm_num [Fin.sum_univ_three,coeff_diagonal,norm2]
  field_simp [Real.pi_ne_zero] <;>ring
#print axioms azimuth_values
#print axioms second_exact
#print axioms angular_longitudinal
end AdS5CFT4.Gauge.RCurrentCollider
