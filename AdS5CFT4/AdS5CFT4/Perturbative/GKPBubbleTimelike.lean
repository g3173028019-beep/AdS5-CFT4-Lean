import AdS5CFT4.Perturbative.GKPBubbleMomentum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Below the equal-mass physical threshold the parameter
denominator is strictly positive on the entire compact
Feynman interval. Its real antiderivative and threshold
limit are constructed from actual derivatives. The
variable z is now the continued invariant, not a negative
squared norm of a real Euclidean momentum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKPBubble
open Real Set MeasureTheory Filter
open scoped Interval Topology

def arcPrimitive(b d x:ℝ):ℝ:=2/(b*d)*arctan ((2*x-1)*b/d)

theorem arc_denominator {b d:ℝ}(D:0< d)(x:ℝ):
    1+((2*x-1)*b/d)^2=(d^2+b^2*(2*x-1)^2)/d^2:=by
  field_simp [D.ne']
  <;>ring

theorem arc_scalar {b d:ℝ}(B:0< b)(D:0< d)(x:ℝ):
    2/(b*d)*(1/(1+((2*x-1)*b/d)^2)*(2*b/d))=4/(d^2+b^2*(2*x-1)^2):=by
  rw [arc_denominator D x]
  have E:0< d^2+b^2*(2*x-1)^2:=by positivity
  field_simp [B.ne',D.ne',E.ne']
  <;>ring

set_option maxHeartbeats 500000 in
theorem arc_deriv {b d:ℝ}(B:0< b)(D:0< d)(x:ℝ):
    HasDerivAt (arcPrimitive b d) (4/(d^2+b^2*(2*x-1)^2)) x:=by
  have H:HasDerivAt (fun y:ℝ=>(2*y-1)*b/d) (2*b/d) x:=by
    simpa only [mul_one] using ((((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const 1).mul_const b).div_const d
  have J:=((hasDerivAt_arctan ((2*x-1)*b/d)).comp x H).const_mul (2/(b*d))
  change HasDerivAt (arcPrimitive b d) (2/(b*d)*(1/(1+((2*x-1)*b/d)^2)*(2*b/d))) x at J
  rw [arc_scalar B D x] at J
  exact J

theorem arc_integral {b d:ℝ}(B:0< b)(D:0< d):
    (∫x in Ioo (0:ℝ) 1,4/(d^2+b^2*(2*x-1)^2))=
      4/(b*d)*arctan (b/d):=by
  have C0:Continuous (fun x:ℝ=>d^2+b^2*(2*x-1)^2):=by fun_prop
  have C:Continuous (fun x:ℝ=>4/(d^2+b^2*(2*x-1)^2)):=continuous_const.div C0 (fun x=>(show 0 < d^2+b^2*(2*x-1)^2 by positivity).ne')
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>arc_deriv B D x)
      (C.intervalIntegrable _ _)]
  unfold arcPrimitive
  rw [show ((2:ℝ)*1-1)*b/d=b/d by ring,show ((2:ℝ)*0-1)*b/d= -(b/d) by ring,arctan_neg]
  ring

theorem below_threshold_den {m r x:ℝ}(R:0< r)(T:r<4*m):
    massDen m m (-r) x=((4*m-r)+r*(2*x-1)^2)/4:=by
  unfold massDen affine
  ring

theorem equal_mass_timelike {m r:ℝ}(R:0< r)(T:r<4*m):
    parameterBubble m m (-r)=
      arctan (sqrt r/sqrt (4*m-r))/(π*sqrt r*sqrt (4*m-r)):=by
  have B:0< sqrt r:=sqrt_pos_of_pos R
  have D:0< sqrt (4*m-r):=sqrt_pos_of_pos (sub_pos.mpr T)
  have E(x:ℝ):1/massDen m m (-r) x=4/((sqrt (4*m-r))^2+(sqrt r)^2*(2*x-1)^2):=by
    rw [below_threshold_den R T,sq_sqrt R.le,sq_sqrt (sub_pos.mpr T).le]
    have Q:0< 4*m-r+r*(2*x-1)^2:=add_pos_of_pos_of_nonneg (sub_pos.mpr T) (by positivity)
    field_simp [Q.ne']
  unfold parameterBubble
  simp_rw [E]
  rw [arc_integral B D]
  field_simp [pi_ne_zero,B.ne',D.ne']
  <;>ring

theorem two_massive_boson_values:
    parameterBubble 2 2 (-4)=1/16 ∧
    parameterBubble 4 4 (-4)=1/(24*sqrt 3):=by
  constructor
  · rw [equal_mass_timelike (by norm_num:0 < (4:ℝ)) (by norm_num:4<4*(2:ℝ))]
    rw [show sqrt (4:ℝ)=2 by norm_num,show 4*(2:ℝ)-4=4 by norm_num]
    rw [show sqrt (4:ℝ)=2 by norm_num]
    norm_num [arctan_one]
    field_simp [pi_ne_zero] <;> norm_num
  · rw [equal_mass_timelike (by norm_num:0 < (4:ℝ)) (by norm_num:4<4*(4:ℝ))]
    rw [show sqrt (4:ℝ)=2 by norm_num,show 4*(4:ℝ)-4=12 by norm_num,
      show (12:ℝ)=4*3 by norm_num,sqrt_mul (by norm_num:0 ≤ (4:ℝ)),
      show sqrt (4:ℝ)=2 by norm_num]
    have D:0 < sqrt (3:ℝ):=by positivity
    rw [show 2/(2*sqrt (3:ℝ))=(sqrt 3)⁻¹ by field_simp [D.ne'],
      arctan_inv_sqrt_three]
    field_simp [pi_ne_zero,D.ne']
    <;>ring

def threshold(e:ℝ):ℝ:=parameterBubble 1 1 (e^2-4)

theorem threshold_expression {e:ℝ}(P:0< e)(Q:e<2):
    e*threshold e=arctan (sqrt (4-e^2)/e)/(π*sqrt (4-e^2)):=by
  have R:0< 4-e^2:=by nlinarith
  have T:4-e^2<4*(1:ℝ):=by nlinarith [sq_pos_of_pos P]
  unfold threshold
  rw [show e^2-4= -(4-e^2) by ring,equal_mass_timelike R T]
  rw [show 4*(1:ℝ)-(4-e^2)=e^2 by ring,sqrt_sq_eq_abs,abs_of_pos P]
  field_simp [P.ne',pi_ne_zero,(sqrt_pos_of_pos R).ne']

theorem threshold_sqrt_pole:
    Tendsto (fun e:ℝ=>e*threshold e) (𝓝[>] 0) (𝓝 (1/4)):=by
  have I:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have S:Tendsto (fun e:ℝ=>sqrt (4-e^2)) (𝓝[>] 0) (𝓝 2):=by
    have H:Continuous (fun e:ℝ=>sqrt (4-e^2)):=by fun_prop
    have V:sqrt (4-(0:ℝ)^2)=2:=by norm_num [show sqrt (4:ℝ)=2 by norm_num]
    rw [←V]
    exact (H.tendsto 0).mono_left nhdsWithin_le_nhds
  have E:∀ᶠ e:ℝ in 𝓝[>] 0,e∈Ioo (0:ℝ) 2:=Ioo_mem_nhdsGT (by norm_num)
  have X:Tendsto (fun e:ℝ=>e/sqrt (4-e^2)) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have K:=I.div S (by norm_num:2≠(0:ℝ))
      change Tendsto (fun e:ℝ=>e/sqrt (4-e^2)) _ (𝓝 (0/2)) at K
      simpa using K
    · filter_upwards [E] with e P
      exact div_pos P.1 (sqrt_pos_of_pos (by nlinarith [P.1,P.2]))
  have J:Tendsto (fun e:ℝ=>sqrt (4-e^2)/e) (𝓝[>] 0) atTop:=by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp X
  have K:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp J).div
    (S.const_mul π) (mul_ne_zero pi_ne_zero (by norm_num:2≠(0:ℝ)))
  have V:(π/2)/(π*2)=1/(4:ℝ):=by field_simp [pi_ne_zero] <;>norm_num
  rw [V] at K
  change Tendsto (fun e:ℝ=>arctan (sqrt (4-e^2)/e)/(π*sqrt (4-e^2))) _ _ at K
  apply K.congr'
  filter_upwards [E] with e P
  exact (threshold_expression P.1 P.2).symm

theorem threshold_cubic_softening:
    Tendsto (fun e:ℝ=>e^2*threshold e) (𝓝[>] 0) (𝓝 0):=by
  have I:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have H:=I.mul threshold_sqrt_pole
  simpa [pow_two,mul_assoc,Function.comp_def] using H

#print axioms equal_mass_timelike
#print axioms two_massive_boson_values
#print axioms threshold_sqrt_pole
#print axioms threshold_cubic_softening
end AdS5CFT4.Perturbative.GKPBubble
