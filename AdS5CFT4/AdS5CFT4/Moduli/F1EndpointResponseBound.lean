import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.F1Endpoint
open Real Set MeasureTheory
open scoped Interval
structure Shape where
 y : ℝ→ℝ
 dy : ℝ→ℝ
 left : y 0=1
 right : y 1=1
 jet : ∀t,HasDerivAt y (dy t) t
 smooth : Continuous dy
lemma shape_cont (Y:Shape):Continuous Y.y:=continuous_iff_continuousAt.mpr fun t=>(Y.jet t).continuousAt
def kinetic(Y:Shape):ℝ:=∫t in (0:ℝ)..1,(Y.dy t)^2
def warpIntegral(H:ℝ→ℝ):ℝ:=∫t in (0:ℝ)..1,H t
def energy(d:ℝ)(H:ℝ→ℝ)(q:ℝ)(Y:Shape):ℝ:=kinetic Y/d+q*d*(∫t in (0:ℝ)..1,H t*(Y.y t)^2)
lemma kinetic_nonneg(Y:Shape):0≤kinetic Y:=intervalIntegral.integral_nonneg zero_le_one fun _ _=>sq_nonneg _
lemma scalar_interval_lower{T:ℝ}(Tp:0<T)(f V:ℝ→ℝ)(d:∀t,HasDerivAt f (V t) t)(C:Continuous V):
 (f T-f 0)^2/T≤∫t in (0:ℝ)..T,(V t)^2:=by
 let m:ℝ:=(f T-f 0)/T
 have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (fun t _=>d t) (C.intervalIntegrable 0 T)
 have H:0≤∫t in (0:ℝ)..T,(V t-m)^2:=intervalIntegral.integral_nonneg Tp.le fun _ _=>sq_nonneg _
 simp_rw [show ∀t,(V t-m)^2=(V t)^2-(2*m)*V t+m^2 by intro t;ring] at H
 rw [intervalIntegral.integral_add (f:=fun t:ℝ=>V t^2-2*m*V t) (g:=fun _=>m^2) (((C.pow 2).sub (C.const_mul (2*m))).intervalIntegrable 0 T)
  (continuous_const.intervalIntegrable 0 T),intervalIntegral.integral_sub
  (f:=fun t:ℝ=>V t^2) (g:=fun t:ℝ=>2*m*V t)
  ((C.pow 2).intervalIntegrable _ _) ((C.const_mul _).intervalIntegrable _ _),
  intervalIntegral.integral_const_mul,I,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
 have E:(f T-f 0)^2/T=2*m*(f T-f 0)-T*m^2:=by
  unfold m;field_simp [Tp.ne'] <;> ring
 linarith
lemma shape_square_bound(Y:Shape){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
 (Y.y t-1)^2≤kinetic Y:=by
 by_cases z:t=0
 · subst t;simpa [Y.left] using kinetic_nonneg Y
 · have tp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm z)
   have S:=scalar_interval_lower tp Y.y Y.dy Y.jet Y.smooth
   rw [Y.left,div_le_iff₀ tp] at S
   have A:0≤∫s in t..1,(Y.dy s)^2:=intervalIntegral.integral_nonneg ht.2 fun _ _=>sq_nonneg _
   have E: (∫s in (0:ℝ)..t,(Y.dy s)^2)+(∫s in t..1,(Y.dy s)^2)=kinetic Y:=by
    unfold kinetic
    exact intervalIntegral.integral_add_adjacent_intervals ((Y.smooth.pow 2).intervalIntegrable _ _) ((Y.smooth.pow 2).intervalIntegrable _ _)
   have M:(∫s in (0:ℝ)..t,(Y.dy s)^2)≤kinetic Y:=by linarith
   have Z:=mul_le_mul_of_nonneg_left M tp.le
   have W:t*kinetic Y≤kinetic Y:=by simpa using mul_le_mul_of_nonneg_right ht.2 (kinetic_nonneg Y)
   nlinarith
lemma shape_potential_bound(Y:Shape){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
 1-2*sqrt (kinetic Y)≤(Y.y t)^2:=by
 have S:=shape_square_bound Y ht
 have T:sqrt (kinetic Y)^2=kinetic Y:=sq_sqrt (kinetic_nonneg Y)
 have A:|Y.y t-1|≤sqrt (kinetic Y):=by
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
  rwa [sq_abs,T]
 have B: -(sqrt (kinetic Y))≤Y.y t-1:=(abs_le.mp A).1
 nlinarith [sq_nonneg (Y.y t-1)]
lemma potential_lower(Y:Shape)(H:ℝ→ℝ)(HC:ContinuousOn H (Icc (0:ℝ) 1))(HP:∀t∈Icc (0:ℝ) 1,0≤H t):
 (1-2*sqrt (kinetic Y))*warpIntegral H≤∫t in (0:ℝ)..1,H t*(Y.y t)^2:=by
 have A:ContinuousOn (fun t=>H t*(1-2*sqrt (kinetic Y))) (Icc (0:ℝ) 1):=HC.mul continuousOn_const
 have B:ContinuousOn (fun t=>H t*(Y.y t)^2) (Icc (0:ℝ) 1):=HC.mul ((shape_cont Y).pow 2).continuousOn
 have J:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (A.intervalIntegrable_of_Icc zero_le_one)
  (B.intervalIntegrable_of_Icc zero_le_one) (fun t ht=>mul_le_mul_of_nonneg_left (shape_potential_bound Y ht) (HP t ht))
 rw [intervalIntegral.integral_mul_const] at J
 simpa [warpIntegral,mul_comm] using J
theorem actual_energy_lower{d q:ℝ}(dp:0<d)(hq:0≤q)(H:ℝ→ℝ)(HC:ContinuousOn H (Icc (0:ℝ) 1))
  (HP:∀t∈Icc (0:ℝ) 1,0≤H t)(Y:Shape):q*d*warpIntegral H-q^2*d^3*(warpIntegral H)^2≤energy d H q Y:=by
 have J:=mul_le_mul_of_nonneg_left (potential_lower Y H HC HP) (mul_nonneg hq dp.le)
 have S:sqrt (kinetic Y)^2=kinetic Y:=sq_sqrt (kinetic_nonneg Y)
 have Z:0≤(sqrt (kinetic Y)-q*d^2*warpIntegral H)^2/d:=div_nonneg (sq_nonneg _) dp.le
 have E:kinetic Y/d+q*d*((1-2*sqrt (kinetic Y))*warpIntegral H)-(q*d*warpIntegral H-q^2*d^3*(warpIntegral H)^2)=
  (sqrt (kinetic Y)-q*d^2*warpIntegral H)^2/d:=by
  field_simp [dp.ne'] <;> linear_combination -S
 unfold energy
 linarith
def rigidShape:Shape where
  y:=fun _=>1
  dy:=fun _=>0
  left:=rfl
  right:=rfl
  jet:=fun t=>hasDerivAt_const t 1
  smooth:=continuous_const
lemma rigid_energy(d:ℝ)(H:ℝ→ℝ)(q:ℝ):energy d H q rigidShape=q*d*warpIntegral H:=by
 simp [energy,kinetic,warpIntegral,rigidShape]
#print axioms actual_energy_lower
#print axioms rigid_energy
end AdS5CFT4.Moduli.F1Endpoint
