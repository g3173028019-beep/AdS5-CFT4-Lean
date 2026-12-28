import AdS5CFT4.Gauge.BulkSoundGreen

/-! # Reusable complex Volterra moments with arbitrary radial power
The acoustic Green operator used a square weight. The Maxwell density uses
a linear weight instead. The same left and right affine changes of variable
and sup-norm continuous-map integration work for all nonnegative powers. -/
noncomputable section
namespace AdS5CFT4.Gauge.RadialMoment
open Complex Filter Set MeasureTheory BulkSound
open ShearVolterra (Seg clip)
open VectorShear (left right)
open scoped Topology
def leftW (n:ℕ):EndS:=avgL.comp (((ContinuousLinearMap.mul ℂ CS) (tM^n)).comp (ContinuousMap.compCLM ℂ ℂ Lpath))
def weighted (n:ℕ):S→L[ℂ] ℂ:=(ContinuousMap.evalCLM ℂ VectorShear.zero).comp (rightOp n)

theorem left_int (n:ℕ) (W:S) (x:Seg):
    ((x:ℝ):ℂ)^(n+1)*leftW n W x=∫t in (0:ℝ)..(x:ℝ),(t:ℂ)^n*extn W t := by
  let F:=fun t:ℝ=>(t:ℂ)^n*extn W t
  have eq (t:ℝ) (ht:t∈uIcc (0:ℝ) 1) :
      ((x:ℝ):ℂ)^n*(((clip t:ℝ):ℂ)^n*W (left x (clip t)))=F ((x:ℝ)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have e:(left x (clip t):ℝ)=(x:ℝ)*t:=by simp [left,clip,projIcc_of_mem zero_le_one ht]
    unfold F;rw [←e,ext_val,e];simp [clip,projIcc_of_mem zero_le_one ht,mul_pow];ring
  have cd:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) F (x:ℝ) 0
  simp only [mul_zero,add_zero,mul_one,zero_add,Complex.real_smul] at cd
  change ((x:ℝ):ℂ)^(n+1)*(∫t in (0:ℝ)..1,((clip t:ℝ):ℂ)^n*W (left x (clip t)))=_
  rw [pow_succ',mul_assoc,←intervalIntegral.integral_const_mul,intervalIntegral.integral_congr eq];exact cd

theorem weighted_int (n:ℕ) (X:S) : weighted n X=∫t in (0:ℝ)..1,(t:ℂ)^n*extn X t := by
  simpa [weighted,VectorShear.zero] using right_integral n X VectorShear.zero

theorem cut (n:ℕ) (W:S) (x:Seg) :
    weighted n W=((x:ℝ):ℂ)^(n+1)*leftW n W x+(1-(x:ℝ):ℂ)*rightOp n W x := by
  have C:Continuous (fun t:ℝ=>(t:ℂ)^n*extn W t):=(continuous_ofReal.pow n).mul (ext_cont W)
  rw [left_int,right_integral,weighted_int,intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable _ _) (C.intervalIntegrable _ _)]

theorem weighted_one (n:ℕ) : weighted n 1=1/((n:ℂ)+1) := by
  rw [weighted_int]
  have d (t:ℝ) : HasDerivAt (fun v:ℝ=>(v:ℂ)^(n+1)/((n:ℂ)+1)) ((t:ℂ)^n*extn 1 t) t:=by
    have v:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
    apply ((v.pow (n+1)).div_const _).congr_deriv
    change _=(t:ℂ)^n*1
    push_cast;simp [show (n:ℂ)+1≠0 by exact_mod_cast (Nat.succ_ne_zero n)]
  have j:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _=>d t)
    (((continuous_ofReal.pow n).mul (ext_cont 1)).intervalIntegrable _ _)
  simpa using j
#print axioms cut
end AdS5CFT4.Gauge.RadialMoment
