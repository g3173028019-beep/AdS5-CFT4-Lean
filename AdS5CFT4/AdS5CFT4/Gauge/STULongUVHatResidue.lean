import AdS5CFT4.Gauge.STULongUVHatAnalytic
import AdS5CFT4.Gauge.STULongUVHatRowBase
/-! True physical UV residue. The breathing gauge pair has
eigenvalues 0 and 2 after the t² rescaling, with the boundary
sound source forcing its zero-eigenvalue component. The
true two BF scalar sources are differentiated log coefficients;
the electric dual variables have constant derivative sources.
No separate decoupling assumption at finite radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def uvZeroCoeff(Q:Charge)(M:ℝ):HorCoeff where
  A:=1
  C:=1
  D:=1
  α:=6
  γ:=6
  Bp:=1
  xp:=fun _=>0
  q:=fun i=> -2*(sqrt (M*Q i):ℝ)
  Y0:=fun _=>1
  U0:=fun _=>4
  ell:=5
  ellq:=fun _=>1
def soundSource(s p:ℂ)(a:State15):ℂ:=s^2*a 2-p^2*a 0-2*s*p*a 1
def uvLimitRHS(s p:ℂ)(a:State15):State15:=
  ![0,0,0,-2*a 3-a 4,8*a 3+4*a 4+soundSource s p a/6,
    -2*a 5-a 6,4*a 5+2*a 6,-2*a 7-a 8,4*a 7+2*a 8,
    -a 10,0,-a 12,0,-a 14,0]
theorem uv_hat_sum_at_zero(Q:Charge)(M:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    let J:=physicalUV Q M 0
    let d:=uvHatMetric J (aHatUV Q M 0:ℂ) (gHatUV Q 0:ℂ) 0 s (k:ℂ) a
    d.u+d.w=4*a 4-16*a 3+soundSource s (Complex.I*(k:ℂ)) a/3:=by
  dsimp only
  let J:=physicalUV Q M 0
  let d:=uvHatMetric J (aHatUV Q M 0:ℂ) (gHatUV Q 0:ℂ) 0 s (k:ℂ) a
  have na:J.A≠0:=by simp [J,physical_uv_zero]
  have nc:J.C≠0:=by simp [J,physical_uv_zero]
  have nd:=uv_zero_nonzero Q M hs hk
  have H:horLin J s (Complex.I*(k:ℂ)) d=
      uvHatSource J (aHatUV Q M 0:ℂ) (gHatUV Q 0:ℂ) 0 (stateFields s (k:ℂ) a):=
    (hor_solve_iff _ _ _ _ _ na nc nd).mpr rfl
  have E:=congrArg TripleC.w H
  change J.γ*d.u+J.α*d.w=(uvHatSource J _ _ 0 (stateFields s (k:ℂ) a)).w at E
  have J0:J=uvZeroCoeff Q M:=physical_uv_zero Q M
  rw [J0] at E
  norm_num [uvZeroCoeff,uvHatSource,uvUForce,Fin.sum_univ_three,stateFields,mom] at E
  change d.u+d.w=_
  unfold soundSource
  linear_combination E/6
theorem actual_uv_hat_residue(Q:Charge)(M:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    uvHatRHS (physicalUV Q M 0) (aHatUV Q M 0:ℂ) (gHatUV Q 0:ℂ) 0 s (k:ℂ) a=
      uvLimitRHS s (Complex.I*(k:ℂ)) a:=by
  let J:=physicalUV Q M 0
  let d:=uvHatMetric J (aHatUV Q M 0:ℂ) (gHatUV Q 0:ℂ) 0 s (k:ℂ) a
  have H:=uv_hat_sum_at_zero Q M hs hk a
  change d.u+d.w=_ at H
  have J0:J=uvZeroCoeff Q M:=physical_uv_zero Q M
  have B:uvHatBAccel J 0 (stateFields s (k:ℂ) a) d= -8*a 3-7*a 4-soundSource s (Complex.I*(k:ℂ)) a/6:=by
    unfold uvHatBAccel
    rw [H,J0]
    norm_num [uvZeroCoeff,uvHatBForce,uvUForce,uvFreq,Fin.sum_univ_three,stateFields]
    ring
  have X(i:N):uvHatXAccel J 0 (stateFields s (k:ℂ) a) d i=
      -4*((stateFields s (k:ℂ) a).x i).val -5*((stateFields s (k:ℂ) a).x i).dr :=by
    fin_cases i <;>norm_num [uvZeroCoeff,uvHatXAccel,uvHatXForce,projectC,uvUForce,uvFreq,Fin.sum_univ_three,stateFields,J0] <;>ring
  have W(i:N):uvHatQAccel J 0 (stateFields s (k:ℂ) a) i= -((stateFields s (k:ℂ) a).q i).dr:=by
    fin_cases i <;>norm_num [uvZeroCoeff,uvHatQAccel,uvFreq,stateFields,J0]
  rw [uv_hat_with_d_read]
  change uvHatWithD J 0 s (k:ℂ) a d=_
  funext i
  unfold uvHatWithD
  simp only [B,X,W]
  fin_cases i <;>norm_num [uvLimitRHS,stateFields] <;>ring
#print axioms actual_uv_hat_residue
end AdS5CFT4.Gauge.STULongDual
