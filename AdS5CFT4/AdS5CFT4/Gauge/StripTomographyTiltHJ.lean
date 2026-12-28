import AdS5CFT4.Gauge.StripTomographyTiltInverse
/-! The fixed-turn label really has zero first-order spatial width
motion on a differentiable regular branch, not just zero P motion.
Thus the time-tilt data can be obtained from fixed-width boundary
entropy Hessian, provided the usual smooth entropy generating
function/Hamilton-Jacobi relation holds. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real Filter Set MeasureTheory
open scoped Topology

def widthTilt(H F:ℝ→ℝ)(Z e:ℝ):ℝ:=
  2*(∫z in Ioo 0 Z,radialX z (H z) (F z) (turnP F Z e) e)

theorem actual_width_even(H F:ℝ→ℝ)(Z e:ℝ):widthTilt H F Z (-e)=widthTilt H F Z e:=by
  unfold widthTilt
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  unfold radialX turnP tiltD
  simp [neg_sq]

theorem actual_width_stationary {H F:ℝ→ℝ}{Z d:ℝ}
    (D:HasDerivAt (widthTilt H F Z) d 0):HasDerivAt (widthTilt H F Z) 0 0:=by
  have Neg:HasDerivAt (fun e:ℝ=>-e) (-1) 0:=(hasDerivAt_id' (0:ℝ)).neg
  have D':HasDerivAt (widthTilt H F Z) d ((fun e:ℝ=>-e) 0):=by simpa using D
  have K:=D'.comp (0:ℝ) Neg
  have J:HasDerivAt (fun e=>widthTilt H F Z (-e)) (-d) 0:=by
    simpa [Function.comp_def] using K
  have P:HasDerivAt (widthTilt H F Z) (-d) 0:=by
    exact J.congr_of_eventuallyEq (Eventually.of_forall (fun e=>(actual_width_even H F Z e).symm))
  exact D.congr_deriv (by linarith [D.unique P])

theorem actual_width_at_zero {H F:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)(fp:0<F Z):
    widthTilt H F Z 0=length H Z:=by
  unfold widthTilt length
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have D0:0<Z^6-z^6:=sub_pos.mpr (pow_lt_pow_left₀ hz.2 hz.1.le (by norm_num))
  have p0:turnP F Z 0=1/Z^3:=by
    unfold turnP
    simp only [zero_pow (by norm_num:2≠0),zero_div,add_zero]
    rw [sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,
      show sqrt (Z^6)=Z^3 by rw [show Z^6=(Z^3)^2 by ring,sqrt_sq (by positivity)]]
  have d0:turnD F Z 0 z=(Z^6-z^6)/Z^6:=by
    simp [turnD,turnD0,sub_div,Zp.ne']
  unfold radialX profileSlope
  dsimp only
  rw [turn_branch_denom Zp fp,d0,p0,sqrt_div D0.le,
    show sqrt (Z^6)=Z^3 by rw [show Z^6=(Z^3)^2 by ring,sqrt_sq (by positivity)]]
  field_simp [Zp.ne',(sqrt_pos.mpr D0).ne']

theorem actual_time_at_zero(H F:ℝ→ℝ)(Z:ℝ):timeSep H F Z 0=0:=by simp [timeSep]

theorem actual_boundary_time_hessian {H F:ℝ→ℝ}{Z d s C:ℝ}
    (Zp:0<Z)(fp:0<F Z)(sn:s≠0)
    (W:HasDerivAt (widthTilt H F Z) d 0)
    (T:HasDerivAt (timeSep H F Z) s 0)
    (entropyTimeMomentum:ℝ×ℝ→ℝ)(A:ℝ×ℝ→L[ℝ]ℝ)
    (smooth:HasFDerivAt entropyTimeMomentum A (length H Z,0))
    (hj:(fun e=>entropyTimeMomentum (widthTilt H F Z e,timeSep H F Z e))=ᶠ[𝓝 0] (fun e=> -C*e)):
    A (0,1)=-C/s:=by
  have p:HasDerivAt (fun e=>(widthTilt H F Z e,timeSep H F Z e)) (0,s) 0:=
    (actual_width_stationary W).prodMk T
  have Q:=smooth.comp_hasDerivAt_of_eq (0:ℝ) p (by simp [actual_width_at_zero Zp fp,actual_time_at_zero])
  have R:HasDerivAt (fun e=> -C*e) (-C) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-C)
  have S:HasDerivAt (fun e=>entropyTimeMomentum (widthTilt H F Z e,timeSep H F Z e)) (-C) 0:=
    R.congr_of_eventuallyEq hj
  have N:=Q.unique S
  rw [show ((0,s):ℝ×ℝ)=s • ((0,1):ℝ×ℝ) by simp, map_smul,smul_eq_mul] at N
  apply (eq_div_iff sn).mpr
  linarith

#print axioms actual_width_even
#print axioms actual_width_stationary
#print axioms actual_width_at_zero
#print axioms actual_boundary_time_hessian
end AdS5CFT4.Gauge.StripTomography
