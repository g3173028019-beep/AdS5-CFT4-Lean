import AdS5CFT4.Moduli.D3ElectricAnnulusNegative
/-! The original scaling Hessian has strictly negative second
derivative after using its own zero first derivative. -/
noncomputable section
open Real MeasureTheory Set
open scoped Interval
namespace AdS5CFT4.Moduli.ElectricAnnulus
theorem scaled_hessian_gap(T d E0 E1:ℝ)(hd:0≤d)(ρ p:ℝ→ℝ)(hρ:Continuous ρ)(hp:Continuous p):
 scaledSecond T d E0 E1 ρ p 1-scaledFirst T d E0 E1 ρ p 1=
   -(2*π*T*(∫y in 0..d,ρ y/scaleRoot 1 (p y)^3)):=by
 have CF:Continuous (fun y=>scaleFirst 1 (ρ y) (p y)):=(scaleFirst_cont ρ p hρ hp).comp (continuous_const.prodMk continuous_id)
 have CS:Continuous (fun y=>scaleSecond 1 (ρ y) (p y)):=(scaleSecond_cont ρ p hρ hp).comp (continuous_const.prodMk continuous_id)
 have G:(∫y in 0..d,scaleSecond 1 (ρ y) (p y))-(∫y in 0..d,scaleFirst 1 (ρ y) (p y))=
    -(∫y in 0..d,ρ y/scaleRoot 1 (p y)^3):=by
  rw [←intervalIntegral.integral_sub (CS.intervalIntegrable _ _) (CF.intervalIntegrable _ _)]
  simp_rw [scale_gap,neg_div]
  rw [intervalIntegral.integral_neg]
 unfold scaledSecond scaledFirst
 simp only [mul_one]
 rw [←mul_neg,←G]
 ring
theorem general_scale_negative{T d E0 E1:ℝ}(hd:0<d)(hT:0<T)(ρ p:ℝ→ℝ)
 (hρ:Continuous ρ)(hp:Continuous p)(pos:∀y,0<ρ y)(stationary:scaledFirst T d E0 E1 ρ p 1=0):
 scaledSecond T d E0 E1 ρ p 1<0:=by
 have C:Continuous (fun y=>scaleRoot 1 (p y)):=by unfold scaleRoot;fun_prop
 have CI:Continuous (fun y=>ρ y/scaleRoot 1 (p y)^3):=hρ.div (C.pow _) (fun y=>pow_ne_zero _ (scale_root_pos _ _).ne')
 have P(y:ℝ):0<ρ y/scaleRoot 1 (p y)^3:=div_pos (pos y) (pow_pos (scale_root_pos _ _) _)
 have H:0<(∫y in 0..d,ρ y/scaleRoot 1 (p y)^3):=by
  apply intervalIntegral.integral_pos hd CI.continuousOn
  · intro y _;exact (P y).le
  · exact ⟨d,⟨hd.le,le_rfl⟩,P d⟩
 have G:=scaled_hessian_gap T d E0 E1 hd.le ρ p hρ hp
 rw [stationary,sub_zero] at G
 rw [G]
 exact neg_neg_of_pos (by positivity)
theorem actual_negative_direction {d b0 b1 T:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1)(hT:0<T):
 scaledSecond T d (T*b0) (T*b1) (radius (neck d b0 b1) (artanh b0))
   (slope (neck d b0 b1) (artanh b0)) 1<0:=by
 apply general_scale_negative hd hT
 · unfold radius tilt;fun_prop
 · unfold slope tilt;fun_prop
 · intro y
   have ha:=neck_pos hd b0l b1u h
   exact ha.trans_le (radius_lower ha _ _)
 · exact actual_scale_stationary hd b0l b1u h
#print axioms actual_negative_direction
end AdS5CFT4.Moduli.ElectricAnnulus
