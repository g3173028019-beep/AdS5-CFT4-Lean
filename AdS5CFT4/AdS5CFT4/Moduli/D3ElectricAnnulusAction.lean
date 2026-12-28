import AdS5CFT4.Moduli.D3ElectricAnnulusCatenoid
/-! On the actual stationary circular annulus both endpoint
electric energies cancel the hyperbolic terms of the area primitive.
This is its classical saddle action, not a fluctuation determinant. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval Topology
namespace AdS5CFT4.Moduli.ElectricAnnulus
def primitive(a u y:ℝ):ℝ:=a^2/2*(tilt a u y+sinh (tilt a u y)*cosh (tilt a u y))
theorem primitive_jet{a:ℝ}(ha:0<a)(u y:ℝ):
 HasDerivAt (primitive a u) (areaDensity (radius a u y) (slope a u y)) y:=by
 have D:=tilt_jet a u y
 have S:=(Real.hasDerivAt_sinh (tilt a u y)).comp y D
 have C:=(Real.hasDerivAt_cosh (tilt a u y)).comp y D
 apply ((D.add (S.fun_mul C)).const_mul (a^2/2)).congr_deriv
 rw [areaDensity,slope_sqrt,radius]
 simp only [Function.comp_apply]
 field_simp [ha.ne']
 nlinarith [Real.cosh_sq (tilt a u y)]
theorem actual_area_integral{d a:ℝ}(hd:0≤d)(ha:0<a)(u:ℝ):
 (∫y in 0..d,areaDensity (radius a u y) (slope a u y))=primitive a u d-primitive a u 0:=by
 have C:Continuous (primitive a u):=by unfold primitive tilt;fun_prop
 have H:Continuous (fun y=>areaDensity (radius a u y) (slope a u y)):=by
  unfold areaDensity radius slope tilt;fun_prop
 exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd C.continuousOn
   (fun y _=>primitive_jet ha u y) (H.intervalIntegrable _ _)
lemma boundary_hyperbolic{b:ℝ}(hb:b∈Ioo (-1) 1):
 sinh (artanh b)=b*cosh (artanh b):=by
 have E:=Real.tanh_artanh hb
 rw [Real.tanh_eq_sinh_div_cosh] at E
 exact (div_eq_iff (Real.cosh_pos _).ne').mp E
theorem true_annulus_action{d b0 b1 T:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1):
 action T d (T*b0) (T*b1) (radius (neck d b0 b1) (artanh b0))
   (slope (neck d b0 b1) (artanh b0))=π*T*d^2/rapidity b0 b1:=by
 let a:=neck d b0 b1
 have ha:0<a:=neck_pos hd b0l b1u h
 unfold action
 rw [actual_area_integral hd.le ha]
 unfold primitive radius
 rw [right_tilt hd b0l b1u h]
 simp only [tilt,zero_div,add_zero]
 rw [boundary_hyperbolic (show b0∈Ioo (-1) 1 from ⟨b0l,h.trans b1u⟩),
     boundary_hyperbolic (show b1∈Ioo (-1) 1 from ⟨b0l.trans h,b1u⟩)]
 dsimp [a]
 have Z:artanh b1-artanh b0≠0:=(rapidity_pos b0l b1u h).ne'
 unfold neck rapidity
 field_simp [Z]
 <;> ring
#print axioms actual_area_integral
#print axioms true_annulus_action
end AdS5CFT4.Moduli.ElectricAnnulus
