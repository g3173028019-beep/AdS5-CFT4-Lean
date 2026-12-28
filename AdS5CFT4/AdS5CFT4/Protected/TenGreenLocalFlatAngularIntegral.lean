import AdS5CFT4.Protected.TenGreenLocalAxisMeasure
import AdS5CFT4.Protected.TenGreenLocalAngularLimit
/-! True real cosine transform of the flat tangent-space S4
axis measure. A genuine primitive evaluates the sin³ polar
weight. Conversion from the nonnegative angular measure to
the signed cosine is separate and uses finite measured area. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local.Axis
open Real Set Filter MeasureTheory

def primitive(η u:ℝ):ℝ:=(1-u^2)*sin (η*u)/η-
  2*u*cos (η*u)/η^2+2*sin (η*u)/η^3+u-u^3/3

lemma primitive_jet{η:ℝ}(hη:η≠0)(u:ℝ):
 HasDerivAt (primitive η) ((1-u^2)*(cos (η*u)+1)) u:=by
 have U:=hasDerivAt_id u
 have X:HasDerivAt (fun x:ℝ=>η*x) η u:=by simpa using U.const_mul η
 have S:HasDerivAt (fun x:ℝ=>sin (η*x)) (cos (η*u)*η) u:=by
   exact (Real.hasDerivAt_sin (η*u)).comp u X
 have C:HasDerivAt (fun x:ℝ=>cos (η*x)) (-sin (η*u)*η) u:=by
   exact (Real.hasDerivAt_cos (η*u)).comp u X
 have F:=((hasDerivAt_const u (1:ℝ)).sub (U.pow 2)).mul S
 have E:=((((F.div_const η).sub (((U.const_mul 2).mul C).div_const (η^2))).add
   ((S.const_mul 2).div_const (η^3))).add U).sub ((U.pow 3).div_const 3)
 convert E using 1
 · funext t;unfold primitive;simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,id_eq] <;>ring
 · simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,id_eq,mul_one,one_mul,Nat.cast_ofNat]
   field_simp [hη] <;>ring

def polarPrimitive(η t:ℝ):ℝ:= -primitive η (cos t)
lemma polar_jet{η:ℝ}(hη:η≠0)(t:ℝ):
 HasDerivAt (polarPrimitive η) (sin t^3*(cos (η*cos t)+1)) t:=by
 have E:=((primitive_jet hη (cos t)).comp t (Real.hasDerivAt_cos t)).neg
 convert E using 1
 · rfl
 · rw [show 1-cos t^2=sin t^2 by linarith [sin_sq_add_cos_sq t]]
   ring

theorem actual_positive_angle_integral{η:ℝ}(hη:η≠0):
 (∫ θ in Ioo (0:ℝ) π,sin θ^3*(cos (η*cos θ)+1))=
  4*(sin η-η*cos η)/η^3+4/3:=by
 rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le]
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>polar_jet hη t)
   (by apply Continuous.intervalIntegrable;fun_prop)]
 unfold polarPrimitive primitive
 simp [cos_pi,cos_zero,mul_neg,mul_one,sin_neg,cos_neg]
 field_simp [hη] <;>ring

#print axioms actual_positive_angle_integral
end AdS5CFT4.Protected.TenGreen.Local.Axis
