import AdS5CFT4.Gauge.FreeThermalBallistic
import AdS5CFT4.Gauge.FreeCurrentModeVelocity
/-! Classical Gaussian hydrodynamic fluctuation EFT at finite rank:
convective stress T_xy=(epsilon+P)v_x v_y. The two connected Wick
pairings use actual transverse/longitudinal velocity projectors.
Their thermal amplitude is T/(epsilon+P), so the enthalpy cancels.
This is the selected infrared one-loop sector of the physical
fluctuation EFT, not a full microscopic SYM thermal path integral.
Reference for comparison: Kovtun–Moore–Romatschke arXiv:1104.1586
Eq.(3.13), independently derive the angular coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real Matrix MeasureTheory Set
open scoped BigOperators
abbrev I3:=Fin 3
def long(n:I3→ℝ):Matrix I3 I3 ℝ:=fun i j=>n i*n j
def trans(n:I3→ℝ):Matrix I3 I3 ℝ:=1-long n
theorem long_apply(n:I3→ℝ)(i j:I3):long n i j=n i*n j:=rfl
theorem trans_apply(n:I3→ℝ)(i j:I3):trans n i j=(1:Matrix I3 I3 ℝ) i j-n i*n j:=by
  rw [trans,Matrix.sub_apply,long_apply]
theorem genuine_projectors(n:I3→ℝ)(u:∑i:I3,n i^2=1):
    long n*long n=long n∧trans n*trans n=trans n∧
      trans n*long n=0∧long n*trans n=0:=by
  have E:long n*long n=long n:=by
    ext i j
    simp only [Matrix.mul_apply,long_apply]
    have F(k:I3):n i*n k*(n k*n j)=n i*n j*n k^2:=by ring
    simp_rw [F,←Finset.mul_sum,u,mul_one]
  refine ⟨E,?_,?_,?_⟩
  · unfold trans;rw [sub_mul,one_mul,Matrix.mul_sub,Matrix.mul_one,E];abel
  · unfold trans;rw [sub_mul,one_mul,E,sub_self]
  · unfold trans;rw [Matrix.mul_sub,Matrix.mul_one,E,sub_self]
def covariance(n:I3→ℝ)(a b:ℝ):Matrix I3 I3 ℝ:=a • trans n+b • long n
def wick(n:I3→ℝ)(a b:ℝ):ℝ:=
   covariance n a b 0 0*covariance n a b 1 1+
   covariance n a b 0 1*covariance n a b 1 0
theorem actual_wick(n:I3→ℝ)(a b:ℝ):
    wick n a b=a^2+(a*b-a^2)*(n 0^2+n 1^2)+2*(a-b)^2*n 0^2*n 1^2:=by
  unfold wick covariance
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,trans_apply,long_apply]
  norm_num [Matrix.one_apply]
  ring
def unitDirection(θ φ:ℝ):I3→ℝ:= ![sin θ*cos φ,sin θ*sin φ,cos θ]
theorem actual_unit(θ φ:ℝ):∑i:I3,unitDirection θ φ i^2=1:=by
  norm_num [unitDirection,Fin.sum_univ_three,mul_pow]
  rw [←mul_add,cos_sq_add_sin_sq,mul_one,sin_sq_add_cos_sq]
def angular(a b:ℝ):ℝ:=∫θ in Ioo 0 π,∫φ in Ioo (-π) π,wick (unitDirection θ φ) a b*sin θ
theorem angular_sin1:(∫θ in Ioo (0:ℝ) π,sin θ)=2:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le,integral_sin]
  norm_num
theorem angular_sin3:(∫θ in Ioo (0:ℝ) π,sin θ^3)=4/3:=by
  have I:IntegrableOn (fun θ:ℝ=>sin θ) (Ioo 0 π):=
    (Real.continuous_sin.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have J:IntegrableOn (fun θ:ℝ=>cos θ^2*sin θ) (Ioo 0 π):=
    ((show Continuous (fun θ:ℝ=>cos θ^2*sin θ) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have E:(fun θ:ℝ=>sin θ^3)=fun θ=>sin θ-cos θ^2*sin θ:=by
    funext θ
    nlinarith [congrArg (fun u:ℝ=>u*sin θ) (cos_sq_add_sin_sq θ)]
  rw [E,integral_sub I J,angular_sin1,FreeCurrent.angular_z_radial];norm_num
theorem measured_polar_row(a b θ φ:ℝ):
    wick (unitDirection θ φ) a b*sin θ=
      a^2*sin θ+(a*b-a^2)*sin θ^3+
      2*(a-b)^2*sin θ^5*(cos φ^2*sin φ^2):=by
  rw [actual_wick]
  norm_num [unitDirection,mul_pow]
  rw [←mul_add,cos_sq_add_sin_sq,mul_one]
  ring
theorem actual_inner(a b θ:ℝ):
    (∫φ in Ioo (-π) π,wick (unitDirection θ φ) a b*sin θ)=
      2*π*(a^2*sin θ+(a*b-a^2)*sin θ^3)+2*(a-b)^2*sin θ^5*(π/4):=by
  simp_rw [measured_polar_row]
  let X:=a^2*sin θ+(a*b-a^2)*sin θ^3
  let Y:=2*(a-b)^2*sin θ^5
  have A:IntegrableOn (fun _:ℝ=>X) (Ioo (-π) π):=integrableOn_const (by simp)
  have B:IntegrableOn (fun φ:ℝ=>cos φ^2*sin φ^2) (Ioo (-π) π):=
    ((show Continuous (fun φ:ℝ=>cos φ^2*sin φ^2) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  change (∫φ in Ioo (-π) π,X+Y*(cos φ^2*sin φ^2))=_
  rw [integral_add A (B.const_mul _),integral_const_mul,FreeThermal.phi_mass,integral_const]
  simp [volume_real_Ioo_of_le (by linarith [pi_pos]:-π≤π),X,Y]
  ring <;>simp
/-- Actual angular factors 7/15 transverse pair, 2/5 mixed pair,
2/15 longitudinal pair. The later nonoscillating sound half is
1/15, from cos², not a free numerical input. -/
theorem actual_angular(a b:ℝ):
    angular a b=4*π*((7/15:ℝ)*a^2+(2/5:ℝ)*a*b+(2/15:ℝ)*b^2):=by
  unfold angular
  simp_rw [actual_inner]
  have I(m:ℕ):IntegrableOn (fun θ:ℝ=>sin θ^m) (Ioo 0 π):=
    ((Real.continuous_sin.pow m).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have I1:IntegrableOn (fun θ:ℝ=>sin θ) (Ioo 0 π):=by simpa only [pow_one] using I 1
  have E:(fun θ:ℝ=>2*π*(a^2*sin θ+(a*b-a^2)*sin θ^3)+2*(a-b)^2*sin θ^5*(π/4))=
      fun θ=>((2*π*a^2)*sin θ+(2*π*(a*b-a^2))*sin θ^3)+(π/2*(a-b)^2)*sin θ^5:=by
    funext θ;ring
  have I2:IntegrableOn (fun θ:ℝ=>2*π*a^2*sin θ+(2*π*(a*b-a^2))*sin θ^3) (Ioo 0 π):=
    (I1.const_mul _).add ((I 3).const_mul _)
  rw [E,integral_add I2 ((I 5).const_mul _),
      integral_add (I1.const_mul _) ((I 3).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,
      angular_sin1,angular_sin3,FreeThermal.theta_mass]
  ring
theorem thermal_enthalpy_cancel {w:ℝ}(hw:0<w)(T a b:ℝ)(n:I3→ℝ):
    w^2*wick n (T/w*a) (T/w*b)=T^2*wick n a b:=by
  rw [actual_wick,actual_wick];field_simp [hw.ne'] <;>ring
#print axioms genuine_projectors
#print axioms actual_angular
#print axioms thermal_enthalpy_cancel
end AdS5CFT4.Gauge.HydroTail
