import AdS5CFT4.Protected.GiantWorldvolumeModeEquation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Finite positive original S³ norm for EVERY nonzero solid harmonic
normal mode, not an assumed angular unit basis. The faithful
four-real-coordinate restriction is identified with the unit
Euclidean sphere; its actual Lebesgue angular measure has full
support and finite mass. The physical ordinary S³ area is 2π². -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Complex Finset MeasureTheory MvPolynomial
open AdS5CFT4.Moduli.GlobalKG.Angular (Harmonic SpherePoint evalReal castV)
open scoped Classical Topology
abbrev E4:=EuclideanSpace ℝ (Fin 4)
abbrev S3:=Metric.sphere (0:E4) 1
def s3Area:Measure S3:=(volume:Measure E4).toSphere
local instance:Measure.IsOpenPosMeasure s3Area:=by unfold s3Area;infer_instance
local instance:IsFiniteMeasure s3Area:=by unfold s3Area;infer_instance
local instance:CompactSpace S3:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:E4) 1)

theorem actual_s3_area:s3Area.real Set.univ=2*Real.pi^2:=by
 unfold s3Area
 rw [Measure.toSphere_real_apply_univ,measureReal_def,
  InnerProductSpace.volume_ball_of_dim_even (k:=2) (show Module.finrank ℝ E4=2*2 by simp [E4])]
 norm_num [E4,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤Real.pi^2/2)] <;>ring

def fromActualSphere(s:S3):SpherePoint:=
 ⟨fun i=>s.val i,by
  have H:‖s.val‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using s.property
  have E:=EuclideanSpace.real_norm_sq_eq s.val
  rw [H,one_pow] at E
  change (∑i:Fin 4,s.val i*s.val i)=1
  simpa [pow_two] using E.symm⟩

def toActualSphere(x:SpherePoint):S3:=
 ⟨WithLp.toLp 2 x.val,by
  have H:‖(WithLp.toLp 2 x.val:E4)‖^2=1:=by
   rw [EuclideanSpace.real_norm_sq_eq]
   simpa [AdS5CFT4.Moduli.GlobalKG.Angular.dot,PiLp.toLp_apply,pow_two] using x.property
  have E:‖(WithLp.toLp 2 x.val:E4)‖=1:=by nlinarith [norm_nonneg (WithLp.toLp 2 x.val:E4)]
  simpa [Metric.mem_sphere,dist_zero_right] using E⟩

lemma from_toSphere(x:SpherePoint):fromActualSphere (toActualSphere x)=x:=by
 apply Subtype.ext;funext i;rfl

def actualAngularValue{l:ℕ}(p:Harmonic l)(s:S3):ℂ:=evalReal p.val.val (fromActualSphere s).val

def angularNorm{l:ℕ}(p:Harmonic l):ℝ:=∫s:S3,‖actualAngularValue p s‖^2 ∂s3Area

theorem continuous_angular_value{l:ℕ}(p:Harmonic l):Continuous (actualAngularValue p):=by
 change Continuous (fun s:S3=>eval (fun i:Fin 4=>(s.val i:ℂ)) p.val.val)
 have H:Continuous (fun s:S3=>fun i:Fin 4=>(s.val i:ℂ)):=by fun_prop
 exact (MvPolynomial.continuous_eval p.val.val).comp H

theorem measured_angular_L2{l:ℕ}(p:Harmonic l):Integrable (fun s:S3=>‖actualAngularValue p s‖^2) s3Area:=
 ((continuous_angular_value p).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem angularNorm_positive{l:ℕ}(p:Harmonic l)(hp:p≠0):0<angularNorm p:=by
 obtain ⟨x,hx⟩:=nonzero_sphere_value p hp
 let s:=toActualSphere x
 have E:actualAngularValue p s≠0:=by unfold s actualAngularValue;rw [from_toSphere];exact hx
 exact ((continuous_angular_value p).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
  (HasCompactSupport.of_compactSpace _) (fun _=>sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr E))

def unitAngularValue{l:ℕ}(p:Harmonic l)(s:S3):ℂ:=(Real.sqrt (angularNorm p):ℂ)⁻¹*actualAngularValue p s

theorem actual_unit_angular_norm{l:ℕ}(p:Harmonic l)(hp:p≠0):
 (∫s:S3,‖unitAngularValue p s‖^2 ∂s3Area)=1:=by
 have A:=angularNorm_positive p hp
 unfold unitAngularValue
 simp_rw [norm_mul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
 rw [integral_const_mul,←angularNorm,inv_pow,sq_sqrt A.le,inv_mul_cancel₀ A.ne']

#print axioms measured_angular_L2
#print axioms angularNorm_positive
#print axioms actual_unit_angular_norm
end AdS5CFT4.Protected.GiantFluct
