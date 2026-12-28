import AdS5CFT4.Protected.GiantWorldvolumeMaxwellMode
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Actual finite positive round quaternion sphere norm of the
selected Maxwell eigensections. The complex mode has positive
quadratic electric/magnetic energy, with normalized coefficient
λ²=(n+2)². The real physical Maxwell kinetic energy is the earlier
independent real DBI Hamiltonian; the complex norm is its standard
positive sesquilinear extension, not a quantum occupation number. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open AdS4CFT3.OneLoop.Frame
open Quaternion Complex MeasureTheory Finset
open scoped Quaternion Classical
local instance:MeasurableSpace H:=borel H
local instance:BorelSpace H:=⟨rfl⟩
abbrev QS3:=Metric.sphere (0:H) 1
def qArea:Measure QS3:=(volume:Measure H).toSphere
local instance:IsFiniteMeasure qArea:=by unfold qArea;infer_instance
local instance:Measure.IsOpenPosMeasure qArea:=by unfold qArea;infer_instance
local instance:CompactSpace QS3:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:H) 1)

def vectorDensity(n:ℕ)(q:QS3):ℝ:=∑i:Fin 3,‖positiveVec n 0 1 i q.val‖^2

def vectorNorm(n:ℕ):ℝ:=∫q:QS3,vectorDensity n q ∂qArea

lemma positive_vec_cont(n:ℕ)(i:Fin 3):Continuous (positiveVec n 0 1 i):=by
 have H:Continuous (seedOrbital n 0 1):=((aCL 0 1).continuous.pow 0).mul ((bCL 0 1).continuous.pow n)
 exact continuous_const.mul H
lemma vectorDensity_cont(n:ℕ):Continuous (vectorDensity n):=by
 unfold vectorDensity
 exact continuous_finsetSum _ (fun i _=>(((positive_vec_cont n i).comp continuous_subtype_val).norm.pow 2))

lemma vector_density_nonnegative(n:ℕ)(q:QS3):0≤vectorDensity n q:=sum_nonneg (fun i hi=>sq_nonneg _)

theorem vector_measured_L2(n:ℕ):Integrable (vectorDensity n) qArea:=
 (vectorDensity_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem vectorNorm_pos(n:ℕ):0<vectorNorm n:=by
 let q:QS3:=⟨1,by simp [Metric.mem_sphere,dist_zero_right]⟩
 have E:positiveVec n 0 1 0 q.val=1:=by simpa [q] using actual_seed_value n
 have H:1≤vectorDensity n q:=by
  rw [vectorDensity,Fin.sum_univ_three,E,norm_one,one_pow]
  linarith [sq_nonneg ‖positiveVec n 0 1 1 q.val‖,sq_nonneg ‖positiveVec n 0 1 2 q.val‖]
 exact (vectorDensity_cont n).integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
  (vector_density_nonnegative n) (by linarith)

def unitVector(n:ℕ):VecField:=scaleVec ((Real.sqrt (vectorNorm n):ℂ)⁻¹) (positiveVec n 0 1)

theorem actual_unit_vector_norm(n:ℕ):
 (∫q:QS3,∑i:Fin 3,‖unitVector n i q.val‖^2 ∂qArea)=1:=by
 unfold unitVector scaleVec
 simp_rw [norm_mul,mul_pow,←mul_sum]
 rw [integral_const_mul]
 change ‖(Real.sqrt (vectorNorm n):ℂ)⁻¹‖^2*vectorNorm n=1
 have H:=vectorNorm_pos n
 rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt H.le,inv_mul_cancel₀ H.ne']

lemma timeWave_unit(w t:ℝ):‖timeWave w t‖=1:=by
 unfold timeWave
 rw [Complex.norm_exp]
 simp [Complex.mul_re]

def vectorComplexEnergy(n:ℕ)(w t:ℝ)(q:QS3):ℝ:=
 ((∑i:Fin 3,‖velocityField n w t i q.val‖^2)+(∑i:Fin 3,‖bodyCurl (vectorWave n w t) i q.val‖^2))/2

lemma actual_velocityField_read(n:ℕ)(w t:ℝ):velocityField n w t=scaleVec ((Complex.I*(w:ℂ))*timeWave w t) (positiveVec n 0 1):=by
 funext i q
 rw [velocityField,vector_time_first]
 unfold vectorWave scaleVec;ring

theorem actual_vector_mode_energy(n:ℕ)(t:ℝ)(q:QS3):
 vectorComplexEnergy n ((n:ℝ)+2) t q=((n:ℝ)+2)^2*vectorDensity n q:=by
 rw [vectorComplexEnergy,actual_velocityField_read,vectorWave_curl]
 have H:‖((n:ℂ)+2)*timeWave ((n:ℝ)+2) t‖=(n:ℝ)+2:=by
  rw [norm_mul,timeWave_unit,mul_one]
  rw [show (n:ℂ)+2=(((n:ℝ)+2:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 have K:‖Complex.I*((n:ℝ)+2:ℝ)*timeWave ((n:ℝ)+2) t‖=(n:ℝ)+2:=by
  rw [mul_assoc,norm_mul,Complex.norm_I,one_mul]
  simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_ofNat] using H
 have E(i:Fin 3):‖(scaleVec (Complex.I*((n:ℝ)+2:ℝ)*timeWave ((n:ℝ)+2) t) (positiveVec n 0 1)) i q.val‖^2=((n:ℝ)+2)^2*‖positiveVec n 0 1 i q.val‖^2:=by
  rw [scaleVec,norm_mul,K,mul_pow]
 have B(i:Fin 3):‖(scaleVec (((n:ℂ)+2)*timeWave ((n:ℝ)+2) t) (positiveVec n 0 1)) i q.val‖^2=((n:ℝ)+2)^2*‖positiveVec n 0 1 i q.val‖^2:=by
  rw [scaleVec,norm_mul,H,mul_pow]
 simp_rw [E,B,←mul_sum]
 unfold vectorDensity
 ring

theorem actual_integrated_vector_energy(n:ℕ)(t:ℝ):
 (∫q:QS3,vectorComplexEnergy n ((n:ℝ)+2) t q ∂qArea)=((n:ℝ)+2)^2*vectorNorm n:=by
 simp_rw [actual_vector_mode_energy]
 rw [integral_const_mul];rfl

#print axioms vectorNorm_pos
#print axioms actual_unit_vector_norm
#print axioms actual_integrated_vector_energy
end AdS5CFT4.Protected.GiantFluct
