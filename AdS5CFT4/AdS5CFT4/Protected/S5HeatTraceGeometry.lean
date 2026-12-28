import AdS5CFT4.Protected.S5HeatTraceLocalExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! Independent unit round surface measure and scalar curvature
contraction of the actual constant curvature tensor. The universal
local scalar heat coefficient R/6 is the standard geometric
comparison input, not a proof of the general heat parametrix. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Heat
open Real Set MeasureTheory Finset
abbrev Ambient6:=EuclideanSpace ℝ (Fin 6)
def surfaceVolume:ℝ:=((volume:Measure Ambient6).toSphere).real univ
theorem measured_surface_volume:surfaceVolume=Real.pi^3:=by
 rw [surfaceVolume,Measure.toSphere_real_apply_univ,Measure.real,
     InnerProductSpace.volume_ball_of_dim_even (k:=3) (show Module.finrank ℝ Ambient6=2*3 by simp [Ambient6]) _ _]
 norm_num [Ambient6,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤Real.pi^3/6)] <;>ring

def roundRiemann(i j k l:Fin 5):ℝ:=
 (if i=k then 1 else 0)*(if j=l then 1 else 0)-
 (if i=l then 1 else 0)*(if j=k then 1 else 0)

theorem round_scalar_curvature:(∑i:Fin 5,∑j:Fin 5,roundRiemann i j i j)=20:=by
 norm_num [roundRiemann,Fin.sum_univ_succ]

theorem actual_local_volume_curvature:
 coeff0=(surfaceVolume/((4*Real.pi)^2*Real.sqrt (4*Real.pi)):ℝ)∧
 coeff1=((∑i:Fin 5,∑j:Fin 5,roundRiemann i j i j)/6:ℝ)*coeff0:=by
 rw [local_constants.1,local_constants.2,measured_surface_volume,round_scalar_curvature]
 have A:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.2 Real.pi_pos).ne'
 have E:Real.sqrt (4*Real.pi)=2*Real.sqrt Real.pi:=by
   rw [Real.sqrt_mul (by norm_num:0≤(4:ℝ))]
   norm_num
 constructor
 · rw [E]
   exact_mod_cast (show Real.sqrt Real.pi/32=Real.pi^3/((4*Real.pi)^2*(2*Real.sqrt Real.pi)) by
     field_simp [A,Real.pi_ne_zero]
     linear_combination 32*(Real.sq_sqrt Real.pi_pos.le))
 · push_cast
   ring

#print axioms measured_surface_volume
#print axioms round_scalar_curvature
#print axioms actual_local_volume_curvature
end AdS5CFT4.Protected.S5Heat
