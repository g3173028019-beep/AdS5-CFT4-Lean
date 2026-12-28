import AdS5CFT4.Moduli.CoulombOniumCartesian
import AdS5CFT4.Moduli.CoulombOniumRadialGround
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! Independent ordinary three-dimensional Haar normalization of the
actual Cartesian ground wave. The half-line function u(r) is exactly
sqrt(4π) r times the normalized physical s-wave radial profile. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open Real Metric MeasureTheory Set
open scoped Topology
lemma gamma_fivehalf:Gamma (5/2)=3*sqrt π/4:=by
 rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),
   show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
 ring
theorem physical_ball_volume:
 (volume (ball (0:Space) 1)).toReal=4*π/3:=by
 rw [EuclideanSpace.volume_ball]
 norm_num [gamma_fivehalf]
 have Q:sqrt π^2=π:=sq_sqrt pi_pos.le
 rw [show (sqrt π)^3=(sqrt π)^2*sqrt π by ring,Q]
 have H:0<sqrt π:=sqrt_pos.mpr pi_pos
 have E:π*sqrt π/(3*sqrt π/4)=4*π/3:=by field_simp [H.ne'] <;>ring
 rw [E,ENNReal.toReal_ofReal (by positivity)]
theorem physical_radial_read(f:ℝ→ℝ):
 (∫x:Space,f ‖x‖)=4*π*(∫r in Ioi (0:ℝ),r^2*f r):=by
 rw [integral_fun_norm_addHaar (volume:Measure Space),Measure.real,physical_ball_volume]
 simp [finrank_euclideanSpace,smul_eq_mul,nsmul_eq_mul]
 ring
#print axioms physical_ball_volume
#print axioms physical_radial_read
end AdS5CFT4.Moduli.CoulombOnium
