import AdS5CFT4.Moduli.D3KKShockCrossover
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! Long-distance dominance of the zero spherical harmonic and
independent local eight-dimensional Green normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Real Filter Set
open scoped Topology

def gapSlope:ℝ:=3-massHat 0
theorem mass_zero_bounds:2≤massHat 0 ∧ massHat 0<3:=by
  have E:=massHat_sq 0
  have P:=massHat_pos 0
  norm_num [modeSq] at E
  constructor <;> nlinarith
theorem gap_pos:0<gapSlope:=sub_pos.mpr mass_zero_bounds.2

theorem gap_bound(l:ℕ):gapSlope*(l:ℝ)≤massHat l-massHat 0:=by
  cases l with
  | zero=>simp
  | succ n=>
    have H:1≤((n+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos n
    have E:=mass_bounds (n+1)
    unfold gapSlope
    nlinarith [mul_nonneg (sub_nonneg.mpr mass_zero_bounds.1) (sub_nonneg.mpr H)]

theorem normalized_sandwich {r:ℝ}(rp:0<r):
    1≤exp (massHat 0*r)*total r ∧ exp (massHat 0*r)*total r≤geo (exp (-gapSlope*r)):=by
  let A:ℕ→ℝ:=fun l=>exp (massHat 0*r)*term l r
  have H:Summable A:=(sum_exists rp).mul_left _
  have S:(∑' l,A l)=exp (massHat 0*r)*total r:=by simp [A,total,tsum_mul_left]
  have E(l:ℕ):A l=multiplicity l*exp (-(massHat l-massHat 0)*r):=by
    unfold A term
    rw [←mul_assoc,mul_comm (exp (massHat 0*r)) (multiplicity l),mul_assoc,←exp_add]
    congr 1;ring
  have T:∀l,0≤A l:=by intro l;rw [E];exact mul_nonneg (mult_nonneg l) (exp_pos _).le
  have Z:A 0=1:=by rw [E];simp
  rw [←S]
  constructor
  · rw [←Z]
    exact H.le_tsum 0 (fun i _=>T i)
  · have p:0<gapSlope*r:=mul_pos gap_pos rp
    have Q:=generating (z:=exp (-gapSlope*r)) (by rw [abs_of_pos (exp_pos _)];exact exp_lt_one_iff.mpr (by linarith))
    unfold geo
    rw [←Q.tsum_eq]
    apply H.tsum_le_tsum _ Q.summable
    intro l
    rw [E,←exp_natCast_mul]
    apply mul_le_mul_of_nonneg_left _ (mult_nonneg l)
    apply exp_le_exp.mpr
    have B:=gap_bound l
    nlinarith

theorem long_total:Tendsto (fun r:ℝ=>exp (massHat 0*r)*total r) atTop (𝓝 1):=by
  have A:Tendsto (fun r:ℝ=>exp (-gapSlope*r)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr gap_pos))
  have C:ContinuousAt geo 0:=by
    unfold geo
    have U:ContinuousAt (fun z:ℝ=>1+z) 0:=by fun_prop
    have D:ContinuousAt (fun z:ℝ=>(1-z)^5) 0:=by fun_prop
    have nz:(1-(0:ℝ))^5≠0:=by norm_num
    exact U.div D nz
  have Q:=C.tendsto.comp A
  have E:geo 0=1:=by norm_num [geo]
  rw [E] at Q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Q
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    exact (normalized_sandwich rp).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    exact (normalized_sandwich rp).2

theorem long_green:Tendsto (fun r:ℝ=>exp (massHat 0*r)*r*diagonalGreen r) atTop
    (𝓝 (1/(4*π^4))):=by
  have H:=long_total.div_const (4*π^4)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold diagonalGreen
  field_simp [rp.ne',pi_ne_zero] <;>ring

open MeasureTheory Metric
abbrev FlatEight:=EuclideanSpace ℝ (Fin 8)
abbrev FlatSphere:=Metric.sphere (0:FlatEight) 1
def flatSphereArea:Measure FlatSphere:=(MeasureTheory.volume:Measure FlatEight).toSphere

theorem actual_flatS7_area:flatSphereArea.real univ=π^4/3:=by
  rw [flatSphereArea,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (k:=4)
      (show Module.finrank ℝ FlatEight=2*4 by simp) _ _]
  norm_num [FlatEight,Nat.factorial]
  rw [ENNReal.toReal_ofReal (by positivity:0≤π^4/24)]
  ring

theorem actual_flat_eight_flux {r:ℝ}(rp:0<r):
    -(flatSphereArea.real univ*r^7)*deriv (fun t:ℝ=>1/(2*π^4*t^6)) r=1:=by
  have J:HasDerivAt (fun t:ℝ=>1/(2*π^4*t^6)) (-6/(2*π^4*r^7)) r:=by
    have H:HasDerivAt (fun t:ℝ=>2*π^4*t^6) (2*π^4*(6*r^5)) r:=by
      simpa using ((hasDerivAt_id' r).pow 6).const_mul (2*π^4)
    apply ((hasDerivAt_const r (1:ℝ)).fun_div H (by positivity)).congr_deriv
    field_simp [rp.ne',pi_ne_zero] <;>ring
  rw [actual_flatS7_area,J.deriv]
  field_simp [rp.ne',pi_ne_zero] <;>ring

#print axioms normalized_sandwich
#print axioms long_green
#print axioms actual_flatS7_area
#print axioms actual_flat_eight_flux
end AdS5CFT4.Moduli.KKShock
