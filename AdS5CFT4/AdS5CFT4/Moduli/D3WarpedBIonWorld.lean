import AdS5CFT4.Moduli.D3WarpedBIonScalarWave
import AdS5CFT4.Moduli.D3TwoCenterSaddleLocal
/-! Actual warped spectator geometry on an electric spike reaching
the source stack. The varying transverse position uses the same
Cartesian D3 harmonic kernel. The physical spike-coordinate
Jacobian is calculated from X=X∞−Q/r. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.WarpedSpectator
open Real Filter Set MeasureTheory
open scoped Topology Interval

def H(C X:ℝ):ℝ:=1+C/X^4
def movingH(C X y ε:ℝ):ℝ:=1+C/(X^2+(ε*y)^2)^2
def tipRadius(Q Xinf:ℝ):ℝ:=Q/Xinf
def depth(Q Xinf r:ℝ):ℝ:=spike Q Xinf r
def slope(Q r:ℝ):ℝ:=Q/r^2
def radialInverse(Q Xinf z:ℝ):ℝ:=Q/(Xinf-z)

theorem original_moving_H(C X y ε:ℝ):
    radialH 1 C (TwoCenter.ax X+(ε*y)•transverseAxis 1)=movingH C X y ε:=by
  unfold radialH movingH
  rw [TwoCenter.perp_distance_square X (ε*y) (by decide : (1:Fin 6)≠0)]

theorem moving_H_cont(C y:ℝ){X:ℝ}(xp:0<X):ContinuousAt (movingH C X y) 0:=by
  unfold movingH
  have D:Continuous (fun ε:ℝ=>(X^2+(ε*y)^2)^2):=by fun_prop
  have N:(X^2+((0:ℝ)*y)^2)^2≠0:=by positivity
  exact (continuousAt_const.div D.continuousAt N).const_add 1

theorem moving_H_zero(C X y:ℝ):movingH C X y 0=H C X:=by
  unfold movingH H
  norm_num
  rw [←pow_mul]

theorem actual_warp_response_on_source(T p r wt wr C y:ℝ){X:ℝ}(xp:0<X)(cp:0<C):
    Tendsto (fun ε=>(integratedLag T (movingH C X y ε) p r ε wt wr-
      integratedLag T (movingH C X y 0) p r 0 wt wr)/ε^2)
      (𝓝[≠] 0) (𝓝 (radialQuadratic T (H C X) p r wt wr)):=by
  have J:=measured_warped_quadratic T p r wt wr (movingH C X y) (moving_H_cont C y xp)
    (by rw [moving_H_zero];unfold H;positivity)
  rw [moving_H_zero] at J
  simpa only [moving_H_zero] using J

theorem depth_jet {r:ℝ}(rp:0<r)(Q Xinf:ℝ):HasDerivAt (depth Q Xinf) (slope Q r) r:=
  spike_jet rp Q Xinf

theorem depth_positive {r Q Xinf:ℝ}(qp:0<Q)(xp:0<Xinf)(hr:tipRadius Q Xinf<r):
    0<depth Q Xinf r:=by
  have rp:0<r:=(div_pos qp xp).trans hr
  unfold depth spike
  apply sub_pos.mpr
  apply (div_lt_iff₀ rp).mpr
  exact (div_lt_iff₀ xp).mp hr |>.trans_eq (mul_comm r Xinf)

theorem depth_below {r Q:ℝ}(qp:0<Q)(rp:0<r)(Xinf:ℝ):
    depth Q Xinf r<Xinf:=by unfold depth spike;linarith [div_pos qp rp]

theorem inverse_jet {Q Xinf z:ℝ}(hz:z<Xinf):
    HasDerivAt (radialInverse Q Xinf) (Q/(Xinf-z)^2) z:=by
  unfold radialInverse
  apply ((hasDerivAt_const z Q).div ((hasDerivAt_id' z).const_sub Xinf) (sub_pos.mpr hz).ne').congr_deriv
  ring

theorem depth_inverse {Q Xinf z:ℝ}(qp:0<Q)(hz:z<Xinf):
    depth Q Xinf (radialInverse Q Xinf z)=z:=by
  unfold depth spike radialInverse
  field_simp [qp.ne',(sub_pos.mpr hz).ne']
  <;>ring

def worldDensity(T Q Xinf C z wt wz:ℝ):ℝ:=
    2*π*T*Q*((H C z+Q^2/(Xinf-z)^4)*wt^2-wz^2)

theorem genuine_world_density {Q Xinf z:ℝ}(qp:0<Q)(hz:z<Xinf)(T C wt wz:ℝ):
    radialQuadratic T (H C (depth Q Xinf (radialInverse Q Xinf z)))
      (slope Q (radialInverse Q Xinf z)) (radialInverse Q Xinf z) wt
      (slope Q (radialInverse Q Xinf z)*wz)*(Q/(Xinf-z)^2)
      =worldDensity T Q Xinf C z wt wz:=by
  rw [depth_inverse qp hz]
  unfold radialQuadratic slope radialInverse worldDensity
  field_simp [qp.ne',(sub_pos.mpr hz).ne']
  <;>ring

#print axioms original_moving_H
#print axioms actual_warp_response_on_source
#print axioms depth_jet
#print axioms inverse_jet
#print axioms genuine_world_density
end AdS5CFT4.Moduli.D3BIon.WarpedSpectator
