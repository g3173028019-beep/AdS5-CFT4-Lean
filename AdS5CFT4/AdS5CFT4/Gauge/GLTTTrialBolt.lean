import AdS5CFT4.Gauge.GLTTTrialTensor
import AdS5CFT4.Gauge.SphericalBoltChart
/-! The fixed-period smooth Cartesian Euclidean bolt chart is
reused. Because the real trial time and radial mixed eigenvalues
are equal, its disk block is exactly ψ(r) times the entire
original smooth metric, not a coordinate-singular dτ² perturbation.
The angular trial is −2ψ(r)/3 times its own smooth metric.
This gives genuine smoothness and unchanged bolt circle ratio
for the infinitesimal perturbation at fixed boundary period. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real
open AdS5CFT4.Gauge.SphericalBolt
open AdS5CFT4.Moduli.Global
open scoped Topology

def boltRadius(H:ℝ)(p:ℝ×ℝ):ℝ:=radius H (p.1^2+p.2^2)
def cartTrial(L H:ℝ)(U V:ℝ)(p:ℝ×ℝ):ℝ:=
  psi H (boltRadius H p)*cartMetric L H p.1 p.2 U V

def sphereTrial(H:ℝ)(p:ℝ×ℝ):ℝ:=
  -2*psi H (boltRadius H p)*(boltRadius H p)^2/3

theorem true_trial_chart {L H ρ:ℝ}(lp:0<L)(hp:0<H)(θ dr dθ:ℝ):
    cartTrial L H (cos θ*dr-ρ*sin θ*dθ) (sin θ*dr+ρ*cos θ*dθ) (ρ*cos θ,ρ*sin θ)=
      psi H (radius H (ρ^2))*(A L H (ρ^2)*dr^2+ρ^2*B L H (ρ^2)*dθ^2):=by
  have E:(ρ*cos θ)^2+(ρ*sin θ)^2=ρ^2:=by linear_combination ρ^2*(Real.cos_sq_add_sin_sq θ)
  unfold cartTrial boltRadius
  dsimp only
  rw [E,actual_cart_polar lp hp]

theorem radius_smooth {H:ℝ}(hp:0<H)(p:ℝ×ℝ):
    ContDiffAt ℝ ⊤ (boltRadius H) p:=by
  unfold boltRadius radius
  have g:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>H^2+(p.1^2+p.2^2)) p:=by fun_prop
  exact g.sqrt (by positivity)

theorem psi_cart_smooth {H:ℝ}(hp:0<H)(p:ℝ×ℝ):
    ContDiffAt ℝ ⊤ (fun p=>psi H (boltRadius H p)) p:=by
  unfold psi
  exact contDiffAt_const.div ((radius_smooth hp p).pow 5)
    (pow_ne_zero _ (r_pos hp (by positivity)).ne')

theorem true_bolt_smooth_disk {L H:ℝ}(lp:0<L)(hp:0<H)(U V:ℝ)(p:ℝ×ℝ):
    ContDiffAt ℝ ⊤ (cartTrial L H U V) p:=by
  have P:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>B L H (p.1^2+p.2^2)) p:=by
    unfold B
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · unfold D;positivity
  have Q:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>Ccoef L H (p.1^2+p.2^2)) p:=by
    unfold Ccoef
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · unfold D;positivity
  have J:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>(p.1*U+p.2*V)^2) p:=by fun_prop
  have C:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>cartMetric L H p.1 p.2 U V) p:=by
    unfold cartMetric
    exact (P.mul contDiffAt_const).add (Q.mul J)
  exact (psi_cart_smooth hp p).mul C

theorem true_bolt_smooth_sphere {H:ℝ}(hp:0<H)(p:ℝ×ℝ):
    ContDiffAt ℝ ⊤ (sphereTrial H) p:=by
  unfold sphereTrial
  exact ((contDiffAt_const.mul (psi_cart_smooth hp p)).mul ((radius_smooth hp p).pow 2)).div_const 3

theorem nonzero_at_bolt {L H:ℝ}(lp:0<L)(hp:0<H):
    cartTrial L H 1 0 (0,0)=L^2/D L H ∧sphereTrial H (0,0)= -2*H^2/3:=by
  have R:boltRadius H (0,0)=H:=by simp [boltRadius,radius,Real.sqrt_sq hp.le]
  unfold cartTrial sphereTrial
  rw [R,psi]
  rw [div_self (pow_ne_zero _ hp.ne'),actual_bolt_metric_at_origin lp hp]
  norm_num

#print axioms true_trial_chart
#print axioms true_bolt_smooth_disk
#print axioms true_bolt_smooth_sphere
#print axioms nonzero_at_bolt
end AdS5CFT4.Gauge.GLTT
