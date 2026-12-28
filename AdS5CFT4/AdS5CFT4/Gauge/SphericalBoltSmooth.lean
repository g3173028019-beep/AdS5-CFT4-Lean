import AdS5CFT4.Gauge.SphericalBoltEinstein
/-! Smoothness and nondegeneracy of the entire fixed Cartesian bolt
family in (H,x,y), in addition to the explicit tangent. Standard
tensorial pullback of Ricci identifies the punctured-chart equation;
continuity of the smooth geometric residual fixes its cap value. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Filter Set
open scoped Topology
theorem actual_cart_positive {L h:ℝ}(lp:0<L)(hp:0<h)(x y U V:ℝ)(N:U^2+V^2>0):
    0<cartMetric L h x y U V:=by
  let s:=x^2+y^2
  by_cases n:s=0
  · have X:x=0:=by dsimp [s] at n;nlinarith [sq_nonneg y]
    have Y:y=0:=by dsimp [s] at n;nlinarith [sq_nonneg x]
    rw [X,Y,actual_bolt_metric_at_origin lp hp]
    exact mul_pos (div_pos (sq_pos_of_pos lp) (d_pos lp h)) N
  · have S:0<s:=lt_of_le_of_ne (by dsimp [s];positivity) (Ne.symm n)
    have E:(x*U+y*V)^2+(x*V-y*U)^2=s*(U^2+V^2):=by dsimp [s];ring
    have P:s*cartMetric L h x y U V=
      A L h s*(x*U+y*V)^2+B L h s*(x*V-y*U)^2:=by
      unfold cartMetric
      change s*(B L h s*(U^2+V^2)+Ccoef L h s*(x*U+y*V)^2)=_
      linear_combination ((x*U+y*V)^2)*(A_B lp hp S.le)-B L h s*E
    have Q:0<A L h s*(x*U+y*V)^2+B L h s*(x*V-y*U)^2:=by
      have z:0<(x*U+y*V)^2+(x*V-y*U)^2:=by rw [E];positivity
      have a:=A_pos lp S.le (h:=h)
      have b:=B_pos lp hp S.le
      rcases lt_or_eq_of_le (sq_nonneg (x*U+y*V)) with q|q
      · exact add_pos_of_pos_of_nonneg (mul_pos a q) (mul_nonneg b.le (sq_nonneg _))
      · have w:0<(x*V-y*U)^2:=by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg a.le (sq_nonneg _)) (mul_pos b w)
    rw [←P] at Q
    exact (mul_pos_iff_of_pos_left S).mp Q
def sqRadius(p:ℝ×ℝ×ℝ):ℝ:=p.2.1^2+p.2.2^2
theorem joint_B_smooth {L h:ℝ}(lp:0<L)(hp:0<h)(x y:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>B L p.1 (sqRadius p)) (h,x,y):=by
  have N:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>bn L p.1 (sqRadius p)) (h,x,y):=by
    unfold bn D sqRadius;fun_prop
  have Q:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>bd L p.1 (sqRadius p)) (h,x,y):=by
    unfold bd D sqRadius;fun_prop
  exact N.div Q (bd_pos lp hp (by unfold sqRadius;positivity)).ne'
theorem joint_C_smooth {L h:ℝ}(lp:0<L)(hp:0<h)(x y:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>Ccoef L p.1 (sqRadius p)) (h,x,y):=by
  have N:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>cn L p.1 (sqRadius p)) (h,x,y):=by
    unfold cn D sqRadius;fun_prop
  have Q:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>cd L p.1 (sqRadius p)) (h,x,y):=by
    unfold cd bd D sqRadius;fun_prop
  have E:(fun p:ℝ×ℝ×ℝ=>Ccoef L p.1 (sqRadius p))=
      (fun p:ℝ×ℝ×ℝ=>cn L p.1 (sqRadius p)/cd L p.1 (sqRadius p)):=by
    funext p
    unfold Ccoef cn cd bd
    congr 1 <;>ring
  rw [E]
  exact N.div Q (cd_pos lp hp (by unfold sqRadius;positivity)).ne'
theorem joint_cart_smooth {L h:ℝ}(lp:0<L)(hp:0<h)(x y U V:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>cartMetric L p.1 p.2.1 p.2.2 U V) (h,x,y):=by
  have K:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>(p.2.1*U+p.2.2*V)^2) (h,x,y):=by fun_prop
  exact ((joint_B_smooth lp hp x y).mul contDiffAt_const).add ((joint_C_smooth lp hp x y).mul K)
def rhoCart(x y:ℝ):ℝ:=Real.sqrt (x^2+y^2)
def tangentR(x y U V:ℝ):ℝ:=(x*U+y*V)/rhoCart x y
def tangentAngle(x y U V:ℝ):ℝ:=(x*V-y*U)/(x^2+y^2)
theorem actual_inverse_polar_tangent {ρ:ℝ}(rp:0<ρ)(θ U V:ℝ):
    tangentR (ρ*cos θ) (ρ*sin θ) (cos θ*U-ρ*sin θ*V) (sin θ*U+ρ*cos θ*V)=U∧
    tangentAngle (ρ*cos θ) (ρ*sin θ) (cos θ*U-ρ*sin θ*V) (sin θ*U+ρ*cos θ*V)=V:=by
  have I:=Real.cos_sq_add_sin_sq θ
  have E:(ρ*cos θ)^2+(ρ*sin θ)^2=ρ^2:=by linear_combination ρ^2*I
  have R0:ρ*cos θ*(cos θ*U-ρ*sin θ*V)+ρ*sin θ*(sin θ*U+ρ*cos θ*V)=ρ*U:=by
    linear_combination (ρ*U)*I
  have R1:ρ*cos θ*(sin θ*U+ρ*cos θ*V)-ρ*sin θ*(cos θ*U-ρ*sin θ*V)=ρ^2*V:=by
    linear_combination (ρ^2*V)*I
  unfold tangentR tangentAngle rhoCart
  rw [E,Real.sqrt_sq rp.le,R0,R1]
  constructor <;>field_simp [rp.ne']
#print axioms actual_cart_positive
#print axioms joint_cart_smooth
#print axioms actual_inverse_polar_tangent
end AdS5CFT4.Gauge.SphericalBolt
