import AdS5CFT4.Gauge.GLTurningProfiles
import AdS5CFT4.Gauge.SphericalBoltChart
/-! Genuine source-free smooth bolt representative of the turning
TT mode (not just a finite radial expression). The coefficient
Q−T factors exactly by ρ²=r²−H², allowing the nonidentical disk
directions of this TT tensor to extend smoothly in Cartesian
coordinates. The area perturbation is nonzero. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real Filter Set
open AdS5CFT4.Moduli.Global
open scoped Topology
namespace Bolt
open AdS5CFT4.Gauge.SphericalBolt
def sqR(H s:ℝ):ℝ:=H^2+s
def tB(H s:ℝ):ℝ:= -3*H^2*(sqR H s+H^2)/(2*(sqR H s)^2*(sqR H s+3*H^2))
def qB(H s:ℝ):ℝ:= -3*H^4/((sqR H s)^2*(sqR H s+3*H^2))
def splitB(H s:ℝ):ℝ:=3*H^2/(2*(sqR H s)^2*(sqR H s+3*H^2))
def sphereB(H s:ℝ):ℝ:=H^2/(2*sqR H s)

theorem true_profiles {H s:ℝ}(hp:0<H)(sp:0≤s):
    T H (radius H s)=tB H s∧Q H (radius H s)=qB H s∧
      (radius H s)^2*A H (radius H s)=sphereB H s:=by
  have R:=r_pos hp sp
  have S:=r_sq hp sp
  have R4:(radius H s)^4=(H^2+s)^2:=by rw [show (radius H s)^4=((radius H s)^2)^2 by ring,S]
  have E:denom H (radius H s)=(H^2+s)^2*(H^2+s+3*H^2):=by
    unfold denom
    rw [show (radius H s)^6=((radius H s)^2)^3 by ring,R4,S];ring
  rw [T_closed H R]
  unfold tB qB Q sphereB sqR
  rw [E,R4,S]
  constructor
  · ring
  constructor
  · rfl
  · unfold A
    rw [R4]
    field_simp [show H^2+s≠0 by positivity]

theorem actual_difference {H s:ℝ}(hp:0<H)(sp:0≤s):
    qB H s-tB H s=s*splitB H s:=by
  unfold qB tB splitB sqR
  field_simp [show H^2+s≠0 by positivity,show H^2+s+3*H^2≠0 by positivity];ring

def cart(L H x y U V:ℝ):ℝ:=
  tB H (x^2+y^2)*B L H (x^2+y^2)*(U^2+V^2)+
    (tB H (x^2+y^2)*Ccoef L H (x^2+y^2)+
      splitB H (x^2+y^2)*AdS5CFT4.Gauge.SphericalBolt.A L H (x^2+y^2))*(x*U+y*V)^2

theorem true_cartesian_pullback {L H ρ:ℝ}(lp:0<L)(hp:0<H)(θ U V:ℝ):
    cart L H (ρ*cos θ) (ρ*sin θ) (cos θ*U-ρ*sin θ*V) (sin θ*U+ρ*cos θ*V)=
      Q H (radius H (ρ^2))*AdS5CFT4.Gauge.SphericalBolt.A L H (ρ^2)*U^2+
      T H (radius H (ρ^2))*ρ^2*B L H (ρ^2)*V^2:=by
  have K:=Real.cos_sq_add_sin_sq θ
  have E:(ρ*cos θ)^2+(ρ*sin θ)^2=ρ^2:=by linear_combination ρ^2*K
  have X:(cos θ*U-ρ*sin θ*V)^2+(sin θ*U+ρ*cos θ*V)^2=U^2+ρ^2*V^2:=by linear_combination (U^2+ρ^2*V^2)*K
  have Y:ρ*cos θ*(cos θ*U-ρ*sin θ*V)+ρ*sin θ*(sin θ*U+ρ*cos θ*V)=ρ*U:=by linear_combination ρ*U*K
  obtain ⟨T0,Q0,_⟩:=true_profiles hp (sq_nonneg ρ)
  unfold cart
  rw [E,X,Y,T0,Q0]
  have B0:=A_B lp hp (sq_nonneg ρ)
  have B1:=actual_difference hp (sq_nonneg ρ)
  linear_combination (tB H (ρ^2)*U^2)*B0-(AdS5CFT4.Gauge.SphericalBolt.A L H (ρ^2)*U^2)*B1

theorem actual_cart_nonzero_sphere {H:ℝ}(hp:0<H):sphereB H 0=1/2:=by
  unfold sphereB sqR
  field_simp [hp.ne'] <;>ring

theorem smooth_cartesian {L H:ℝ}(lp:0<L)(hp:0<H)(U V:ℝ)(p:ℝ×ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>cart L H p.1 p.2 U V) p:=by
  let s:ℝ×ℝ→ℝ:=fun p=>p.1^2+p.2^2
  have P:ContDiffAt ℝ ⊤ (fun p=>tB H (s p)) p:=by
    unfold tB sqR s
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · positivity
  have J:ContDiffAt ℝ ⊤ (fun p=>splitB H (s p)) p:=by
    unfold splitB sqR s
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · positivity
  have B0:ContDiffAt ℝ ⊤ (fun p=>B L H (s p)) p:=by
    unfold B D s
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · positivity
  have C0:ContDiffAt ℝ ⊤ (fun p=>Ccoef L H (s p)) p:=by
    unfold Ccoef D s
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · positivity
  have A0:ContDiffAt ℝ ⊤ (fun p=>AdS5CFT4.Gauge.SphericalBolt.A L H (s p)) p:=by
    unfold AdS5CFT4.Gauge.SphericalBolt.A D s
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · positivity
  have R:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>(p.1*U+p.2*V)^2) p:=by fun_prop
  exact ((P.mul B0).mul contDiffAt_const).add (((P.mul C0).add (J.mul A0)).mul R)

theorem smooth_sphere {H:ℝ}(hp:0<H)(p:ℝ×ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>sphereB H (p.1^2+p.2^2)) p:=by
  unfold sphereB sqR
  apply ContDiffAt.div
  · fun_prop
  · fun_prop
  · positivity

end Bolt
#print axioms Bolt.true_cartesian_pullback
#print axioms Bolt.smooth_cartesian
#print axioms Bolt.smooth_sphere
#print axioms Bolt.actual_cart_nonzero_sphere
end AdS5CFT4.Gauge.GLTurningTT
