import AdS5CFT4.Moduli.D3PolyakovCigar
import AdS5CFT4.Moduli.D3BallRT
/-! Actual Euclidean black D3 local metric pulled back from r=L²/z.
A fixed smooth vacuum hemisphere trial may lie in a spatial circle
plane or a local time-space plane (no thermal winding). The second
pullback has a genuine nonzero zθ cross component at finite μ. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalCircle
open Real Matrix
open scoped BigOperators Matrix

def mu (L H:ℝ):ℝ:=(H/L^2)^4
def f (m z:ℝ):ℝ:=1-m*z^4
def rCoord (L z:ℝ):ℝ:=L^2/z

def originalMetric (L H r:ℝ)(u v:FourTangent)(dr dR:ℝ):ℝ:=
    Black.lapse L H r*u 0*v 0+r^2/L^2*(∑i:Fin 3,u i.succ*v i.succ)
       +dr*dR/Black.lapse L H r

def zMetric (L m z:ℝ)(u v:FourTangent)(dy dY:ℝ):ℝ:=
    L^2/z^2*(f m z*u 0*v 0+(∑i:Fin 3,u i.succ*v i.succ)+dy*dY/f m z)

theorem rad_jet (L:ℝ){z:ℝ}(zp:0<z):
    HasDerivAt (rCoord L) (-L^2/z^2) z:=by
  apply ((hasDerivAt_const z (L^2)).div (hasDerivAt_id' z) zp.ne').congr_deriv
  ring

theorem lapse_z {L z:ℝ}(Lp:0<L)(zp:0<z)(H:ℝ):
    Black.lapse L H (rCoord L z)=L^2/z^2*f (mu L H) z:=by
  unfold Black.lapse rCoord f mu
  field_simp [Lp.ne',zp.ne'] <;>ring

theorem actual_coord_pullback {L H z:ℝ}(Lp:0<L)(Hp:0<H)(zp:0<z)(ext:0<f (mu L H) z)
    (u v:FourTangent)(dz dZ:ℝ):
    originalMetric L H (rCoord L z) u v (deriv (rCoord L) z*dz) (deriv (rCoord L) z*dZ)=
      zMetric L (mu L H) z u v dz dZ:=by
  rw [originalMetric,zMetric,lapse_z Lp zp,(rad_jet L zp).deriv]
  unfold rCoord
  field_simp [Lp.ne',zp.ne',ext.ne'] <;>ring

/-- Time extent is less than the Euclidean thermal period; this is
only a local coordinate embedding, not a wrapped temporal Wilson loop. -/
def insideCigar (L H R:ℝ):Prop:=0<L∧0<H∧0<R∧R<L^2/H∧2*R<Polyakov.β L H

theorem actual_circle_exterior {L H R:ℝ}(h:insideCigar L H R){z:ℝ}(zp:0<z)(zr:z≤R):
    0<f (mu L H) z:=by
  obtain ⟨Lp,Hp,Rp,ext,_⟩:=h
  have p:0<H/L^2:=by positivity
  have h: H/L^2*z<1:=by
    have X:z<L^2/H:=lt_of_le_of_lt zr ext
    have E:H/L^2*(L^2/H)=1:=by field_simp [Lp.ne',Hp.ne']
    calc
      _<H/L^2*(L^2/H):=mul_lt_mul_of_pos_left X p
      _=1:=E
  unfold f mu
  rw [←mul_pow]
  have P:=pow_lt_pow_left₀ h (by positivity) (by decide:4≠0)
  simpa using P

def sphereRadius (R z:ℝ):ℝ:=sqrt (R^2-z^2)
theorem sphere_radius_jet {z R:ℝ}(zp:0<z)(lt:z<R):
    HasDerivAt (sphereRadius R) (-z/sphereRadius R z) z:=by
  have p:0<R^2-z^2:=by nlinarith
  have D:HasDerivAt (fun x:ℝ=>R^2-x^2) (-2*z) z:=by
    simpa using (hasDerivAt_const z (R^2)).fun_sub (hasDerivAt_pow 2 z)
  apply (D.sqrt p.ne').congr_deriv
  unfold sphereRadius
  field_simp [(sqrt_pos.2 p).ne'] <;>ring

def circleEmbed (temporal:Bool)(ρ θ:ℝ):FourTangent:=
  if temporal then ![ρ*sin θ,ρ*cos θ,0,0]
  else ![0,ρ*cos θ,ρ*sin θ,0]

def dCircleZ (temporal:Bool)(d θ:ℝ):FourTangent:=
  if temporal then ![d*sin θ,d*cos θ,0,0]
  else ![0,d*cos θ,d*sin θ,0]

def dCircleAngle (temporal:Bool)(ρ θ:ℝ):FourTangent:=
  if temporal then ![ρ*cos θ,-ρ*sin θ,0,0]
  else ![0,-ρ*sin θ,ρ*cos θ,0]

theorem true_z_tangent {R z:ℝ}(zp:0<z)(lt:z<R)(time:Bool)(θ:ℝ)(i:Fin 4):
    HasDerivAt (fun y=>circleEmbed time (sphereRadius R y) θ i)
      (dCircleZ time (-z/sphereRadius R z) θ i) z:=by
  have d:=sphere_radius_jet zp lt
  cases time <;>fin_cases i <;>simp only [circleEmbed,dCircleZ,if_true,if_false,vecHead,vecTail]
  all_goals first | exact d.mul_const _ | exact hasDerivAt_const _ _

theorem true_angle_tangent (time:Bool)(R z θ:ℝ)(i:Fin 4):
    HasDerivAt (fun x=>circleEmbed time (sphereRadius R z) x i)
      (dCircleAngle time (sphereRadius R z) θ i) θ:=by
  cases time <;>fin_cases i <;>simp [circleEmbed,dCircleAngle]
  all_goals first | exact hasDerivAt_const _ _ | exact (hasDerivAt_sin θ).const_mul _ |
    (simpa only [mul_neg,neg_mul] using (hasDerivAt_cos θ).const_mul (sphereRadius R z))

def worldVec (time:Bool)(ρ d θ:ℝ)(i:Fin 2):FourTangent:=
  if i=0 then dCircleZ time d θ else dCircleAngle time ρ θ

def gram (L m z:ℝ)(time:Bool)(ρ d θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  Matrix.of (fun i j=>zMetric L m z (worldVec time ρ d θ i) (worldVec time ρ d θ j)
    (if i=0 then 1 else 0) (if j=0 then 1 else 0))

theorem gram_space (L m z ρ d θ:ℝ):
    gram L m z false ρ d θ=(L^2/z^2) • !![d^2+1/f m z,0;0,ρ^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [gram,zMetric,worldVec,dCircleZ,dCircleAngle,Fin.sum_univ_three,
      ←mul_assoc,pow_two] <;>
    ring_nf <;>try simp
  all_goals try left
  all_goals first | (linear_combination d^2*(sin_sq_add_cos_sq θ)) |
    (linear_combination ρ^2*(sin_sq_add_cos_sq θ)) |
    (linear_combination (L^2*(z^2)⁻¹*d^2)*(sin_sq_add_cos_sq θ)) |
    (linear_combination (L^2*(z^2)⁻¹*ρ^2)*(sin_sq_add_cos_sq θ))

theorem gram_time (L m z ρ d θ:ℝ):
    gram L m z true ρ d θ=(L^2/z^2) •
      !![1/f m z+d^2*(cos θ^2+f m z*sin θ^2),d*ρ*sin θ*cos θ*(f m z-1);
         d*ρ*sin θ*cos θ*(f m z-1),ρ^2*(sin θ^2+f m z*cos θ^2)]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [gram,zMetric,worldVec,dCircleZ,dCircleAngle,Fin.sum_univ_three,←mul_assoc,pow_two] <;>ring_nf <;>simp

theorem det_space (L m z ρ d θ:ℝ):
    (gram L m z false ρ d θ).det=L^4/z^4*ρ^2*(d^2+1/f m z):=by
  rw [gram_space,Matrix.det_smul,Matrix.det_fin_two]
  simp
  ring

theorem det_time (L m z ρ d θ:ℝ)(fp:0<f m z):
    (gram L m z true ρ d θ).det=L^4/z^4*ρ^2*(f m z*d^2+cos θ^2+sin θ^2/f m z):=by
  rw [gram_time,Matrix.det_smul,Matrix.det_fin_two]
  simp
  have h:=sin_sq_add_cos_sq θ
  calc
    _=L^4/z^4*ρ^2*(f m z*d^2*(sin θ^2+cos θ^2)^2+cos θ^2+sin θ^2/f m z):=by
      field_simp [fp.ne'] <;>ring
    _=_:=by rw [h];ring

#print axioms actual_coord_pullback
#print axioms true_z_tangent
#print axioms true_angle_tangent
#print axioms det_space
#print axioms det_time
end AdS5CFT4.Moduli.ThermalCircle
