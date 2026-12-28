import AdS5CFT4.Moduli.STUAngleKK
import AdS5CFT4.Moduli.D3ChargedSolution
/-! Equal R-charge IIB uplift: actual Hopf circle on S5 in three
real planes, obtained from the original STU polar tangent map.
For X_i=1 and equal canonical A^i=A/√3 the physical coframe is
θ=Lη+A/√3. Contact η and curvature dη=2J are genuine ambient
sphere forms. This is the selected equal-vector uplift, not a
new definition of the full non-Abelian consistent truncation. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open Real Finset
open scoped BigOperators
abbrev V:=Fin 6→ℝ
def dot(x y:V):ℝ:=∑i:Fin 6,x i*y i
def complexJ(x:V):V:=![-x 1,x 0,-x 3,x 2,-x 5,x 4]
lemma dot_add(x y z:V):dot x (y+z)=dot x y+dot x z:=by unfold dot;simp [Pi.add_apply,mul_add,sum_add_distrib]
lemma dot_sub(x y z:V):dot x (y-z)=dot x y-dot x z:=by unfold dot;simp [Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma dot_comm(x y:V):dot x y=dot y x:=by unfold dot;simp_rw [mul_comm]
lemma dot_scale(x y:V)(a:ℝ):dot x (a • y)=a*dot x y:=by
  unfold dot
  rw [mul_sum];apply sum_congr rfl;intro i _;simp [Pi.smul_apply,smul_eq_mul];ring
lemma dot_addL(x y z:V):dot (x+y) z=dot x z+dot y z:=by rw [dot_comm,dot_add,dot_comm z x,dot_comm z y]
lemma dot_subL(x y z:V):dot (x-y) z=dot x z-dot y z:=by rw [dot_comm,dot_sub,dot_comm z x,dot_comm z y]
lemma dot_scaleL(x y:V)(a:ℝ):dot (a • x) y=a*dot x y:=by rw [dot_comm,dot_scale,dot_comm y x]
theorem J_square(x:V):complexJ (complexJ x)= -x:=by
  funext i;fin_cases i <;>simp [complexJ,Pi.neg_apply]
theorem J_orthogonal(x y:V):dot (complexJ x) (complexJ y)=dot x y:=by simp [dot,complexJ,Fin.sum_univ_succ];ring
theorem J_skew(x y:V):dot (complexJ x) y= -dot x (complexJ y):=by simp [dot,complexJ,Fin.sum_univ_succ];ring
theorem Reeb_tangent(x:V):dot x (complexJ x)=0:=by
  have h:=J_skew x x
  rw [dot_comm (complexJ x) x] at h
  linarith
theorem J_linear(x y:V)(t:ℝ):complexJ (x+t • y)=complexJ x+t • complexJ y:=by
  funext i;fin_cases i <;>simp [complexJ,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def eta(x v:V):ℝ:=dot (complexJ x) v
def Jform(u v:V):ℝ:=dot (complexJ u) v
theorem eta_directional(x u v:V):
    HasDerivAt (fun t:ℝ=>eta (x+t • u) v) (Jform u v) 0:=by
  have e:(fun t:ℝ=>eta (x+t • u) v)=fun t=>eta x v+t*Jform u v:=by
    funext t;unfold eta Jform;rw [J_linear,dot_addL,dot_scaleL]
  rw [e]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (Jform u v)).const_add (eta x v)
theorem true_contact_curvature(x u v:V):
    deriv (fun t:ℝ=>eta (x+t • u) v) 0-
      deriv (fun t:ℝ=>eta (x+t • v) u) 0=2*Jform u v:=by
  rw [(eta_directional x u v).deriv,(eta_directional x v u).deriv]
  unfold Jform
  rw [J_skew v u,dot_comm v (complexJ u)]
  ring
def horizontal(x v:V):V:=v-(dot x v) • x-(eta x v) • complexJ x
theorem horizontal_tangent(x v:V)(hx:dot x x=1):
    dot x (horizontal x v)=0 ∧ eta x (horizontal x v)=0:=by
  have h:=Reeb_tangent x
  have jj:=J_orthogonal x x
  constructor
  · unfold horizontal eta
    rw [dot_sub,dot_sub,dot_scale,dot_scale,hx,h]
    ring
  · unfold horizontal eta
    rw [dot_sub,dot_sub,dot_scale,dot_scale,dot_comm (complexJ x) x,h,jj,hx]
    ring
theorem J_horizontal(x v:V)(hv:dot x v=0)(hh:eta x v=0):
    dot x (complexJ v)=0 ∧ eta x (complexJ v)=0:=by
  constructor
  · rw [←neg_eq_zero,←J_skew];exact hh
  · unfold eta;rw [J_orthogonal];exact hv
theorem horizontal_dot(x v z:V)(hx:dot x x=1)(hv:dot x v=0)(hz:dot x z=0):
    dot (horizontal x v) (horizontal x z)=dot v z-eta x v*eta x z:=by
  have h:=Reeb_tangent x
  have jj:=J_orthogonal x x
  unfold horizontal eta
  rw [hv,hz]
  simp only [zero_smul,sub_zero,dot_subL,dot_scaleL,dot_sub,dot_scale]
  rw [dot_comm v (complexJ x),jj,hx]
  ring

def planeFlat(mu phi:STU.Charge):V:=![
  STU.KK.planeMap mu phi 0 0,STU.KK.planeMap mu phi 0 1,
  STU.KK.planeMap mu phi 1 0,STU.KK.planeMap mu phi 1 1,
  STU.KK.planeMap mu phi 2 0,STU.KK.planeMap mu phi 2 1]
def jetFlat(mu phi dm dp:STU.Charge):V:=![
  STU.KK.planeJet mu phi dm dp 0 0,STU.KK.planeJet mu phi dm dp 0 1,
  STU.KK.planeJet mu phi dm dp 1 0,STU.KK.planeJet mu phi dm dp 1 1,
  STU.KK.planeJet mu phi dm dp 2 0,STU.KK.planeJet mu phi dm dp 2 1]
theorem actual_equal_plane_shift(mu phi dm dp:STU.Charge)(c:ℝ):
    jetFlat mu phi dm (fun i=>dp i+c)=jetFlat mu phi dm dp+c • complexJ (planeFlat mu phi):=by
  funext i;fin_cases i <;>simp [jetFlat,planeFlat,complexJ,STU.KK.planeJet,STU.KK.planeMap,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def contactPhysical(L A:ℝ)(x v:V):ℝ:=L*eta x v+A/sqrt 3
theorem actual_uplift_metric_split {L:ℝ}(lp:0<L)(A B:ℝ)(x v z:V)
    (hx:dot x x=1)(hv:dot x v=0)(hz:dot x z=0):
    L^2*dot (v+(A/(sqrt 3*L)) • complexJ x) (z+(B/(sqrt 3*L)) • complexJ x)=
      L^2*dot (horizontal x v) (horizontal x z)+contactPhysical L A x v*contactPhysical L B x z:=by
  rw [horizontal_dot x v z hx hv hz]
  simp only [dot_addL,dot_add,dot_scaleL,dot_scale,J_orthogonal,hx,eta,contactPhysical]
  rw [dot_comm v (complexJ x)]
  field_simp [lp.ne', (sqrt_pos.2 (by norm_num:0<(3:ℝ))).ne']
  <;>ring

/-- Actual derivative of the physical equal-charge contact one-form
on the radial RN potential and the real ambient sphere. The
coefficients are the original derivatives, not assigned curvature. -/
def theta(L H a r:ℝ)(x v:V)(dt:ℝ):ℝ:=L*eta x v+Charge.phi H a r*dt/sqrt 3
theorem theta_directional {L H a r:ℝ}(rp:0<r)(x u v:V)(dr dt:ℝ):
    HasDerivAt (fun t:ℝ=>theta L H a (r+t*dr) (x+t • u) v dt)
      (L*Jform u v+Charge.fluxE a r*dr*dt/sqrt 3) 0:=by
  have d:HasDerivAt (fun t:ℝ=>r+t*dr) dr 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const dr).const_add r
  have e:HasDerivAt (fun t:ℝ=>Charge.phi H a (r+t*dr)) (Charge.fluxE a r*dr) 0:=by
    have d2:HasDerivAt (fun t:ℝ=>(r+t*dr)^2) (2*r*dr) 0:=by
      simpa using d.fun_pow 2
    have q:HasDerivAt (fun t:ℝ=>a/(r+t*dr)^2) ((0*r^2-a*(2*r*dr))/(r^2)^2) 0:=by
      convert (hasDerivAt_const (0:ℝ) a).fun_div d2 (by simpa using pow_ne_zero 2 rp.ne') using 1
      <;>simp
    unfold Charge.phi
    apply ((hasDerivAt_const (0:ℝ) (a/H^2)).fun_sub q).congr_deriv
    unfold Charge.fluxE
    field_simp [rp.ne'] <;>ring
  unfold theta
  exact ((eta_directional x u v).const_mul L).fun_add ((e.mul_const dt).div_const (sqrt 3))
theorem actual_theta_curvature {L H a r:ℝ}(rp:0<r)(x u v:V)(dr ds dt dt':ℝ):
    deriv (fun t:ℝ=>theta L H a (r+t*dr) (x+t • u) v dt') 0-
    deriv (fun t:ℝ=>theta L H a (r+t*ds) (x+t • v) u dt) 0=
    2*L*Jform u v+Charge.fluxE a r*(dr*dt'-ds*dt)/sqrt 3:=by
  rw [(theta_directional rp x u v dr dt').deriv,(theta_directional rp x v u ds dt).deriv]
  unfold Jform
  rw [J_skew v u,dot_comm v (complexJ u)]
  ring

#print axioms true_contact_curvature
#print axioms horizontal_tangent
#print axioms J_horizontal
#print axioms actual_equal_plane_shift
#print axioms actual_uplift_metric_split
#print axioms actual_theta_curvature
end AdS5CFT4.Moduli.EqualR
