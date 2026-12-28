import AdS5CFT4.Gauge.RNSphereJTMaxwell
/-! True extremal fixed-charge attractor and local linear JT
action from the independently reduced Routhian, not from an
assumed two-dimensional potential. Q=2a in the canonical RN5
source normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real
open AdS5CFT4.Moduli

def radiusSq(L H:ℝ):ℝ:=1/(4/H^2+12/L^2)
def dPotential(L Q r:ℝ):ℝ:=6+36*r^2/L^2+3*Q^2/(2*r^4)

theorem actual_potential_jet(L Q:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (potential L Q) (dPotential L Q r) r:=by
  unfold potential dPotential
  have A:=((hasDerivAt_id' r).const_mul 6).add
    (((hasDerivAt_id' r).fun_pow 3).const_mul 12 |>.div_const (L^2))
  have B:= (hasDerivAt_const r (Q^2)).div
    (((hasDerivAt_id' r).fun_pow 3).const_mul 2) (by positivity:2*r^3≠0)
  apply (A.sub B).congr_deriv
  field_simp [rp.ne'] <;>ring

theorem radiusSq_positive {L H:ℝ}(Lp:0<L)(Hp:0<H):0<radiusSq L H:=by
  unfold radiusSq;positivity

theorem attractor_actual {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (ext:a^2=3*H^4*(1+2*H^2/L^2)):
    potential L (2*a) H=0 ∧
    dPotential L (2*a) H=3*H^2*(2/radiusSq L H):=by
  have R:=radiusSq_positive Lp Hp
  unfold potential dPotential radiusSq
  rw [show (2*a)^2=4*a^2 by ring,ext]
  constructor
  · field_simp [Lp.ne',Hp.ne'] <;>ring
  · have S:0<4/H^2+12/L^2:=by positivity
    field_simp [Lp.ne',Hp.ne',S.ne'] <;>ring

theorem actual_attractor_iff {L H a:ℝ}(Lp:0<L)(Hp:0<H):
    potential L (2*a) H=0 ↔ a^2=3*H^4*(1+2*H^2/L^2):=by
  have E:potential L (2*a) H=(2/H^3)*(3*H^4*(1+2*H^2/L^2)-a^2):=by
    unfold potential
    field_simp [Lp.ne',Hp.ne'] <;>ring
  rw [E,mul_eq_zero]
  have N:2/H^3≠0:=by positivity
  simp only [N,false_or,sub_eq_zero]
  exact eq_comm

theorem original_extremal_AdS2 {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (ext:a^2=3*H^4*(1+2*H^2/L^2)):
    Charge.jetF L (Global.RN.mass L H a) a H=0 ∧
    Charge.jetFF L (Global.RN.mass L H a) a H=2/radiusSq L H:=by
  unfold Charge.jetF Charge.jetFF Global.RN.mass radiusSq
  rw [ext]
  constructor
  · field_simp [Lp.ne',Hp.ne'] <;>ring
  · field_simp [Lp.ne',Hp.ne',show 4/H^2+12/L^2≠0 by positivity] <;>ring

theorem actual_density_variation(L Q T H v v0 v1 D:ℝ)(Hp:0<H):
    HasDerivAt (fun e:ℝ=>density L Q T (H+e*v) (e*v0) (e*v1) D)
      (3*H^2*v*D+T^2*dPotential L Q H*v) 0:=by
  have R:HasDerivAt (fun e:ℝ=>H+e*v) v 0:=by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add H)
  have T0:HasDerivAt (fun e:ℝ=>e*v0) v0 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const v0
  have T1:HasDerivAt (fun e:ℝ=>e*v1) v1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const v1
  have P:= (actual_potential_jet L Q Hp).comp_of_eq (0:ℝ) R (by norm_num)
  have A:HasDerivAt (fun e:ℝ=>(H+e*v)^3*D) (3*H^2*v*D) 0:=by
    simpa using (R.fun_pow 3).mul_const D
  have B:=((R.const_mul 6).fun_mul ((T0.fun_pow 2).neg.add (T1.fun_pow 2)))
  have B0:HasDerivAt (fun e:ℝ=>6*(H+e*v)*(-(e*v0)^2+(e*v1)^2)) 0 0:=by
    simpa using B
  unfold density
  exact (A.add B0).add (P.const_mul (T^2)) |>.congr_deriv (by ring)

theorem actual_linear_JT {L H a T v v0 v1 D:ℝ}(Lp:0<L)(Hp:0<H)
    (ext:a^2=3*H^4*(1+2*H^2/L^2)):
    HasDerivAt (fun e:ℝ=>density L (2*a) T (H+e*v) (e*v0) (e*v1) D)
      ((3*H^2*v)*(D+T^2*2/radiusSq L H)) 0:=by
  apply (actual_density_variation L (2*a) T H v v0 v1 D Hp).congr_deriv
  rw [(attractor_actual Lp Hp ext).2]
  ring

theorem base_topological_attractor {L H a T D:ℝ}(Lp:0<L)(Hp:0<H)
    (ext:a^2=3*H^4*(1+2*H^2/L^2)):
    density L (2*a) T H 0 0 D=H^3*D:=by simp [density,(attractor_actual Lp Hp ext).1]

#print axioms actual_potential_jet
#print axioms attractor_actual
#print axioms original_extremal_AdS2
#print axioms actual_density_variation
#print axioms actual_linear_JT
end AdS5CFT4.Gauge.RNSphereJT
