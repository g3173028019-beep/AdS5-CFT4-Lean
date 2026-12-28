import AdS5CFT4.Moduli.ThermalGiantMotion
import AdS5CFT4.Moduli.GlobalBlackNullCircles
/-! Static exterior sphere giants do not exist, but the
selected fixed internal minimum can carry boundary spatial
angular momentum. Construct the true timelike D3 clock
and its circular EL in coordinate time, not the affine
velocities of the corresponding ten-dimensional null ray. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalGiant
open Real Set Filter
open scoped Topology
open GlobalBlackNull
open AdS5CFT4.Protected.D3

def omega(μ κ y:ℝ):ℝ:=sqrt κ*lapse μ y/(y*sqrt (potential μ κ y))
def circClock(μ κ y:ℝ):ℝ:=clockA μ y 0 (omega μ κ y) 0

theorem circle_clock{μ κ y:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y):
    circClock μ κ y=(lapse μ y)^2/potential μ κ y:=by
  have P:=potential_pos kp yp Fp
  unfold circClock clockA omega
  simp only [zero_pow (by decide:2≠0),zero_div,sub_zero,div_pow,mul_pow,sq_sqrt kp,sq_sqrt P.le]
  field_simp [yp.ne',P.ne']
  unfold potential
  field_simp [yp.ne'] <;>ring

theorem circle_clock_pos{μ κ y:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y):0<circClock μ κ y:=by
  rw [circle_clock kp yp Fp]
  exact div_pos (sq_pos_of_pos Fp) (potential_pos kp yp Fp)

theorem circle_clock_sqrt{μ κ y:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y):
    sqrt (circClock μ κ y)=lapse μ y/sqrt (potential μ κ y):=by
  rw [circle_clock kp yp Fp,sqrt_div (sq_nonneg _),sqrt_sq Fp.le]

theorem actual_giant_circle_vel{μ κ y p:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y)(pp:0<p):
    omega μ κ y=circlePhi κ p y/circleT μ κ p y:=by
  unfold omega circlePhi circleT circleEnergy
  field_simp [pp.ne',yp.ne',Fp.ne',(sqrt_pos.mpr (potential_pos kp yp Fp)).ne'] <;>ring

theorem actual_circle_charges{μ κ y p:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y)(pp:0<p)(p1:p<1):
    momPhi μ y p 0 (omega μ κ y) 0 p=p*sqrt κ ∧
    extEnergy μ y p 0 (omega μ κ y) 0 p=p*sqrt (potential μ κ y) ∧
    momY μ y p 0 (omega μ κ y) 0 p=0:=by
  have A:=circle_clock_pos kp yp Fp
  have H:=circle_clock_sqrt kp yp Fp
  have E:sphereH p p=p:=(sphere_bound pp p1 pp.le).2.mpr rfl
  have P:=sqrt_pos.mpr (potential_pos kp yp Fp)
  constructor
  · unfold momPhi
    change sphereH p p*y*omega μ κ y/sqrt (circClock μ κ y)=_
    rw [E,H]
    unfold omega
    field_simp [yp.ne',Fp.ne',P.ne'] <;>ring
  constructor
  · rw [actual_ext_energy A yp Fp,E]
    change p*lapse μ y/sqrt (circClock μ κ y)=_
    rw [H]
    field_simp [Fp.ne',P.ne'] <;>ring
  · simp [momY]

theorem actual_circle_force_jet{μ κ y p:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y)(pp:0<p)(p1:p<1):
    HasDerivAt (fun u=>extLag μ u p 0 (omega μ κ y) 0 p)
      (-p*potentialD μ κ y/(2*sqrt (circClock μ κ y)*(1+κ/y))) y:=by
  have A:=circle_clock_pos kp yp Fp
  have E:sphereH p p=p:=(sphere_bound pp p1 pp.le).2.mpr rfl
  let w:=omega μ κ y
  have F:HasDerivAt (fun u=>lapse μ u-u*w^2) (lapseD μ y-w^2) y:=by
    convert (lapse_jet μ yp.ne').sub ((hasDerivAt_id' y).mul_const (w^2)) using 1 <;>ring
  have Ap:0<lapse μ y-y*w^2:=by simpa [circClock,clockA,w] using A
  have D:=((F.sqrt Ap.ne').mul_const (-p))
  have V:lapseD μ y-w^2=potentialD μ κ y/(1+κ/y):=by
    rw [potentialD_expanded μ κ yp]
    dsimp [w,omega]
    rw [div_pow,mul_pow,mul_pow,sq_sqrt kp,sq_sqrt (potential_pos kp yp Fp).le]
    unfold potential
    field_simp [yp.ne',Fp.ne',show 1+κ/y≠0 by positivity] <;>ring
  unfold extLag fixedR
  rw [E]
  simp only [clockA,zero_pow (by decide:2≠0),zero_div,sub_zero]
  convert D using 1
  · funext u;ring
  · rw [V]
    rw [show lapse μ y-y*w^2=circClock μ κ y by simp [circClock,clockA,w]]
    field_simp [(sqrt_pos.mpr A).ne',show 1+κ/y≠0 by positivity] <;>ring

theorem actual_circle_radial_stationary{μ κ y p:ℝ}(kp:0 ≤ κ)(yp:0<y)(Fp:0<lapse μ y)(pp:0<p)(p1:p<1):
    HasDerivAt (fun u=>extLag μ u p 0 (omega μ κ y) 0 p) 0 y ↔ critPoly μ κ y=0:=by
  have D:=actual_circle_force_jet kp yp Fp pp p1
  have B:0<2*sqrt (circClock μ κ y)*(1+κ/y):=by positivity [circle_clock_pos kp yp Fp]
  constructor
  · intro E
    have H:=D.unique E
    have H0: -p*potentialD μ κ y=0:=(div_eq_zero_iff.mp H).resolve_right B.ne'
    have K:potentialD μ κ y=0:=(mul_eq_zero.mp H0).resolve_left (neg_ne_zero.mpr pp.ne')
    unfold potentialD at K
    exact (div_eq_zero_iff.mp K).resolve_right (pow_ne_zero 3 yp.ne')
  · intro H
    simp [potentialD,H] at D
    exact D

/-- Reuse the already checked exterior discriminant. Both
selected expanded giant configurations have the actual
original radial stationary condition with the independent
correct fixed-charge angular velocities; the normalized
potential curvatures have opposite signs. -/
theorem actual_giant_two_circles{μ κ p:ℝ}(mp:0 < μ)(K:μ<κ)(pp:0<p)(p1:p<1)
    (discr:(κ-μ)^3>27*μ^2*κ^2):
    ∃u v:ℝ,2*μ<u ∧ u<v ∧
      (∀z∈({u,v}:Set ℝ),0<circClock μ κ z ∧
        momPhi μ z p 0 (omega μ κ z) 0 p=p*sqrt κ ∧
        extEnergy μ z p 0 (omega μ κ z) 0 p=p*sqrt (potential μ κ z) ∧
        HasDerivAt (fun w=>extLag μ w p 0 (omega μ κ z) 0 p) 0 z) ∧
      (∃C₁<0,HasDerivAt (potentialD μ κ) C₁ u) ∧
      (∃C₂>0,HasDerivAt (potentialD μ κ) C₂ v):=by
  obtain ⟨u,v,up,uc,cv,U,V,UE,VE,Uh,Vh,C1,C2,_⟩:=two_critical_points mp K discr
  have kp:0 ≤ κ:=(mp.trans K).le
  have vp:0<v:=(middle_pos K).trans cv
  have E(z:ℝ)(zp:0<z)(Fp:0<lapse μ z)(Z:critPoly μ κ z=0):
      0<circClock μ κ z ∧ momPhi μ z p 0 (omega μ κ z) 0 p=p*sqrt κ ∧
        extEnergy μ z p 0 (omega μ κ z) 0 p=p*sqrt (potential μ κ z) ∧
        HasDerivAt (fun w=>extLag μ w p 0 (omega μ κ z) 0 p) 0 z:=by
    obtain ⟨P,H,_⟩:=actual_circle_charges kp zp Fp pp p1
    exact ⟨circle_clock_pos kp zp Fp,P,H,(actual_circle_radial_stationary kp zp Fp pp p1).mpr Z⟩
  refine ⟨u,v,UE,uc.trans cv,?_,⟨_,div_neg_of_neg_of_pos C1 (pow_pos up _),curvature_at_critical μ κ up U⟩,
    ⟨_,div_pos C2 (pow_pos vp _),curvature_at_critical μ κ vp V⟩⟩
  intro z hz
  simp at hz
  rcases hz with hz|hz
  · rw [hz];exact E u up Uh U
  · rw [hz];exact E v vp Vh V

#print axioms actual_giant_circle_vel
#print axioms actual_circle_radial_stationary
#print axioms actual_giant_two_circles
end AdS5CFT4.Moduli.ThermalGiant
