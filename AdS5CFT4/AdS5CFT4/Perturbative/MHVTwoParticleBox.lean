import AdS5CFT4.Perturbative.MHVTwoParticleKinematics
import Mathlib.Tactic.FieldSimp
/-! # Actual selected two-particle unitarity cut of the planar MHV box.
Four-point Parke–Taylor tree superamplitude and on-shell superstate
sewing are the physical inputs. The complete selected Grassmann
coefficient is already evaluated on actual δ8 exterior products.
Derive the scalar-box numerator −s t times the tree from actual
conserved spinors: not assuming a box coefficient from the literature.
All overall i factors stripped. No D-dimensional cut completion,
loop integration, or rational-term uniqueness is claimed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVCut

def PTden (a b c d : W) : ℂ := angle a b*angle b c*angle c d*angle d a

def tree (K : Kin) : ℂ :=
  (ag K 0 2)^4/PTden (K.u 0) (K.u 1) (K.u 2) (K.u 3)

def cut (K : Kin) : ℂ :=
  coefficient (K.u 0) (K.u 1) (K.u 2) (K.u 3) (K.u 4) (K.u 5)/
    (PTden (K.u 0) (K.u 1) (-K.u 5) (-K.u 4)*
     PTden (K.u 4) (K.u 5) (K.u 2) (K.u 3))

theorem left_denominator (K : Kin) :
    PTden (K.u 0) (K.u 1) (-K.u 5) (-K.u 4)=
    -(ag K 0 1*ag K 1 5*ag K 4 5*ag K 4 0) := by
  simp [PTden,angle,ag,Pi.neg_apply];ring
theorem right_denominator (K : Kin) :
    PTden (K.u 4) (K.u 5) (K.u 2) (K.u 3)=
    ag K 4 5*ag K 5 2*ag K 2 3*ag K 3 4 := rfl

theorem combined_relation (K : Kin) :
    (ag K 4 5)^2*sq K 4 0*sq K 3 4*ag K 3 0=
      -(ag K 1 5*ag K 5 2*ag K 2 3*sq K 1 2*sq K 2 3) := by
  have F:sq K 1 0= -sq K 0 1 := angle_swap _ _
  calc
    _=(ag K 4 5*sq K 4 0)*(ag K 4 5*sq K 3 4)*ag K 3 0 := by ring
    _=(ag K 1 5*(-sq K 0 1))*(-(ag K 5 2*sq K 2 3))*ag K 3 0 := by
      rw [leftRelation,rightRelation,F]
    _=(ag K 1 5*ag K 5 2*sq K 2 3)*(ag K 3 0*sq K 0 1) := by ring
    _=_ := by rw [externalRelation];ring

structure Regular (K : Kin) : Prop where
  a01 : ag K 0 1≠0
  a12 : ag K 1 2≠0
  a23 : ag K 2 3≠0
  a30 : ag K 3 0≠0
  a15 : ag K 1 5≠0
  a45 : ag K 4 5≠0
  a40 : ag K 4 0≠0
  a52 : ag K 5 2≠0
  a34 : ag K 3 4≠0

theorem actual_cut_numerator (K : Kin) (R : Regular K) :
    cut K*d1 K*d2 K= -s K*t K*tree K := by
  unfold cut tree
  rw [actual_state_sum,left_denominator,right_denominator,
    actual_d1,actual_d2,actual_s,actual_t]
  change ((ag K 4 5)^4*(ag K 0 2)^4)/
    (-(ag K 0 1*ag K 1 5*ag K 4 5*ag K 4 0)*
      (ag K 4 5*ag K 5 2*ag K 2 3*ag K 3 4))*
    (-(ag K 4 0)*sq K 4 0)*(ag K 3 4*sq K 3 4)=
    -(ag K 2 3*sq K 2 3)*(ag K 1 2*sq K 1 2)*
      ((ag K 0 2)^4/(ag K 0 1*ag K 1 2*ag K 2 3*ag K 3 0))
  field_simp [R.a01,R.a12,R.a23,R.a30,R.a15,R.a45,R.a40,R.a52,R.a34]
  linear_combination (ag K 0 2)^4*combined_relation K

theorem actual_scalar_box_cut (K : Kin) (R : Regular K)
    (h1 : d1 K≠0) (h2 : d2 K≠0) :
    cut K= -(s K*t K)*tree K/(d1 K*d2 K) := by
  apply (eq_div_iff (mul_ne_zero h1 h2)).2
  rw [←mul_assoc]
  simpa only [neg_mul] using actual_cut_numerator K R

end AdS5CFT4.Perturbative.MHVCut
#print axioms AdS5CFT4.Perturbative.MHVCut.actual_cut_numerator
#print axioms AdS5CFT4.Perturbative.MHVCut.actual_scalar_box_cut
