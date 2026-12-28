import AdS5CFT4.Perturbative.MHVTwoParticleBox
/-! Extract the spinor-independent one-loop cut multiplier before
selecting external helicities. This is measured by the actual
two-tree δ8 state sum and the Parke–Taylor factors, not obtained by
dividing by a potentially vanishing selected gluon component. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVCut

def ptL (K : Kin) : ℂ :=
  PTden (K.u 0) (K.u 1) (-K.u 5) (-K.u 4)
def ptR (K : Kin) : ℂ :=
  PTden (K.u 4) (K.u 5) (K.u 2) (K.u 3)
def ptE (K : Kin) : ℂ :=
  PTden (K.u 0) (K.u 1) (K.u 2) (K.u 3)
theorem ptL_ne (K : Kin) (R : Regular K) : ptL K≠0 := by
  unfold ptL
  rw [left_denominator]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero R.a01 R.a15) R.a45) R.a40)
theorem ptR_ne (K : Kin) (R : Regular K) : ptR K≠0 := by
  unfold ptR
  rw [right_denominator]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero R.a45 R.a52) R.a23) R.a34
theorem ptE_ne (K : Kin) (R : Regular K) : ptE K≠0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero R.a01 R.a12) R.a23) R.a30

def loopCutRatio (K : Kin) : ℂ := (ag K 4 5)^4*ptE K/(ptL K*ptR K)

theorem literal_component (K : Kin) (R : Regular K) :
    cut K=tree K*loopCutRatio K:=by
  unfold cut tree loopCutRatio ptE ptL ptR
  rw [actual_state_sum]
  have E:PTden (K.u 0) (K.u 1) (K.u 2) (K.u 3)≠0:=ptE_ne K R
  field_simp [E,show PTden (K.u 0) (K.u 1) (-K.u 5) (-K.u 4)≠0 from ptL_ne K R,
    show PTden (K.u 4) (K.u 5) (K.u 2) (K.u 3)≠0 from ptR_ne K R]
  unfold ag
  ring

theorem actual_ratio_numerator (K : Kin) (R : Regular K) :
    loopCutRatio K*d1 K*d2 K= -s K*t K := by
  unfold loopCutRatio ptE ptL ptR
  rw [left_denominator,right_denominator,actual_d1,actual_d2,actual_s,actual_t]
  change ((ag K 4 5)^4*(ag K 0 1*ag K 1 2*ag K 2 3*ag K 3 0))/
    (-(ag K 0 1*ag K 1 5*ag K 4 5*ag K 4 0)*
      (ag K 4 5*ag K 5 2*ag K 2 3*ag K 3 4))*
    (-(ag K 4 0)*sq K 4 0)*(ag K 3 4*sq K 3 4)=
    -(ag K 2 3*sq K 2 3)*(ag K 1 2*sq K 1 2)
  field_simp [R.a01,R.a12,R.a23,R.a30,R.a15,R.a45,R.a40,R.a52,R.a34]
  linear_combination combined_relation K

theorem actual_ratio (K : Kin) (R : Regular K) (h1 : d1 K≠0) (h2 : d2 K≠0) :
    loopCutRatio K= -s K*t K/(d1 K*d2 K) := by
  apply (eq_div_iff (mul_ne_zero h1 h2)).2
  rw [←mul_assoc]
  exact actual_ratio_numerator K R

end AdS5CFT4.Perturbative.MHVCut
#print axioms AdS5CFT4.Perturbative.MHVCut.actual_ratio_numerator
#print axioms AdS5CFT4.Perturbative.MHVCut.literal_component
