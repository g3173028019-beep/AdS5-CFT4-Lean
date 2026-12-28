import AdS5CFT4.SUSY.SpinningMarginalRadialFrame
/-! Actual middle embedding stress polarization in the radial three-point frame.
Costa et al arXiv:1107.3554v3 (4.14)-(4.16), with the two external null
polarizations already transported to zero and infinity. Middle polarization
is temporarily unrestricted, to recover the rank-two harmonic completion. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open BigOperators Complex MeasureTheory

def stressPolarization(s:S)(u:Four):Ambient:=⟨0,2*dot (real4 s.val) u,u⟩

lemma dot_comm_four(x y:Four):dot x y=dot y x:=by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem actual_middle_transverse(s:S)(u:Four):
    metric (pCylinder s) (stressPolarization s u)=0:=by
  simp [metric,pCylinder,stressPolarization]

theorem actual_middle_norm(s:S)(u:Four):
    metric (stressPolarization s u) (stressPolarization s u)=dot u u:=by
  simp [metric,stressPolarization]

theorem actual_V2(s:S)(u:Four):
    V (pCylinder s) pInfinity pOrigin (stressPolarization s u)=dot (real4 s.val) u:=by
  simp [V,metric,pCylinder,pInfinity,pOrigin,stressPolarization]

theorem actual_H12(s:S)(z u:Four):
    H pOrigin (pCylinder s) (polarization z) (stressPolarization s u)=
      dot z u-2*pol z s.val*dot (real4 s.val) u:=by
  simp [H,metric,pOrigin,pCylinder,polarization,stressPolarization,pol]
  ring

theorem actual_H23(s:S)(w u:Four):
    H (pCylinder s) pInfinity (stressPolarization s u) (polarization w)=dot w u:=by
  simp [H,metric,pCylinder,pInfinity,polarization,stressPolarization,dot_comm_four u w]
  ring

def reflected(z:Four)(s:S):Four:=fun i=>z i-2*pol z s.val*real4 s.val i

lemma reflected_pair(z u:Four)(s:S):
    dot (reflected z s) u=dot z u-2*pol z s.val*dot (real4 s.val) u:=by
  unfold dot reflected
  simp_rw [sub_mul,mul_assoc]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]

lemma reflected_radial(z:Four)(s:S):dot (reflected z s) (real4 s.val)= -pol z s.val:=by
  rw [reflected_pair,real4_unit,show dot z (real4 s.val)=pol z s.val from rfl]
  ring

lemma reflected_trace(z:Four)(s:S):dot (reflected z s) (reflected z s)=dot z z:=by
  rw [reflected_pair,dot_comm_four z (reflected z s),reflected_pair,
    dot_comm_four (real4 s.val) z,dot_comm_four (real4 s.val) (reflected z s),reflected_radial]
  change dot z z-2*pol z s.val*pol z s.val-2*pol z s.val*(-pol z s.val)=dot z z
  ring

#print axioms actual_middle_transverse
#print axioms actual_V2
#print axioms actual_H12
#print axioms actual_H23
#print axioms reflected_trace
end AdS5CFT4.SUSY.SpinningMarginal
