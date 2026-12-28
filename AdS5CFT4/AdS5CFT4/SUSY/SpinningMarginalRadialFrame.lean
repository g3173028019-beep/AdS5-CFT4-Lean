import AdS5CFT4.SUSY.SpinningMarginalOdd
/-! Literal conformal embedding structures for two symmetric traceless
spinning primaries with a dimension-four marginal scalar insertion.
Use Costa-Penedones-Poland-Rychkov arXiv:1107.3554v3 (4.14)-(4.18):
V1=V1,23, V3=V3,12. The radial bra is already reflected to the
Poincare point at infinity. Consequently V3=-w·n, not +w·n.
All pair invariants Pij=-2Pi·Pj are exactly one in this frame. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators Complex Metric

structure Ambient where
  plus:ℂ
  minus:ℂ
  vec:Four

def metric(P Q:Ambient):ℂ:=dot P.vec Q.vec-(P.plus*Q.minus+P.minus*Q.plus)/2

def pOrigin:Ambient:=⟨1,0,0⟩
def pInfinity:Ambient:=⟨0,1,0⟩
def pCylinder(s:S):Ambient:=⟨1,1,real4 s.val⟩
def polarization(z:Four):Ambient:=⟨0,0,z⟩

def pairInvariant(P Q:Ambient):ℂ:=-2*metric P Q

def H(P Q Z W:Ambient):ℂ:=
  -2*(metric Z W*metric P Q-metric Z Q*metric W P)

def V(P Q R Z:Ambient):ℂ:=
  (metric Z Q*metric P R-metric Z R*metric P Q)/metric Q R

lemma real4_unit(s:S):dot (real4 s.val) (real4 s.val)=1:=by
  have N:‖s.val‖=1:=mem_sphere_zero_iff_norm.mp s.property
  have E:‖s.val‖^2=1:=by rw [N,one_pow]
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq] at E
  unfold dot real4
  simp [Fin.sum_univ_succ,←Complex.ofReal_mul,←Complex.ofReal_add]
  rw [Complex.normSq_apply,Complex.normSq_apply] at E
  norm_cast
  linear_combination E

@[simp] lemma dot_zero_left(z:Four):dot 0 z=0:=by simp [dot]
@[simp] lemma dot_zero_right(z:Four):dot z 0=0:=by simp [dot]

theorem actual_null_frame(s:S)(z w:Four)(hz:dot z z=0)(hw:dot w w=0):
    metric pOrigin pOrigin=0 ∧ metric pInfinity pInfinity=0 ∧
    metric (pCylinder s) (pCylinder s)=0 ∧
    metric (polarization z) (polarization z)=0 ∧
    metric (polarization w) (polarization w)=0 ∧
    metric pOrigin (polarization z)=0 ∧ metric pInfinity (polarization w)=0:=by
  norm_num [metric,pOrigin,pInfinity,pCylinder,polarization,real4_unit s,hz,hw]

theorem actual_pair_invariants(s:S):
    pairInvariant pOrigin (pCylinder s)=1 ∧ pairInvariant pOrigin pInfinity=1 ∧
    pairInvariant (pCylinder s) pInfinity=1:=by
  norm_num [pairInvariant,metric,pOrigin,pCylinder,pInfinity,dot]

theorem actual_H13(z w:Four):
    H pOrigin pInfinity (polarization z) (polarization w)=dot z w:=by
  simp [H,metric,pOrigin,pInfinity,polarization,dot]
  ring

theorem actual_V1(z:Four)(s:S):
    V pOrigin (pCylinder s) pInfinity (polarization z)=pol z s.val:=by
  simp [V,metric,pOrigin,pCylinder,pInfinity,polarization,pol,dot]

theorem actual_V3(w:Four)(s:S):
    V pInfinity pOrigin (pCylinder s) (polarization w)= -pol w s.val:=by
  simp [V,metric,pOrigin,pCylinder,pInfinity,polarization,pol,dot]
  ring

def structureTerm(l m j:ℕ)(z w:Four)(s:S):ℂ:=
  H pOrigin pInfinity (polarization z) (polarization w)^j*
    V pOrigin (pCylinder s) pInfinity (polarization z)^(l-j)*
    V pInfinity pOrigin (pCylinder s) (polarization w)^(m-j)

theorem actual_structure(l m j:ℕ)(z w:Four)(s:S):
    structureTerm l m j z w s=(dot z w)^j*pol z s.val^(l-j)*(-pol w s.val)^(m-j):=by
  unfold structureTerm
  rw [actual_H13,actual_V1,actual_V3]

#print axioms actual_null_frame
#print axioms actual_structure
end AdS5CFT4.SUSY.SpinningMarginal
