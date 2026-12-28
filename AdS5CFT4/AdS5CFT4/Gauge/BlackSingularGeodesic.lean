import AdS5CFT4.Moduli.D3GlobalRicci
/-! Actual nonradial exterior/interior EF null first integrals.
No Schwarzschild-time singularity at a horizon. The affine curve
travels in the chosen great-circle quaternion direction x0 and is
constant on internal S5. Units L=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real Filter
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped BigOperators
def tangent(a b c:ℝ):Ix→ℝ
  | v=>a
  | r=>b
  | x i=>if i=0 then c else 0
def pair(u f a b c:ℝ):ℝ:=
  sum5 (fun i=>sum5 (fun j=>metric 1 u f i j*tangent a b c i*tangent a b c j))
def nullRow(u f a b c:ℝ):ℝ:= -f*a^2+2*a*b+u^2*c^2
def energy(f a b:ℝ):ℝ:=f*a-b
def angMom(u c:ℝ):ℝ:=u^2*c
theorem actual_null_pair(u f a b c:ℝ):pair u f a b c=nullRow u f a b c:=by
  unfold pair nullRow
  simp [sum5,metric,tangent,Fin.sum_univ_three]
  ring
theorem actual_killing_momenta(u f a b c:ℝ):
    HasDerivAt (fun a=>pair u f a b c/2) (-energy f a b) a ∧
    HasDerivAt (fun c=>pair u f a b c/2) (angMom u c) c:=by
  simp_rw [actual_null_pair]
  unfold nullRow energy angMom
  constructor
  · have A:=(((hasDerivAt_pow 2 a).const_mul (-f)).add ((hasDerivAt_id' a).mul_const (2*b))).add_const (u^2*c^2)
    convert A.div_const 2 using 1
    all_goals first | (ext z;simp only [Pi.add_apply];ring) | (norm_num <;>ring)
  · have A:=((hasDerivAt_pow 2 c).const_mul (u^2)).const_add (-f*a^2+2*a*b)
    convert A.div_const 2 using 1
    all_goals first | (ext z;simp only [Pi.add_apply];ring) | (norm_num <;>ring)

theorem null_radial_first_integral {u f a b c E J:ℝ}(hu:0<u)
    (hN:nullRow u f a b c=0)(hE:energy f a b=E)(hJ:angMom u c=J):
    b^2=E^2-f*J^2/u^2:=by
  rw [←hE,←hJ];unfold energy angMom
  field_simp [hu.ne']
  unfold nullRow at hN
  linear_combination f*hN

def pol(μ E J u:ℝ):ℝ:=μ*J^2-J^2*u^2+(E^2-J^2)*u^4
def inward(μ E J u:ℝ):ℝ:= -sqrt (pol μ E J u)/u^2
def advRate(μ E J u:ℝ):ℝ:=(E+inward μ E J u)/(F 1 μ u)
def angleRate(J u:ℝ):ℝ:=J/u^2
theorem actual_polynomial {μ E J u:ℝ}(hu:0<u):
    pol μ E J u=u^4*(E^2-F 1 μ u*J^2/u^2):=by
  unfold pol F
  field_simp [hu.ne']
  ring
theorem actual_inward_integrals {μ E J u:ℝ}(hu:0<u)(hP:0<pol μ E J u)(hn:F 1 μ u≠0):
    energy (F 1 μ u) (advRate μ E J u) (inward μ E J u)=E ∧
    angMom u (angleRate J u)=J ∧
    nullRow u (F 1 μ u) (advRate μ E J u) (inward μ E J u) (angleRate J u)=0:=by
  have B:inward μ E J u^2=E^2-F 1 μ u*J^2/u^2:=by
    unfold inward
    rw [div_pow,neg_sq,sq_sqrt hP.le,actual_polynomial hu]
    field_simp [hu.ne'] <;>ring
  refine ⟨?_,?_,?_⟩
  · unfold energy advRate
    field_simp [hn] <;>ring
  · unfold angMom angleRate;field_simp [hu.ne']
  · unfold nullRow advRate angleRate
    field_simp [hu.ne',hn]
    field_simp [hu.ne'] at B
    linear_combination B

/-- True pointwise derivative consequences of the original three
conserved quantities along a differentiable null path; nonzero
radial rate avoids a turning-point division. dE,dJ,dN are exactly
the derivatives by the ordinary product rule. -/
theorem actual_acceleration_rows {u f df a b c av ar ac:ℝ}(hu:0<u)(hb:b≠0)
    (dE:df*b*a+f*av-ar=0)(dJ:2*u*b*c+u^2*ac=0)
    (dN:-df*b*a^2-2*f*a*av+2*av*b+2*a*ar+2*u*b*c^2+2*u^2*c*ac=0):
    av+df*a^2/2-u*c^2=0 ∧
    ar+f*df*a^2/2-df*a*b-f*u*c^2=0 ∧
    ac+2*b*c/u=0:=by
  have W:b*(2*(av+df*a^2/2-u*c^2))=0:=by
    linear_combination dN+2*a*dE-2*c*dJ
  have V:av+df*a^2/2-u*c^2=0:=by
    have H:2*(av+df*a^2/2-u*c^2)=0:=(mul_eq_zero.mp W).resolve_left hb
    linarith
  refine ⟨V,?_,?_⟩
  · linear_combination f*V-dE
  · have P:u*(u*ac+2*b*c)=0:=by linear_combination dJ
    have Q:=(mul_eq_zero.mp P).resolve_left hu.ne'
    field_simp [hu.ne']
    linear_combination Q
#print axioms actual_null_pair
#print axioms actual_killing_momenta
#print axioms actual_inward_integrals
#print axioms actual_acceleration_rows
end AdS5CFT4.Gauge.BlackSingular
