import AdS5CFT4.Gauge.RNSphereJTAction
import AdS5CFT4.Moduli.GlobalRNGeometry
/-! Canonical original R+12/L²−F²/4 and pure spherical electric
Maxwell. True F² contraction, actual electric displacement and
fixed-charge (not fixed-potential) Legendre transform. CS source
vanishes for a single electric two-form. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Finset
open KerrHopf (wedge)
open scoped BigOperators

def two(E:ℝ)(i j:Ix):ℝ:=E*wedge 0 1 i j
def raised(E:ℝ)(i j:Ix):ℝ:=sign i*sign j*two E i j
def maxwellSquare(E:ℝ):ℝ:=∑i:Ix,∑j:Ix,two E i j*raised E i j
theorem actual_maxwell_square(E:ℝ):maxwellSquare E= -2*E^2:=by
  norm_num [maxwellSquare,two,raised,sign,wedge,Fin.sum_univ_succ] <;>ring

def coordinateElectric(T f:ℝ):ℝ:=f/T^2
def maxwellDensity(T R f:ℝ):ℝ:=-T^2*R^3*maxwellSquare (coordinateElectric T f)/4
def displacement(T R f:ℝ):ℝ:=R^3*f/T^2

theorem actual_maxwell_density {T:ℝ}(Tp:0<T)(R f:ℝ):
    maxwellDensity T R f=R^3*f^2/(2*T^2):=by
  rw [maxwellDensity,actual_maxwell_square]
  unfold coordinateElectric
  field_simp [Tp.ne'] <;>ring

theorem actual_displacement_jet {T:ℝ}(Tp:0<T)(R f:ℝ):
    HasDerivAt (maxwellDensity T R) (displacement T R f) f:=by
  have D:=(((hasDerivAt_id' f).fun_pow 2).const_mul (R^3)).div_const (2*T^2)
  have E:(fun y:ℝ=>R^3*y^2/(2*T^2))=maxwellDensity T R:=by funext y;rw [actual_maxwell_density Tp]
  rw [E] at D
  exact D.congr_deriv (by unfold displacement;field_simp [Tp.ne'];ring)

def coordinateRaisedDensity(T R f:ℝ)(i j:Ix):ℝ:=
  T^2*R^3*∑k:Ix,∑m:Ix,
    (if i=k then sign i/(scale T R i)^2 else 0)*
    (if j=m then sign j/(scale T R j)^2 else 0)*two f k m

theorem actual_density_rows {T R:ℝ}(Tp:0<T)(Rp:0<R)(f:ℝ):
    coordinateRaisedDensity T R f 0 1= -displacement T R f ∧
    coordinateRaisedDensity T R f 1 0=displacement T R f:=by
  constructor <;>norm_num [coordinateRaisedDensity,scale,sign,two,wedge,displacement,Fin.sum_univ_succ] <;>
    field_simp [Tp.ne'] <;>ring

theorem actual_charge_current_derivative {T R f:ℝ→ℝ}{q d:ℝ}
    (Tp:∀q,0<T q)(Rp:∀q,0<R q)
    (D:HasDerivAt (fun q=>displacement (T q) (R q) (f q)) d q):
    HasDerivAt (fun q=>coordinateRaisedDensity (T q) (R q) (f q) 0 1) (-d) q ∧
    HasDerivAt (fun q=>coordinateRaisedDensity (T q) (R q) (f q) 1 0) d q:=by
  constructor
  · apply D.neg.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun q=>(actual_density_rows (Tp q) (Rp q) (f q)).1)
  · apply D.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun q=>(actual_density_rows (Tp q) (Rp q) (f q)).2)

def routhian(T R f Q:ℝ):ℝ:=maxwellDensity T R f-Q*f

theorem actual_fixed_charge_routhian {T R:ℝ}(Tp:0<T)(Rp:0<R)(Q:ℝ):
    displacement T R (Q*T^2/R^3)=Q ∧
    routhian T R (Q*T^2/R^3) Q= -T^2*Q^2/(2*R^3):=by
  constructor
  · unfold displacement;field_simp [Tp.ne',Rp.ne']
  · unfold routhian
    rw [actual_maxwell_density Tp]
    field_simp [Tp.ne',Rp.ne'] <;>ring

theorem original_RN_charge {r:ℝ}(rp:0<r)(a:ℝ):
    r^3*AdS5CFT4.Moduli.Charge.fluxE a r=2*a:=by
  unfold AdS5CFT4.Moduli.Charge.fluxE
  field_simp [rp.ne']

def potential(L Q r:ℝ):ℝ:=6*r+12*r^3/L^2-Q^2/(2*r^3)
def density(L Q T r r0 r1 R2D:ℝ):ℝ:=r^3*R2D+6*r*(-r0^2+r1^2)+T^2*potential L Q r

theorem actual_fixed_Q_density(L Q A U Ut Ux Att Axx:ℝ):
    reducedEH L A U Ut Ux Att Axx+
      routhian (exp A) (exp U) (Q*(exp A)^2/(exp U)^3) Q=
      density L Q (exp A) (exp U) (exp U*Ut) (exp U*Ux) (2*(Att-Axx)):=by
  rw [(actual_fixed_charge_routhian (exp_pos A) (exp_pos U) Q).2]
  unfold reducedEH density potential
  ring

#print axioms actual_maxwell_square
#print axioms actual_displacement_jet
#print axioms actual_density_rows
#print axioms actual_charge_current_derivative
#print axioms actual_fixed_charge_routhian
#print axioms original_RN_charge
#print axioms actual_fixed_Q_density
end AdS5CFT4.Gauge.RNSphereJT
