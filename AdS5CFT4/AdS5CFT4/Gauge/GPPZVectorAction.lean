import AdS5CFT4.Moduli.RGGPPZTensorRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Actual broken-U(1)_R graviphoton in the SO(3) singlet GPPZ flow,
not the unbroken Coulomb branch vector. Physical input: Bianchi,
DeWolfe, Freedman and Pilch hep-th/0009156v3 (124),(128),(129):
the gauged hypermultiplet sigma polar metric and Maxwell coefficient.
We use mostly-plus Lorentz signature; g=2/L, χ=φcanonical/√3.
The Stueckelberg mass follows from this independent action. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZVector
open Real Finset AdS5CFT4.Moduli.RGWall.GPPZ
open scoped BigOperators

def gauge(L:ℝ):ℝ:=2/L
def mass(L u:ℝ):ℝ:=gauge L^2*sinh (phi L u/sqrt 3)^2/4

theorem actual_higgs_mass {L u:ℝ}(lp:0<L)(up:0<u):
    mass L u= -2*DD L u ∧ 0<mass L u:=by
  rw [mass,(actual_cosh_sinh lp up).2]
  constructor
  · unfold gauge DD;field_simp [lp.ne',(gap_pos lp up).ne'] <;>ring
  · unfold gauge
    apply div_pos _ (by norm_num)
    exact mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity [z_pos L u,gap_pos lp up]))

def covPhase(g:ℝ)(dβ B:Fin 5→ℝ):Fin 5→ℝ:=fun i=>dβ i-g*B i
def gaugedAngularAction(χ g:ℝ)(metric:Fin 5→ℝ)(dβ B:Fin 5→ℝ):ℝ:=
    -3/8*sinh χ^2*∑i,metric i*(covPhase g dβ B i)^2

theorem actual_phase_gauge_invariant(g:ℝ)(dβ B dα:Fin 5→ℝ):
    covPhase g (fun i=>dβ i+g*dα i) (fun i=>B i+dα i)=covPhase g dβ B:=by
  funext i;unfold covPhase;ring

theorem exact_unitary_action(L u:ℝ)(metric B:Fin 5→ℝ):
    gaugedAngularAction (phi L u/sqrt 3) (gauge L) metric 0 B=
      -3/2*mass L u*∑i,metric i*(B i)^2:=by
  unfold gaugedAngularAction mass covPhase
  simp only [Pi.zero_apply,zero_sub,neg_sq,mul_pow]
  simp_rw [show ∀i:Fin 5,metric i*(gauge L^2*B i^2)=gauge L^2*(metric i*B i^2) by intro i;ring,←Finset.mul_sum]
  ring

/-- Actual signed frame inverse and selected spatial polarization of the
original five-dimensional two-derivative Maxwell field. Coordinate
labels t=0,y=1,radial=4. All field-strength components are retained. -/
def invDiag(A:ℝ)(i:Fin 5):ℝ:=if i=4 then 1 else if i=0 then -exp (-2*A) else exp (-2*A)
def Bfield(v:ℝ)(i:Fin 5):ℝ:=if i=1 then v else 0
def jet(vt vr:ℝ)(i j:Fin 5):ℝ:=if j=1 then if i=0 then vt else if i=4 then vr else 0 else 0
def field(vt vr:ℝ)(i j:Fin 5):ℝ:=jet vt vr i j-jet vt vr j i
def fieldSquare(A vt vr:ℝ):ℝ:=∑i:Fin 5,∑j:Fin 5,invDiag A i*invDiag A j*(field vt vr i j)^2
def vectorSquare(A v:ℝ):ℝ:=∑i:Fin 5,invDiag A i*(Bfield v i)^2

theorem actual_contractions(A v vt vr:ℝ):
    fieldSquare A vt vr=2*exp (-2*A)*vr^2-2*exp (-4*A)*vt^2 ∧
    vectorSquare A v=exp (-2*A)*v^2:=by
  unfold fieldSquare vectorSquare field jet Bfield invDiag
  simp [Fin.sum_univ_succ]
  have E:exp (-(2*A))*exp (-(2*A))=exp (-(4*A)):=by rw [←exp_add];congr 1;ring
  linear_combination -2*vt^2*E

def radialDensity(A M v vt vr:ℝ):ℝ:=exp (4*A)*(-3/4*fieldSquare A vt vr-3/2*M*vectorSquare A v)

theorem original_radial_density(A M v vt vr:ℝ):
    radialDensity A M v vt vr=3/2*(vt^2-exp (2*A)*vr^2-exp (2*A)*M*v^2):=by
  rw [radialDensity,(actual_contractions A v vt vr).1,(actual_contractions A v vt vr).2]
  have E:exp (4*A)*exp (-2*A)=exp (2*A):=by rw [←exp_add];congr 1;ring
  have F:exp (4*A)*exp (-4*A)=1:=by rw [←exp_add,show 4*A+(-4*A)=0 by ring,exp_zero]
  linear_combination (-3/2*(vr^2+M*v^2))*E+(3/2*vt^2)*F

theorem actual_variations(A M v vt vr:ℝ):
    HasDerivAt (fun p=>radialDensity A M v vt p) (-3*exp (2*A)*vr) vr ∧
    HasDerivAt (fun p=>radialDensity A M v p vr) (3*vt) vt ∧
    HasDerivAt (fun p=>radialDensity A M p vt vr) (-3*exp (2*A)*M*v) v:=by
  simp_rw [original_radial_density]
  refine ⟨?_,?_,?_⟩
  · convert (((((hasDerivAt_id' vr).pow 2).const_mul (exp (2*A))).const_sub (vt^2)).sub_const (exp (2*A)*M*v^2)).const_mul (3/2) using 1
    ring
  · convert (((((hasDerivAt_id' vt).pow 2).sub_const (exp (2*A)*vr^2)).sub_const (exp (2*A)*M*v^2))).const_mul (3/2) using 1
    ring
  · convert ((((hasDerivAt_id' v).pow 2).const_mul (exp (2*A)*M)).const_sub (vt^2-exp (2*A)*vr^2)).const_mul (3/2) using 1
    ring
#print axioms actual_higgs_mass
#print axioms exact_unitary_action
#print axioms actual_contractions
#print axioms actual_variations
end AdS5CFT4.Gauge.GPPZVector
