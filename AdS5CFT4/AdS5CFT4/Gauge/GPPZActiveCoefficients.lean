import AdS5CFT4.Moduli.RGGPPZFlow
/-! Selected active scalar/metric sector of the GPPZ mass-deformed
wall. Canonical scalar φ=2φ_original, U=4W and V=4V_original.
The gauge-invariant linearized Einstein constraints and scalar
equation are the physical input of Berg–Haack–Mück,
hep-th/0310129, sec.3–4, Eqs. (3.8–3.10), (4.2),(4.5),(4.8).
Here we independently calculate the background coefficients from the
actual scalar potential and wall, including the full Hessian. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZActive
open Real
open AdS5CFT4.Moduli.RGWall.GPPZ
def U3(L x:ℝ):ℝ:=U1 L x/3
def V2(L x:ℝ):ℝ:=U2 L x^2+U1 L x*U3 L x-(2/3)*(U1 L x^2+U L x*U2 L x)
def beta(L u:ℝ):ℝ:=Z L u/sqrt 3

theorem U2_jet {L:ℝ}(hl:0<L)(x:ℝ):HasDerivAt (U2 L) (U3 L x) x:=by
  have s:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=by norm_num
  unfold U2 U3 U1
  apply ((((hasDerivAt_id x).div_const (sqrt 3)).cosh).const_mul (-1/L)).congr_deriv
  simp only [id_eq]
  field_simp [hl.ne',s.ne'] <;>linear_combination sinh (x/sqrt 3)*sq
theorem V1_jet {L:ℝ}(hl:0<L)(x:ℝ):HasDerivAt (V1 L) (V2 L x) x:=by
  unfold V1 V2
  apply (((U1_jet hl x).mul (U2_jet hl x)).sub
    (((U_jet hl x).mul (U1_jet hl x)).const_mul (2/3))).congr_deriv
  ring

theorem beta_jet(L u:ℝ):HasDerivAt (beta L) (-beta L u/L) u:=by
  unfold beta
  apply ((z_jet L u).div_const (sqrt 3)).congr_deriv
  ring

theorem actual_U {L u:ℝ}(hl:0<L)(hu:0<u):
    U L (phi L u)= -6/(L*gap L u) ∧
    U1 L (phi L u)= -2*sqrt 3*Z L u/(L*gap L u) ∧
    U2 L (phi L u)= -(1+Z L u^2)/(L*gap L u):=by
  unfold U U1 U2
  rw [(actual_cosh_sinh hl hu).1,(actual_cosh_sinh hl hu).2]
  refine ⟨?_,by ring,by ring⟩
  field_simp [hl.ne',(gap_pos hl hu).ne']
  unfold gap
  ring

theorem actual_beta {L u:ℝ}(hl:0<L)(hu:0<u):
    U L (phi L u)≠0 ∧ U1 L (phi L u)=U L (phi L u)*beta L u:=by
  obtain ⟨a,b,_⟩:=actual_U hl hu
  have s:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=by norm_num
  rw [a,b]
  constructor
  · exact div_ne_zero (by norm_num) (mul_ne_zero hl.ne' (gap_pos hl hu).ne')
  · unfold beta
    field_simp [hl.ne',(gap_pos hl hu).ne',s.ne'] <;>linear_combination -2*Z L u*sq

/-- Exact coefficient of the Hamiltonian constraint after solving
the longitudinal momentum constraint. -/
theorem actual_constraint_coefficient {L u:ℝ}(hl:0<L)(hu:0<u):
    -V1 L (phi L u)+2*V L (phi L u)*beta L u =
      U1 L (phi L u)/L:=by
  have ⟨a,b,c⟩:=actual_U hl hu
  have s:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=by norm_num
  unfold V1 V beta
  rw [a,b,c]
  field_simp [hl.ne',(gap_pos hl hu).ne',s.ne']
  unfold gap
  ring_nf
  simp only [sq]
  ring

/-- Metric-lapse contribution changes the actual active mass away
from the inert Hessian. This equality is not an assumed spectrum. -/
theorem active_mass {L u:ℝ}(hl:0<L)(hu:0<u):
    V2 L (phi L u)+2*U1 L (phi L u)*beta L u/L-
       2*V1 L (phi L u)*beta L u=
      -(Z L u^2+3)/(L^2*gap L u):=by
  have ⟨a,b,c⟩:=actual_U hl hu
  have s:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=by norm_num
  unfold V2 V1 U3 beta
  rw [a,b,c]
  field_simp [hl.ne',(gap_pos hl hu).ne',s.ne']
  unfold gap
  ring_nf
  simp only [sq]
  ring

#print axioms V1_jet
#print axioms actual_beta
#print axioms actual_constraint_coefficient
#print axioms active_mass
end AdS5CFT4.Gauge.GPPZActive
