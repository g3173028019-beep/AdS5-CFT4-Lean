import AdS5CFT4.SUSY.ClassicalWeylBosonicRows
import AdS5CFT4.Gauge.StressTrace
/-! Original 4-dimensional gauge + six-scalar compact SYM
Weyl covariance at finite colour, with R/6 improvement.
The weight and relative factors are read from the verified
original action/euler components. Local total derivative
retained, not discarded by an assumed boundary condition. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open AdS5CFT4.Gauge
variable {N:ℕ}
abbrev Scalars(N:ℕ):=ScalarLabel→C N
def scales(u:Smooth)(Y:Scalars N):Scalars N:=fun i=>b u • Y i
def gaugeNorm(B:Connection N Smooth):Smooth:=
 ∑μ:Space,∑ν:Space,w μ*w ν*pair (curv continuum B μ ν) (curv continuum B μ ν)
def flatMixed(B:Connection N Smooth)(Y:Scalars N):Smooth:=
 ∑μ:Space,∑i:ScalarLabel,w μ*pair (cov continuum B μ (Y i)) (cov continuum B μ (Y i))
def boundary(u:Smooth)(Y:Scalars N):Smooth:=
 ∑μ:Space,∑i:ScalarLabel,w μ*continuum.partialD μ (v u μ*pair (Y i) (Y i))
def curvedMixed(u:Smooth)(B:Connection N Smooth)(Y:Scalars N):Smooth:=
 ∑μ:Space,∑i:ScalarLabel,w μ*((a u)^2*
  (pair (cov continuum B μ (scales u Y i)) (cov continuum B μ (scales u Y i))-
  (continuum.partialD μ (v u μ)+(v u μ)^2)*pair (scales u Y i) (scales u Y i)))
def curvedBosonic(u:Smooth)(B:Connection N Smooth)(Y:Scalars N):Smooth:=
 (a u)^4*(b u)^4*gaugeNorm B+2*curvedMixed u B Y+
 (a u)^4*potentialSquare (scales u Y)
theorem actual_mixed_action(u:Smooth)(B:Connection N Smooth)(Y:Scalars N):
 curvedMixed u B Y=flatMixed B Y-boundary u Y:=by
 unfold curvedMixed scales flatMixed boundary
 simp_rw [actual_scalar_density_row,mul_sub,Finset.sum_sub_distrib]
theorem actual_potential_action(u:Smooth)(Y:Scalars N):
 (a u)^4*potentialSquare (scales u Y)=potentialSquare Y:=by
 unfold potentialSquare scales
 simp only [Finset.mul_sum]
 simp_rw [actual_quartic_density_row]
theorem actual_bosonic_action(u:Smooth)(B:Connection N Smooth)(Y:Scalars N):
 curvedBosonic u B Y=
 density continuum 1 (weight w) (pack B Y)-2*boundary u Y:=by
 rw [density_components,curvedBosonic,inverse_powers,one_mul,one_mul,actual_mixed_action,actual_potential_action]
 change gaugeNorm B+2*(flatMixed B Y-boundary u Y)+potentialSquare Y=
  gaugeNorm B+2*flatMixed B Y+potentialSquare Y-2*boundary u Y
 ring
def curvedEulerScalar(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(i:ScalarLabel):C N:=
 conformalKG u B (scales u Y i)+
 ∑j:ScalarLabel,bracket (scales u Y j) (bracket (scales u Y j) (scales u Y i))
def curvedEulerGauge(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(ν:Space):C N:=
 (∑μ:Space,w μ • cov continuum B μ (curv continuum B μ ν))-
 ∑i:ScalarLabel,(a u)^2 • bracket (scales u Y i) (cov continuum B ν (scales u Y i))
theorem actual_curved_scalar_Euler(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(i:ScalarLabel):
 curvedEulerScalar u B Y i=(b u)^3 • euler continuum (weight w) (pack B Y) (.inr i):=by
 rw [curvedEulerScalar,euler_scalar]
 unfold scales
 rw [actual_KG_covariant]
 simp_rw [actual_potential_row,←Finset.smul_sum,smul_add]
 rfl
theorem actual_curved_gauge_Euler(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(ν:Space):
 curvedEulerGauge u B Y ν=euler continuum (weight w) (pack B Y) (.inl ν):=by
 rw [curvedEulerGauge,euler_gauge]
 unfold scales
 simp_rw [actual_matter_current]
/-- Since the actual conformal factor exp(-u) is invertible
on the smooth chart, the original and curved scalar Euler
conditions are equivalent, not merely one-way implications. -/
theorem scalar_shell_iff(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(i:ScalarLabel):
 curvedEulerScalar u B Y i=0↔euler continuum (weight w) (pack B Y) (.inr i)=0:=by
 rw [actual_curved_scalar_Euler]
 constructor
 · intro H
   have Z:=congrArg (fun X:C N=>(a u)^3 • X) H
   rw [smul_smul,inverse_powers,one_smul,smul_zero] at Z
   exact Z
 · intro H;rw [H,smul_zero]
#print axioms actual_bosonic_action
#print axioms actual_curved_scalar_Euler
#print axioms actual_curved_gauge_Euler
#print axioms scalar_shell_iff
end AdS5CFT4.SUSY.ClassicalWeyl
