import AdS5CFT4.Perturbative.BPSTEinsteinTrajectory
import AdS5CFT4.Protected.ShearChordPointSource

/-! # Source-normalized Regge exchange in the complex spin representation

The physical (decaying) branch has μ≥0 and j=2+(μ²−4)/(2T).
Our statements use real j on this branch, including its threshold μ=0.
At j=2 the arbitrary-endpoint answer recovers the independently
computed Einstein Green kernel, including both external conformal weights.
Neither an unknown impact factor nor the coupling-dependent residue of an
arbitrary external state is absorbed into the universal propagator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter MeasureTheory Set AdS5CFT4.Gauge.ShearGeometry AdS5CFT4.Protected.Witten.ShearChord
open scoped Topology Interval

def poleSpin (T μ:ℝ):=2+(μ^2-4)/(2*T)
def radialSpin (T:ℝ) (f:ℝ→ℝ) (r:ℝ):=2*f r+(lap f r-3*f r)/(2*T)
def exchange (T μ r:ℝ):=2*T*resolvent μ r

theorem test_lap (f df ddf:ℝ→ℝ) (F:∀t,HasDerivAt f (df t) t) (D:∀t,HasDerivAt df (ddf t) t) {r:ℝ} (R:0<r):
    lap f r=ddf r+2*cosh r/sinh r*df r:=by
  have Q:deriv f=df:=funext fun t=>(F t).deriv
  unfold lap;rw [Q]
  have V:=(((hasDerivAt_sinh r).pow 2).fun_mul (D r)).deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at V;rw [V]
  field_simp [(sinh_pos_iff.mpr R).ne'];ring

theorem resolvent_true_source {T R:ℝ} (P:0<T) (A:0<R) (μ:ℝ) (f df ddf:ℝ→ℝ)
    (F:∀t,HasDerivAt f (df t) t) (D:∀t,HasDerivAt df (ddf t) t) (C:Continuous ddf) (U:f R=0) (V:df R=0):
    (∫r in (0:ℝ)..R,4*π*sinh r^2*exchange T μ r*(poleSpin T μ*f r-radialSpin T f r))=f 0:=by
  rw [←green_test A μ f df ddf F D C U V];apply intervalIntegral.integral_congr_uIoo
  intro r hr;rw [uIoo_of_le A.le] at hr
  unfold exchange poleSpin radialSpin compactDensity resolvent
  dsimp only;rw [test_lap _ _ _ F D hr.1];field_simp [pi_ne_zero,P.ne',(sinh_pos_iff.mpr hr.1).ne'];ring

theorem resolvent_true_bulk {T z b:ℝ} (P:0<T) (Z:0<z) (B:0<b) (x y μ:ℝ) (A:0<(z-b)^2+x^2+y^2):
    spinOperator T (inChart (resolvent μ) b) z x y=poleSpin T μ*inChart (resolvent μ) b z x y:=by
  unfold spinOperator poleSpin;rw [ricci_shift _ Z x y (chart_regular (smooth_green μ) Z B x y A),chart_green _ Z B x y A]
  ring

theorem einstein_shape {c:ℝ} (C:1<c):
    F c=4*π*resolvent 2 (arcosh c):=by
  let r:=arcosh c
  have S:d c=sinh r:=(sinh_arcosh C.le).symm
  have Q:c+d c=exp r:=by rw [S,←cosh_add_sinh];exact congrArg (fun u=>u+sinh r) (cosh_arcosh C.le).symm
  have E:exp (-2*r)=(exp r^2)⁻¹:=by rw [show -2*r= -(r+r) by ring,exp_neg,exp_add,pow_two]
  rw [from_geodesic C,Q,S];change _=4*π*(exp (-2*r)/(4*π*sinh r));rw [E]
  have H:=sinh_pos_iff.mpr (arcosh_pos C);field_simp [pi_ne_zero,H.ne',(exp_pos r).ne']

theorem einstein_exchange {z b:ℝ} (Z:0<z) (B:0<b) (x y:ℝ) (A:0<(z-b)^2+x^2+y^2):
    K z b x y=b*z*inChart (resolvent 2) b z x y:=by
  unfold K inChart;rw [einstein_shape (chord_pos Z B A)];field_simp [pi_ne_zero] <;>ring

theorem physical_branch {T:ℝ} (P:0<T) (μ:ℝ):
    poleSpin T 2=2 ∧ poleSpin T 0=strongJ T 0 ∧ strongJ T 0≤poleSpin T μ ∧
    (strongJ T 0=poleSpin T μ ↔ μ=0):=by
  unfold poleSpin strongJ
  refine ⟨by norm_num,by ring,?_,?_⟩
  · field_simp [P.ne'];nlinarith
  · constructor
    · intro h;field_simp [P.ne'] at h;nlinarith
    · rintro rfl;ring

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.resolvent_true_source
#print axioms AdS5CFT4.Perturbative.Regge.H3.einstein_exchange
