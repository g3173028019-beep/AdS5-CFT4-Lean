import AdS5CFT4.Protected.BoundaryTTBulk
import AdS5CFT4.Protected.BoundaryTTCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual selected TT mixed boundary condition. Two real
cosine/sine quadratures of the literal boundary metric isolate
one Fourier amplitude. Local EH and Weyl² coefficients follow
from original geometric curvature; nonlocal CFT term from the
actual relative vacuum on-shell action. ρ=M₄²/2 in this
polarization, b is independently variable local Weyl² contact
scheme. No full quantum boundary gravity or gauge fixing. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real Filter Set
open scoped Topology

def localQuadratic(M b p d:ℝ):ℝ:=M*p^2/4+b*d^2/2
def cosMode(q A x:ℝ):ℝ:=A*cos (q*x)
def sinMode(q A x:ℝ):ℝ:=A*sin (q*x)
def cosSlope(q A x:ℝ):ℝ:= -q*A*sin (q*x)
def sinSlope(q A x:ℝ):ℝ:=q*A*cos (q*x)
def cosSecond(q A x:ℝ):ℝ:= -q^2*A*cos (q*x)
def sinSecond(q A x:ℝ):ℝ:= -q^2*A*sin (q*x)
lemma cosMode_jet(q A x:ℝ):HasDerivAt (cosMode q A) (cosSlope q A x) x:=by
  unfold cosMode cosSlope
  convert (((hasDerivAt_id x).const_mul q).cos).const_mul A using 1 <;>simp <;>ring
lemma sinMode_jet(q A x:ℝ):HasDerivAt (sinMode q A) (sinSlope q A x) x:=by
  unfold sinMode sinSlope
  convert (((hasDerivAt_id x).const_mul q).sin).const_mul A using 1 <;>simp <;>ring
lemma cosSlope_jet(q A x:ℝ):HasDerivAt (cosSlope q A) (cosSecond q A x) x:=by
  unfold cosSlope cosSecond
  convert (((hasDerivAt_id x).const_mul q).sin).const_mul (-q*A) using 1 <;>simp <;>ring
lemma sinSlope_jet(q A x:ℝ):HasDerivAt (sinSlope q A) (sinSecond q A x) x:=by
  unfold sinSlope sinSecond
  convert (((hasDerivAt_id x).const_mul q).cos).const_mul (q*A) using 1 <;>simp <;>ring

theorem actual_local_Fourier(M b q A x:ℝ):
    localQuadratic M b (cosSlope q A x) (cosSecond q A x)+localQuadratic M b (sinSlope q A x) (sinSecond q A x)=
      q^2/2*(M/2+b*q^2)*A^2:=by
  unfold localQuadratic cosSlope cosSecond sinSlope sinSecond
  linear_combination (M*q^2*A^2/4+b*q^4*A^2/2)*cos_sq_add_sin_sq (q*x)

def kernel(ρ b C μ q:ℝ):ℝ:=ρ+q^2*(b+C*log (q/μ))
def mixedAction(ρ b C μ q J A:ℝ):ℝ:=q^2/2*kernel ρ b C μ q*A^2-J*A

theorem actual_induced_mixed_action(L G M b μ q A x:ℝ)(hμ:0<μ)(hq:0<q):
    Tendsto (fun ε:ℝ=>localQuadratic M b (cosSlope q A x) (cosSecond q A x)+localQuadratic M b (sinSlope q A x) (sinSecond q A x)+
      A^2*relativeBulkAction L G μ q ε) (𝓝[>] 0) (𝓝 (mixedAction (M/2) b (cTT L G) μ q 0 A)):=by
  simp_rw [actual_local_Fourier]
  have H:=((actual_relative_action_limit L G μ q hμ hq).const_mul (A^2)).const_add (q^2/2*(M/2+b*q^2)*A^2)
  convert H using 1
  unfold mixedAction kernel;ring
lemma mixedAction_jet(ρ b C μ q J A:ℝ):HasDerivAt (mixedAction ρ b C μ q J) (q^2*kernel ρ b C μ q*A-J) A:=by
  unfold mixedAction
  convert ((hasDerivAt_pow 2 A).const_mul (q^2/2*kernel ρ b C μ q)).sub ((hasDerivAt_id A).const_mul J) using 1
  · funext t;simp [Pi.sub_apply,mul_comm J t]
  · ring

theorem actual_TT_mixed_boundary(ρ b C μ q J A:ℝ):deriv (mixedAction ρ b C μ q J) A=0↔q^2*kernel ρ b C μ q*A=J:=by
  rw [(mixedAction_jet ρ b C μ q J A).deriv,sub_eq_zero]

def runLocal(b C μ μ':ℝ):ℝ:=b+C*log (μ'/μ)
theorem actual_TT_scheme_independent(ρ b C μ μ' q:ℝ)(hμ:0<μ)(hμ':0<μ')(hq:0<q):
    kernel ρ (runLocal b C μ μ') C μ' q=kernel ρ b C μ q:=by
  unfold kernel runLocal
  rw [log_div hμ'.ne' hμ.ne',log_div hq.ne' hμ'.ne',log_div hq.ne' hμ.ne'];ring

def scaleInv(b C μ:ℝ):ℝ:=μ*exp (-b/C)
lemma scaleInv_pos(b C μ:ℝ)(hμ:0<μ):0<scaleInv b C μ:=by unfold scaleInv;positivity
lemma scaleInv_invariant(b C μ μ':ℝ)(hC:0<C)(hμ:0<μ)(hμ':0<μ'):scaleInv (runLocal b C μ μ') C μ'=scaleInv b C μ:=by
  unfold scaleInv runLocal
  rw [show -(b+C*log (μ'/μ))/C= -b/C-log (μ'/μ) by field_simp [hC.ne'];ring,exp_sub,exp_log (div_pos hμ' hμ)]
  field_simp [hμ.ne',hμ'.ne']

def poleKernel(ρ C Λ q:ℝ):ℝ:=ρ+C*q^2*log (q/Λ)
lemma physical_kernel_read(ρ b C μ q:ℝ)(hC:0<C)(hμ:0<μ)(hq:0<q):
    kernel ρ b C μ q=poleKernel ρ C (scaleInv b C μ) q:=by
  unfold kernel poleKernel scaleInv
  rw [log_div hq.ne' hμ.ne',log_div hq.ne' (mul_ne_zero hμ.ne' (exp_ne_zero _)),log_mul hμ.ne' (exp_ne_zero _),log_exp]
  field_simp [hC.ne'];ring
#print axioms actual_local_Fourier
#print axioms actual_induced_mixed_action
#print axioms actual_TT_mixed_boundary
#print axioms scaleInv_invariant
end AdS5CFT4.Protected.BoundaryTT
