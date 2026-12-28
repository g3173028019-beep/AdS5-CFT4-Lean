import AdS5CFT4.Perturbative.WilsonWebColor
import AdS5CFT4.Perturbative.WilsonWebOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Selected finite-N double-exchange non-Abelian web:
actual trace contractions and complementary real ordering
domains enter the true quadratic coefficient of log W.
The complete order-g⁴ Wilson amplitude also includes
interaction vertices, self-energies and regulator terms;
this is only the two-exchange part of its logarithm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.WilsonWeb
open Matrix Finset Real Filter
open scoped Topology
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def singleColor(B:TraceBasis N ι):ℂ:=(∑a:ι,(B.T a*B.T a).trace)/(N:ℂ)
def parallelColor(B:TraceBasis N ι):ℂ:=(∑a:ι,∑b:ι,(B.T a*B.T b*B.T b*B.T a).trace)/(N:ℂ)
def crossColor(B:TraceBasis N ι):ℂ:=(∑a:ι,∑b:ι,(B.T a*B.T b*B.T a*B.T b).trace)/(N:ℂ)

theorem measured_single(h:0<N)(B:TraceBasis N ι):singleColor B=CF N:=by
  unfold singleColor
  rw [←Matrix.trace_sum,actual_quadratic h B,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne']

def logCoeff(B:TraceBasis N ι)(P:ℝ×ℝ→ℝ)(T S:ℝ):ℂ:=
  parallelColor B*(direct P T S:ℂ)+crossColor B*(cross P T S:ℂ)-
    (singleColor B*(oneRung P (T,S):ℂ))^2/2

theorem actual_web(h:0<N)(B:TraceBasis N ι)(P:ℝ×ℝ→ℝ)(A:Continuous P)(T S:ℝ):
    logCoeff B P T S= -(CF N*CA N/2)*(cross P T S:ℂ):=by
  unfold logCoeff parallelColor crossColor
  rw [noncross_color h B,crossed_color h B,measured_single h B]
  have H:=congrArg Complex.ofReal (literal_order_identity A T S)
  push_cast at H
  linear_combination (CF N)^2*H

def W(a b z:ℝ):ℝ:=1+a*z+b*z^2

theorem W_jet(a b z:ℝ):HasDerivAt (W a b) (a+2*b*z) z:=by
  unfold W
  convert (((hasDerivAt_id z).const_mul a).const_add 1).add
    (((hasDerivAt_id z).pow 2).const_mul b) using 1
  all_goals first | rfl | (simp only [id,Pi.pow_apply];ring) | (funext x;simp only [id,Pi.pow_apply];ring)

theorem log_second(a b:ℝ):deriv (deriv (fun z=>log (W a b z))) 0=2*b-a^2:=by
  have C:Continuous (W a b):=continuous_iff_continuousAt.mpr (fun z=>(W_jet a b z).continuousAt)
  have P:0<W a b 0:=by simp [W]
  have E:deriv (fun z=>log (W a b z)) =ᶠ[𝓝 0] (fun z=>(a+2*b*z)/W a b z):=by
    filter_upwards [C.continuousAt.eventually (eventually_gt_nhds P)] with z H
    exact ((W_jet a b z).log H.ne').deriv
  rw [E.deriv_eq]
  have A:HasDerivAt (fun z:ℝ=>a+2*b*z) (2*b) 0:=by
    convert (((hasDerivAt_id (0:ℝ)).const_mul (2*b)).const_add a) using 1
    all_goals first | rfl | (funext x;simp only [id];ring) | ring
  have J:=A.div (W_jet a b 0) P.ne'
  change deriv ((fun z:ℝ=>a+2*b*z)/W a b) 0=2*b-a^2
  rw [J.deriv];simp [W];ring

/-- The physically real two-exchange packet and its actual
logarithm derivative in the selected expansion parameter
(a parameter proportional to the original squared
coupling). Colors here are the same normalized real
rational functions measured above. -/
def cfReal(N:ℕ):ℝ:=((N:ℝ)^2-1)/(2*(N:ℝ))
def caReal(N:ℕ):ℝ:=N
def firstReal(N:ℕ)(P:ℝ×ℝ→ℝ)(T S:ℝ):ℝ:=cfReal N*oneRung P (T,S)
def secondReal(N:ℕ)(P:ℝ×ℝ→ℝ)(T S:ℝ):ℝ:=
  (cfReal N)^2*direct P T S+cfReal N*(cfReal N-caReal N/2)*cross P T S

theorem true_log_web(N:ℕ)(P:ℝ×ℝ→ℝ)(A:Continuous P)(T S:ℝ):
    (1/2:ℝ)*deriv (deriv (fun z=>log (W (firstReal N P T S) (secondReal N P T S) z))) 0=
      -(cfReal N*caReal N/2)*cross P T S:=by
  rw [log_second]
  unfold firstReal secondReal
  linear_combination (cfReal N)^2*literal_order_identity A T S

theorem finite_N_nonabelian(h:0<N)(B:TraceBasis N ι)(P:ℝ×ℝ→ℝ)(A:Continuous P)(T S:ℝ):
    (( (1/2:ℝ)*deriv (deriv (fun z=>log (W (firstReal N P T S) (secondReal N P T S) z))) 0 :ℝ):ℂ)=
      logCoeff B P T S:=by
  rw [true_log_web N P A T S,actual_web h B P A T S]
  unfold cfReal caReal CF CA;push_cast;ring

#print axioms actual_web
#print axioms log_second
#print axioms finite_N_nonabelian
end AdS5CFT4.Perturbative.WilsonWeb
