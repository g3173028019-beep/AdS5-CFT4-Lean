import AdS5CFT4.SUSY.SupercurrentImproveTrace
import AdS5CFT4.SUSY.MWActionVariation
/-! Actual finite-colour local SYM field-chart read of the
conformal supercurrent. In particular the improvement
derivative is the original coordinate derivative of the
gauge-invariant scalar-fermion trace, thanks to the true
covariant trace product rule. No field equation is used for
this derivative identity. The gamma trace uses the original
interacting gaugino Dirac equation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin AdS5CFT4.Gauge MWGaugino
variable {R:Type*}[CommRing R]{N:ℕ}
def phiAt(B:Bosons N R)(ev:R→+*ℂ)(a:ScalarLabel):Colour N ℂ:=(B (.inr a)).map ev
def spinAt(P:S32→Colour N R)(ev:R→+*ℂ):ColorSpin N:=fun s=>(P s).map ev
def derivativeAt(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(ev:R→+*ℂ):ColorJets N:=
 fun i s=>(coupled p B (labelEquiv i) (P s)).map ev

lemma internal_derivative_actual(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(ev:R→+*ℂ)(a:ScalarLabel)(s:S32):
 derivativeAt p B P ev (intIndex a) s=Gauge.bracket (phiAt B ev a) (spinAt P ev s):=by
 unfold derivativeAt intIndex phiAt spinAt
 rw [Equiv.apply_symm_apply]
 simp [coupled,slotD,Gauge.bracket,Matrix.map_sub,Matrix.map_mul]
lemma internal_curvature_actual(p:Chart R)(B:Bosons N R)(ev:R→+*ℂ)(a b:ScalarLabel):
 MWAction.actualCurvature p B ev (intIndex a) (intIndex b)=Gauge.bracket (phiAt B ev a) (phiAt B ev b):=by
 unfold MWAction.actualCurvature intIndex phiAt
 simp [tensor,slotD,Gauge.bracket,Matrix.map_sub,Matrix.map_mul]
lemma mixed_curvature_actual(p:Chart R)(B:Bosons N R)(ev:R→+*ℂ)(μ:Space)(a:ScalarLabel):
 MWAction.actualCurvature p B ev (extIndex μ) (intIndex a)=(coupled p B (.inl μ) (B (.inr a))).map ev:=by
 unfold MWAction.actualCurvature extIndex intIndex
 simp [tensor,coupled,slotD]
lemma diagonal_actual(p:Chart R)(B:Bosons N R)(ev:R→+*ℂ)(i:I10):
 MWAction.actualCurvature p B ev i i=0:=by
 unfold MWAction.actualCurvature
 rw [show tensor p B (labelEquiv i) (labelEquiv i)=0 by simp [tensor,Gauge.bracket]]
 ext a b;simp
lemma trace_eval_pair(ev:R→+*ℂ)(A B:Colour N R):
 ev (pair A B)=pair (A.map ev) (B.map ev):=by
 simp [pair,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.map_apply]

def derivativeTrace(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(ev:R→+*ℂ)(ν:Space)(a:ScalarLabel):V32:=
 fun s=>ev (p.partialD ν (pair (B (.inr a)) (P s)))
theorem measured_improvement_component(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(ev:R→+*ℂ)(ν:Space)(a:ScalarLabel)(s:S32):
 derivativeTrace p B P ev ν a s=
 pair ((coupled p B (.inl ν) (B (.inr a))).map ev) ((P s).map ev)+
 pair ((B (.inr a)).map ev) ((coupled p B (.inl ν) (P s)).map ev):=by
 unfold derivativeTrace
 have H:=trace_product_rule p B (.inl ν) (B (.inr a)) (P s)
 have E:=congrArg ev H
 simpa only [baseD,Sum.elim_inl,map_add,trace_eval_pair] using E

theorem actual_physical_supercurrent(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(ev:R→+*ℂ)
 (eom:∀s,colorDirac (derivativeAt p B P ev) s=0):
 gammaTrace (conformalCurrent (MWAction.actualCurvature p B ev) (phiAt B ev) (spinAt P ev) (derivativeAt p B P ev))=0:=by
 exact actual_gamma_trace_free _ _ _ _
   (fun i j=>MWAction.actualCurvature_skew p B ev i j) (diagonal_actual p B ev)
   eom (internal_derivative_actual p B P ev) (internal_curvature_actual p B ev)
#print axioms measured_improvement_component
#print axioms actual_physical_supercurrent
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
