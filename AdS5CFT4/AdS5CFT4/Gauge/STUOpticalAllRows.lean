import AdS5CFT4.Gauge.STURCurrentModeBoundary
import AdS5CFT4.Gauge.FuchsTaylorSolution
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Finset AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped BigOperators
abbrev OState:=CVec × CVec
abbrev OCoeff:=(Fin 4→CVec) × ℂ
def opticalApply(Q:Charge)(c:OCoeff)(v:OState):OState:=
  (fun i=>c.1 0 i*v.1 i+c.1 1 i*v.2 i,
   fun i=>c.1 2 i*v.1 i+c.1 3 i*v.2 i+c.2*(sqrt (Q i):ℂ)*overlapC Q v.1)
def opticalLin(Q:Charge)(c:OCoeff):OState→ₗ[ℂ]OState where
  toFun:=opticalApply Q c
  map_add' a b:=by
    apply Prod.ext <;>funext i <;>simp [opticalApply,overlapC,Fin.sum_univ_three,Pi.add_apply] <;>ring
  map_smul' x a:=by
    apply Prod.ext <;>funext i <;>simp [opticalApply,overlapC,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;>ring
def opticalOp(Q:Charge)(c:OCoeff):End OState:=(opticalLin Q c).toContinuousLinearMap
theorem optical_op_read(Q:Charge)(c:OCoeff)(v:OState):opticalOp Q c v=opticalApply Q c v:=rfl
def opticalCoeffL(Q:Charge):OCoeff→ₗ[ℂ]End OState where
  toFun:=opticalOp Q
  map_add' c d:=by
    apply ContinuousLinearMap.ext;intro v
    change opticalApply Q (c+d) v=opticalApply Q c v+opticalApply Q d v
    apply Prod.ext <;>funext i <;>simp [opticalApply,Pi.add_apply] <;>ring
  map_smul' x c:=by
    apply ContinuousLinearMap.ext;intro v
    change opticalApply Q (x • c) v=x • opticalApply Q c v
    apply Prod.ext <;>funext i <;>simp [opticalApply,Pi.smul_apply,smul_eq_mul] <;>ring
def opticalCoeffC(Q:Charge):OCoeff→L[ℂ]End OState:=(opticalCoeffL Q).toContinuousLinearMap
theorem optical_op_analytic(Q:Charge){c:ℝ→OCoeff}{r:ℝ}(A:AnalyticAt ℝ c r):
    AnalyticAt ℝ (fun t=>opticalOp Q (c t)) r:=
  ((opticalCoeffC Q).restrictScalars ℝ).analyticAt _ |>.comp A
theorem optical_op_continuousOn(Q:Charge){c:ℝ→OCoeff}{S:Set ℝ}(C:ContinuousOn c S):
    ContinuousOn (fun t=>opticalOp Q (c t)) S:=(opticalCoeffC Q).continuous.comp_continuousOn C
#print axioms optical_op_read
#print axioms optical_op_analytic
end AdS5CFT4.Gauge.STUOpticalAll
