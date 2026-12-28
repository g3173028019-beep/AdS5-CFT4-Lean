import AdS5CFT4.SUSY.DOParameterBlock
import AdS5CFT4.SUSY.FiniteSchurTripleMarginalPath
/-! A physical selected reflection-positive ordinary conformal
block contribution, rather than abstract spectral or OPE
data alone. Exchange dimension and normalized OPE-square
both vary on the actual locally constructed finite-coupling
paths. The chosen fixed spin and external equal shifts are
physical input (e.g. identical protected scalar external
operators with s=0); the exchanged radial eigenstate is
assumed a primary in this channel. No full superblock or
infinite OPE sum is inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteSchur
open Complex Real Blocks MarginalSpin
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def selectedDOContribution(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (T:ℝ→OPETensor I J K)(s:ℝ)(l:ℕ)(z y:ℂ)(t:ℝ):ℂ:=
  (Complex.normSq (localOPE T A.v B.v C.v t):ℂ)*dolanOsborn s s (A.E t:ℂ) l z y

def selectedDOFlow(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (T:ℝ→OPETensor I J K)(dT:OPETensor I J K)(s:ℝ)(l:ℕ)(z y:ℂ)(t:ℝ):ℂ:=
  ((2*(star (localOPE T A.v B.v C.v t)*horizontalOPEjet T dT A.v B.v C.v t).re:ℝ):ℂ)*
    dolanOsborn s s (A.E t:ℂ) l z y+
  (Complex.normSq (localOPE T A.v B.v C.v t):ℂ)*
    ((-(2*π^2)*(mixedRead (A.v t) (A.C t) (A.v t)).re:ℝ):ℂ)*
    DOParameterDerivative (A.E t) s l z y

theorem actual_selected_DO_marginal_flow(A:MarginalLeg I)(B:MarginalLeg J)(C:MarginalLeg K)
    (T:ℝ→OPETensor I J K)(dT:OPETensor I J K)(s t:ℝ)(l:ℕ){z y:ℂ}
    (LA:LegAt A t)(LB:LegAt B t)(LC:LegAt C t)
    (DT:∀i j k,HasDerivAt (fun u=>T u i j k) (dT i j k) t)
    (H:(l:ℝ)+2<A.E t)(hs:0≤s)(Z0:z≠0)(Y0:y≠0)(Z:‖z‖<1)(Y:‖y‖<1):
    HasDerivAt (selectedDOContribution A B C T s l z y)
      (selectedDOFlow A B C T dT s l z y t) t:=by
  have K:=actual_physical_OPE_flow T dT A.v B.v C.v t DT LA.state LB.state LC.state
    LA.normalized LB.normalized LC.normalized
  have D:=(actual_DO_dimension_derivative (A.E t) s l H hs Z0 Y0 Z Y).scomp t LA.energy
  unfold selectedDOContribution selectedDOFlow
  convert K.ofReal_comp.mul D using 1
  · funext u
    rfl
  · simp only [Function.comp_apply,Complex.real_smul]
    ring

#print axioms actual_selected_DO_marginal_flow
end AdS5CFT4.SUSY.FiniteSchur
