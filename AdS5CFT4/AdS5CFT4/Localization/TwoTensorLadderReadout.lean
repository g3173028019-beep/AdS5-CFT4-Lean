import AdS5CFT4.Localization.TwoTensorQuarticPhysical
import AdS5CFT4.Localization.TwoTensorCasimir
/-! The k=2 symmetric and antisymmetric group invariant in the genuine
scalar-ladder three-loop beta function. The dynamic graph coefficient
-3 ζ_Riemann(2) and the common scheme coefficient are literature inputs,
not independently computed loop integrals. -/
noncomputable section
open Matrix
namespace AdS5CFT4.Localization.TwoTensorRep
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
def quadTrace(B:TraceBasis N ι)(e:ℂ):ℂ:=(proj e*rawCasimir B).trace
def Qrep(B:TraceBasis N ι)(e:ℂ):ℂ:=genRepAdj B e/quadTrace B e

theorem quad_measured (h:0<N)(B:TraceBasis N ι){e:ℂ}(E:e^2=1):
    quadTrace B e=((N:ℂ)-2/(N:ℂ)+e)*(((N:ℂ)^2+e*N)/2):=by
  unfold quadTrace
  rw [actual_casimir h B E,Matrix.trace_smul,proj_trace,smul_eq_mul]
theorem Qsym (h:1<N)(B:TraceBasis N ι):
    Qrep B 1=(N:ℂ)*((N:ℂ)^2+6*N+24)/24:=by
  have H:(N:ℝ)>1:=by exact_mod_cast h
  have N0:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
  have N1:(N:ℂ)-1≠0:=by exact_mod_cast (show (N:ℝ)-1≠0 by linarith)
  have P1:(N:ℂ)+1≠0:=by exact_mod_cast (show (N:ℝ)+1≠0 by linarith)
  have P2:(N:ℂ)+2≠0:=by exact_mod_cast (show (N:ℝ)+2≠0 by linarith)
  unfold Qrep
  rw [actual_rep_adjoint (by omega) B,quad_measured (by omega) B (by norm_num)]
  have E:(N:ℂ)-2/(N:ℂ)+1=((N:ℂ)-1)*((N:ℂ)+2)/(N:ℂ):=by field_simp [N0];ring
  rw [E,show ((N:ℂ)^2+1*N)/2=(N:ℂ)*((N:ℂ)+1)/2 by ring]
  field_simp [N0,N1,P1,P2] <;>ring

theorem Qantisym (h:2<N)(B:TraceBasis N ι):
    Qrep B (-1)=(N:ℂ)*((N:ℂ)^2-6*N+24)/24:=by
  have H:(N:ℝ)>2:=by exact_mod_cast h
  have N0:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
  have N1:(N:ℂ)-1≠0:=by exact_mod_cast (show (N:ℝ)-1≠0 by linarith)
  have N2:(N:ℂ)-2≠0:=by exact_mod_cast (show (N:ℝ)-2≠0 by linarith)
  have P1:(N:ℂ)+1≠0:=by exact_mod_cast (show (N:ℝ)+1≠0 by linarith)
  unfold Qrep
  rw [actual_rep_adjoint (by omega) B,quad_measured (by omega) B (by norm_num)]
  have E:(N:ℂ)-2/(N:ℂ)-1=((N:ℂ)+1)*((N:ℂ)-2)/(N:ℂ):=by field_simp [N0];ring
  rw [show (N:ℂ)-2/(N:ℂ)+(-1)=(N:ℂ)-2/(N:ℂ)-1 by ring,E,show ((N:ℂ)^2+(-1)*N)/2=(N:ℂ)*((N:ℂ)-1)/2 by ring]
  field_simp [N0,N1,N2,P1] <;>ring

def ladder3 (q z:ℂ)(B:TraceBasis N ι)(e:ℂ):ℂ:=q*N^3-3*z*Qrep B e
theorem first_rep_difference (h:2<N)(B:TraceBasis N ι)(q z:ℂ):
    ladder3 q z B 1-ladder3 q z B (-1)=-(3/2:ℂ)*z*N^2:=by
  unfold ladder3
  rw [Qsym (by omega) B,Qantisym h B]
  ring
#print axioms Qsym
#print axioms Qantisym
#print axioms first_rep_difference
end AdS5CFT4.Localization.TwoTensorRep
