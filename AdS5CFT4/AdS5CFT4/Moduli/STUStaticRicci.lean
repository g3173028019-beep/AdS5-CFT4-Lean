import AdS5CFT4.Moduli.STUStaticGeometry
/-! All curvature components of the actual independent U,V,W metric,
from local Christoffel derivatives. The three spatial directions share
W but the temporal warp and radial lapse remain independent. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Ix Real Filter Set
open scoped Topology BigOperators
theorem connection_deriv {U V W DU DV DW:ℝ→ℝ}{r ddU ddV ddW:ℝ}
    (near:∀ᶠ z in 𝓝 r,HasDerivAt U (DU z) z ∧ HasDerivAt V (DV z) z ∧ HasDerivAt W (DW z) z)
    (u:HasDerivAt U (DU r) r)(v:HasDerivAt V (DV r) r)(w:HasDerivAt W (DW r) r)
    (du:HasDerivAt DU ddU r)(dv:HasDerivAt DV ddV r)(dw:HasDerivAt DW ddW r)(k i j:Ix):
    deriv (fun z=>christoffel U V W z k i j) r=
      symbolsD (U r) (V r) (W r) (DU r) (DV r) (DW r) ddU ddV ddW k i j:=by
  have eq:(fun z=>christoffel U V W z k i j)=ᶠ[𝓝 r]
    (fun z=>symbols (U z) (V z) (W z) (DU z) (DV z) (DW z) k i j):=
    near.mono (fun z q=>genuine_symbols q.1 q.2.1 q.2.2 k i j)
  rw [eq.deriv_eq]
  exact (genuine_symbol_jet u v w du dv dw k i j).deriv
def ricci(U V W:ℝ→ℝ)(r:ℝ)(i j:Ix):ℝ:=sum5 (fun k=>
    coordD k (fun z=>christoffel U V W z k i j) r-coordD j (fun z=>christoffel U V W z k i k) r+
    sum5 (fun l=>christoffel U V W r k k l*christoffel U V W r l i j-
      christoffel U V W r k j l*christoffel U V W r l i k))
def temporal(dU dV dW ddU:ℝ):ℝ:= -(ddU+dU*(dU-dV+3*dW))
def radial(dU dV dW ddU ddW:ℝ):ℝ:= -(ddU+dU^2-dU*dV+3*(ddW+dW^2-dW*dV))
def spatial(dU dV dW ddW:ℝ):ℝ:= -(ddW+dW*(dU-dV+3*dW))
def ricciComp(U V W dU dV dW ddU ddW:ℝ):Ix→Ix→ℝ
  | t,t=> -temporal dU dV dW ddU*exp (2*(U-V))
  | r,r=>radial dU dV dW ddU ddW
  | x i,x j=>if i=j then spatial dU dV dW ddW*exp (2*(W-V)) else 0
  | _,_=>0
theorem sum_except (i:Fin 3)(X:ℝ):(∑ j:Fin 3,if i=j then 0 else X)=2*X:=by
  have e(j:Fin 3):(if i=j then 0 else X)=X-(if j=i then X else 0):=by
    by_cases h:j=i
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [e];rw [Finset.sum_sub_distrib];simp;ring
theorem actual_Ricci {U V W DU DV DW:ℝ→ℝ}{r ddU ddV ddW:ℝ}
    (near:∀ᶠ z in 𝓝 r,HasDerivAt U (DU z) z ∧ HasDerivAt V (DV z) z ∧ HasDerivAt W (DW z) z)
    (u:HasDerivAt U (DU r) r)(v:HasDerivAt V (DV r) r)(w:HasDerivAt W (DW r) r)
    (du:HasDerivAt DU ddU r)(dv:HasDerivAt DV ddV r)(dw:HasDerivAt DW ddW r)(i j:Ix):
    ricci U V W r i j=ricciComp (U r) (V r) (W r) (DU r) (DV r) (DW r) ddU ddW i j:=by
  unfold ricci coordD
  simp only [connection_deriv near u v w du dv dw,genuine_symbols u v w]
  cases i <;>cases j <;>
    simp [sum5,ricciComp,symbols,symbolsD,ite_mul,mul_ite,ite_sub,sub_ite,
      Finset.sum_sub_distrib,temporal,radial,spatial]
  all_goals repeat' split_ifs at *
  all_goals try subst_vars
  all_goals try simp_all
  all_goals try ring
  all_goals rw [sum_except] <;>ring
theorem normalized_Ricci (U V W dU dV dW ddU ddW:ℝ)(i j:Ix):
    ricciComp U V W dU dV dW ddU ddW i j =
      exp (-2*V)*metric U V W i j*
      (match i with | t=>temporal dU dV dW ddU | r=>radial dU dV dW ddU ddW | x _=>spatial dU dV dW ddW):=by
  have u:exp (-2*V)*exp (2*U)=exp (2*(U-V)):=by rw [←exp_add];congr 1;ring
  have w:exp (-2*V)*exp (2*W)=exp (2*(W-V)):=by rw [←exp_add];congr 1;ring
  cases i <;>cases j <;>simp only [ricciComp,metric]
  all_goals try split_ifs
  all_goals try ring
  all_goals try ring_nf
  all_goals have hu:exp (-(V*2))*exp (U*2)=exp (U*2-V*2):=by rw [←exp_add];congr 1;ring
  all_goals have hw:exp (-(V*2))*exp (W*2)=exp (W*2-V*2):=by rw [←exp_add];congr 1;ring
  all_goals have hv:exp (-(V*2))*exp (V*2)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  all_goals first
   | (linear_combination temporal dU dV dW ddU*hu;done)
   | (linear_combination -spatial dU dV dW ddW*hw;done)
   | (linear_combination -radial dU dV dW ddU ddW*hv;done)
#print axioms actual_Ricci
#print axioms normalized_Ricci
end AdS5CFT4.Moduli.STU
