import AdS5CFT4.Moduli.RGWallGeometry
/-! Independent static charged planar 5d geometry:
−exp(2U)dt²+exp(2V)dr²+exp(2W)d⃗x². Unlike the equal-charge ingoing RN
coordinate, three independent harmonic functions change all three
metric factors. The computed Christoffels retain the independent jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology BigOperators
inductive Ix | t | r | x (i:Fin 3) deriving DecidableEq
open Ix
def sum5(f:Ix→ℝ):ℝ:=f t+f r+∑i:Fin 3,f (x i)
def metric(U V W:ℝ):Ix→Ix→ℝ
  | t,t=> -exp (2*U)
  | r,r=>exp (2*V)
  | x i,x j=>if i=j then exp (2*W) else 0
  | _,_=>0
def inverse(U V W:ℝ):Ix→Ix→ℝ
  | t,t=> -exp (-2*U)
  | r,r=>exp (-2*V)
  | x i,x j=>if i=j then exp (-2*W) else 0
  | _,_=>0
theorem exp_cancel(A:ℝ):exp (-2*A)*exp (2*A)=1:=by rw [←exp_add,show -2*A+2*A=0 by ring,exp_zero]
theorem genuine_inverse(U V W:ℝ)(i j:Ix):
    sum5 (fun k=>inverse U V W i k*metric U V W k j)=if i=j then 1 else 0:=by
  cases i <;>cases j <;>simp [sum5,metric,inverse,mul_ite,ite_mul,exp_cancel]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals rw [←exp_add]
  all_goals rw [show (1:ℝ)=exp 0 by simp]
  all_goals congr 1 <;>ring
def metricD(U V W dU dV dW:ℝ):Ix→Ix→ℝ
  | t,t=> -2*dU*exp (2*U)
  | r,r=>2*dV*exp (2*V)
  | x i,x j=>if i=j then 2*dW*exp (2*W) else 0
  | _,_=>0
theorem actual_dmetric {U V W:ℝ→ℝ}{r dU dV dW:ℝ}
    (u:HasDerivAt U dU r)(v:HasDerivAt V dV r)(w:HasDerivAt W dW r)(i j:Ix):
    HasDerivAt (fun z=>metric (U z) (V z) (W z) i j) (metricD (U r) (V r) (W r) dU dV dW i j) r:=by
  cases i <;>cases j <;>simp only [metric,metricD]
  all_goals try split_ifs
  all_goals first | exact hasDerivAt_const _ _ | skip
  · apply ((u.const_mul 2).exp.neg).congr_deriv;ring
  · apply ((v.const_mul 2).exp).congr_deriv;ring
  · apply ((w.const_mul 2).exp).congr_deriv;ring
def coordD(i:Ix)(f:ℝ→ℝ)(r:ℝ):ℝ:=if i=Ix.r then deriv f r else 0
def christoffel(U V W:ℝ→ℝ)(r:ℝ)(k i j:Ix):ℝ:=
  sum5 (fun p=>inverse (U r) (V r) (W r) k p/2*
    (coordD i (fun z=>metric (U z) (V z) (W z) p j) r+
     coordD j (fun z=>metric (U z) (V z) (W z) p i) r-
     coordD p (fun z=>metric (U z) (V z) (W z) i j) r))
def symbols(U V W dU dV dW:ℝ):Ix→Ix→Ix→ℝ
  | r,t,t=>dU*exp (2*(U-V))
  | r,r,r=>dV
  | r,x i,x j=>if i=j then -dW*exp (2*(W-V)) else 0
  | t,t,r | t,r,t=>dU
  | x i,r,x j | x i,x j,r=>if i=j then dW else 0
  | _,_,_=>0
theorem genuine_symbols {U V W:ℝ→ℝ}{r dU dV dW:ℝ}
    (u:HasDerivAt U dU r)(v:HasDerivAt V dV r)(w:HasDerivAt W dW r)(k i j:Ix):
    christoffel U V W r k i j=symbols (U r) (V r) (W r) dU dV dW k i j:=by
  have uw:exp (2*U r)*exp (-2*V r)=exp (2*(U r-V r)):=by rw [←exp_add];congr 1;ring
  have vw:exp (2*W r)*exp (-2*V r)=exp (2*(W r-V r)):=by rw [←exp_add];congr 1;ring
  unfold christoffel coordD
  simp only [(actual_dmetric u v w _ _).deriv]
  cases k <;>cases i <;>cases j <;>simp [sum5,inverse,metricD,symbols,mul_ite,ite_mul,ite_div]
  all_goals repeat' split_ifs at *
  all_goals try subst_vars
  all_goals try simp_all [exp_cancel]
  all_goals ring_nf
  all_goals have cross(A B:ℝ):exp (-(A*2))*exp (B*2)=exp (-(A*2)+B*2):=by rw [←exp_add]
  all_goals have e1:=cross (U r) (U r)
  all_goals rw [neg_add_cancel,exp_zero] at e1
  all_goals have e2:=cross (V r) (V r)
  all_goals rw [neg_add_cancel,exp_zero] at e2
  all_goals have e3:=cross (W r) (W r)
  all_goals rw [neg_add_cancel,exp_zero] at e3
  all_goals first
      | (convert congrArg (fun X:ℝ=>dU*X) e1 using 1 <;>ring;done)
      | (convert congrArg (fun X:ℝ=>dV*X) e2 using 1 <;>ring;done)
      | (convert congrArg (fun X:ℝ=>dW*X) e3 using 1 <;>ring;done)
      | (convert congrArg (fun X:ℝ=>dU*X) (cross (V r) (U r)) using 1 <;>ring;done)
      | (convert congrArg (fun X:ℝ=>dW*X) (cross (V r) (W r)) using 1 <;>ring;done)
      | (convert congrArg (fun X:ℝ=>-dW*X) (cross (V r) (W r)) using 1 <;>ring;done)
      | ring
def symbolsD(U V W dU dV dW ddU ddV ddW:ℝ):Ix→Ix→Ix→ℝ
  | r,t,t=>(ddU+2*dU*(dU-dV))*exp (2*(U-V))
  | r,r,r=>ddV
  | r,x i,x j=>if i=j then -(ddW+2*dW*(dW-dV))*exp (2*(W-V)) else 0
  | t,t,r | t,r,t=>ddU
  | x i,r,x j | x i,x j,r=>if i=j then ddW else 0
  | _,_,_=>0
theorem genuine_symbol_jet {U V W DU DV DW:ℝ→ℝ}{r ddU ddV ddW:ℝ}
    (u:HasDerivAt U (DU r) r)(v:HasDerivAt V (DV r) r)(w:HasDerivAt W (DW r) r)
    (du:HasDerivAt DU ddU r)(dv:HasDerivAt DV ddV r)(dw:HasDerivAt DW ddW r)(k i j:Ix):
    HasDerivAt (fun z=>symbols (U z) (V z) (W z) (DU z) (DV z) (DW z) k i j)
      (symbolsD (U r) (V r) (W r) (DU r) (DV r) (DW r) ddU ddV ddW k i j) r:=by
  cases k <;>cases i <;>cases j <;>simp only [symbols,symbolsD]
  all_goals try split_ifs
  all_goals first | exact hasDerivAt_const _ _ | exact du | exact dv | exact dw | skip
  · apply (du.fun_mul (((u.sub v).const_mul 2).exp)).congr_deriv;simp only [Pi.sub_apply];ring
  · apply ((dw.neg.fun_mul (((w.sub v).const_mul 2).exp))).congr_deriv
    simp only [Pi.neg_apply,Pi.sub_apply];ring
#print axioms actual_dmetric
#print axioms genuine_symbols
#print axioms genuine_symbol_jet
end AdS5CFT4.Moduli.STU
