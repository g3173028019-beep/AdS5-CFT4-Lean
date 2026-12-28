import AdS5CFT4.SUSY.CurvedWeylVectorDiv
/-! Actual third Euler current q∇τ, q=(∇τ)^2, including
true inverse-metric derivative at an arbitrary background
normal point. Only first metric and scalar second derivatives
are needed, so this piece has no further Bianchi input. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
lemma normal_inverse_line(g:Metric)(hg:Smooth1 g)(x:Vec)(base:g x=η)
 (normal:metricPart g x=0)(a i j:Ix):
 HasDerivAt (fun s=>(g (shift x a s))⁻¹ i j) 0 0:=by
 have J:EntryJet (fun s=>g (shift x a s)) (metricPart g x a) 0:=
  fun i j=>(hg x a i j).hasDerivAt
 have N:(g (shift x a 0)).det≠0:=by rw [shift0,base,det_eta];norm_num
 have D:=actual_inverse_derivative J N
 simpa [normal] using D i j
def qSlope(T:Scalar4)(x:Vec)(a:Ix):ℝ:=
 2*∑i:Ix,sign i*T.d x i*T.h x a i
theorem actual_q_line(g:Metric)(hg:Smooth1 g)(T:Scalar4)(x:Vec)(base:g x=η)
 (normal:metricPart g x=0)(a:Ix):
 HasDerivAt (fun s=>gradSq g T (shift x a s)) (qSlope T x a) 0:=by
 have U:=HasDerivAt.fun_sum (u:=Finset.univ) (fun (i:Ix) _=>
  HasDerivAt.fun_sum (u:=Finset.univ) (fun (j:Ix) _=>
   ((normal_inverse_line g hg x base normal a i j).fun_mul (grad_line T x a i)).fun_mul
    (grad_line T x a j)))
 unfold gradSq
 apply U.congr_deriv
 simp [qSlope,normal_inv g x base,η,Fin.sum_univ_succ]
 ring
def dW(T:Scalar4)(x:Vec):M:=fun i j=>qSlope T x i*flat i j
theorem actual_W_jet(g:Metric)(hg:Smooth1 g)(T:Scalar4)(x:Vec)(base:g x=η)
 (normal:metricPart g x=0):TensorJetAt (GradNormUp g T) x (dW T x):=by
 intro i j
 have A:=(actual_q_line g hg T x base normal i).fun_mul
   (normal_inverse_line g hg x base normal i i j)
 simpa [dW,GradNormUp,Matrix.smul_apply,smul_eq_mul,normal_inv g x base,←flat_eq] using A
theorem actual_W_div(g:Metric)(hg:Smooth1 g)(T:Scalar4)(x:Vec)(base:g x=η)
 (normal:metricPart g x=0):
 covDiv g (vecCurrent (GradNormUp g T) T) x=
 2*mixedHess (T.d x) (T.h x)+minkNorm (T.d x)*box (T.h x):=by
 rw [actual_normal_div g _ x normal,actual_current_div _ T x _ (actual_W_jet g hg T x base normal),
  GradNorm_contract g T x base]
 simp [dW,qSlope,mixedHess,Fin.sum_univ_succ,flat,δ,sign]
 ring
#print axioms actual_q_line
#print axioms actual_W_jet
#print axioms actual_W_div
end AdS5CFT4.SUSY.CurvedWeyl
