import AdS5CFT4.Moduli.D3RoundFrame
import AdS5CFT4.Moduli.STUStaticRicci
/-! Round S³ correction for independent static log warps.  The actual
unit quaternion frame bracket was measured in D3RoundFrame, not
assumed to be a coordinate frame. This transfers that same bracket
to STU.Ix and recomputes the actual non-coordinate Koszul correction. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set STU.Ix
open scoped BigOperators Topology

def toRound:STU.Ix→Black.Ix
  | t=>Black.Ix.v
  | r=>Black.Ix.r
  | x i=>Black.Ix.x i
def epsRound(k a b:STU.Ix):ℝ:=Global.angular (toRound k) (toRound a) (toRound b)
def bracket(k a b:STU.Ix):ℝ:=2*epsRound k a b
def koszul(U V W:ℝ)(k a b:STU.Ix):ℝ:=STU.sum5 (fun p=>STU.inverse U V W k p/2*
    STU.sum5 (fun l=> -STU.metric U V W a l*bracket l b p+
      STU.metric U V W b l*bracket l p a+STU.metric U V W p l*bracket l a b))
private theorem eps_cycle (i j k:Fin 3):
    AdS4CFT3.OneLoop.Frame.eps i j k=AdS4CFT3.OneLoop.Frame.eps j k i:=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [AdS4CFT3.OneLoop.Frame.eps]
set_option maxHeartbeats 500000 in
theorem actual_koszul(U V W:ℝ)(k a b:STU.Ix):koszul U V W k a b=epsRound k a b:=by
  cases k <;>cases a <;>cases b <;>
    simp [koszul,STU.sum5,STU.inverse,STU.metric,bracket,epsRound,toRound,Global.angular,ite_mul,mul_ite,ite_div,neg_ite]
  all_goals first
    | (rename_i k i j; rw [eps_cycle j k i,eps_cycle k i j]; field_simp [show exp (-2*W)≠0 from (exp_pos _).ne'];rw [←exp_add];ring)
    | (rename_i k i j; fin_cases k <;>fin_cases i <;>fin_cases j <;>
       norm_num [Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps] <;>
       try rw [STU.exp_cancel W] <;> try ring)
  all_goals have E:exp (-(2*W))*exp (2*W)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  all_goals linear_combination E
def connection(U V W:ℝ→ℝ)(r:ℝ)(k a b:STU.Ix):ℝ:=
  STU.christoffel U V W r k a b+koszul (U r) (V r) (W r) k a b
theorem measured_connection(U V W:ℝ→ℝ)(r:ℝ)(k a b:STU.Ix):
    connection U V W r k a b=STU.christoffel U V W r k a b+epsRound k a b:=by
  rw [connection,actual_koszul]
theorem derivative_connection(U V W:ℝ→ℝ)(r:ℝ)(k a b:STU.Ix):
    deriv (fun z=>connection U V W z k a b) r=
     deriv (fun z=>STU.christoffel U V W z k a b) r:=by
  simp_rw [measured_connection]
  exact deriv_add_const _

def ricciFrame(U V W:ℝ→ℝ)(r:ℝ)(i j:STU.Ix):ℝ:=STU.sum5 (fun k=>
    STU.coordD k (fun z=>connection U V W z k j i) r-
    STU.coordD j (fun z=>connection U V W z k k i) r+
    STU.sum5 (fun l=>connection U V W r k k l*connection U V W r l j i-
      connection U V W r k j l*connection U V W r l k i-
      bracket l k j*connection U V W r k l i))
def roundCorrection:STU.Ix→STU.Ix→ℝ
  | x i,x j=>if i=j then 2 else 0
  | _,_=>0

theorem no_angular_radial_deriv(U V W:ℝ→ℝ)(r:ℝ)(k a b d:STU.Ix):
    STU.coordD d (fun z=>connection U V W z k a b) r=
      STU.coordD d (fun z=>STU.christoffel U V W z k a b) r:=by
  simp only [STU.coordD,derivative_connection]

set_option maxHeartbeats 800000 in
private theorem pointwise_correction(U V W du dv dw:ℝ)(i j:STU.Ix):
    STU.sum5 (fun k=>STU.sum5 (fun l=>
      (STU.symbols U V W du dv dw k k l+epsRound k k l)*
      (STU.symbols U V W du dv dw l j i+epsRound l j i)-
      (STU.symbols U V W du dv dw k j l+epsRound k j l)*
      (STU.symbols U V W du dv dw l k i+epsRound l k i)-
      bracket l k j*(STU.symbols U V W du dv dw k l i+epsRound k l i)-
      (STU.symbols U V W du dv dw k k l*STU.symbols U V W du dv dw l i j-
       STU.symbols U V W du dv dw k j l*STU.symbols U V W du dv dw l i k)))=roundCorrection i j:=by
  rcases i with (_|_|i) <;>rcases j with (_|_|j) <;>
    simp [STU.sum5,STU.symbols,epsRound,toRound,Global.angular,bracket,roundCorrection]
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps]
  all_goals try ring

theorem flat_connection_symm(U V W:ℝ→ℝ)(r:ℝ)(k i j:STU.Ix):
    STU.christoffel U V W r k i j=STU.christoffel U V W r k j i:=by
  unfold STU.christoffel
  apply congrArg STU.sum5
  funext p
  have E:(fun z=>STU.metric (U z) (V z) (W z) i j)=fun z=>STU.metric (U z) (V z) (W z) j i:=by
    funext z
    cases i <;>cases j <;>simp [STU.metric,eq_comm]
  rw [E]
  ring

theorem actual_round_correction{U V W:ℝ→ℝ}{r du dv dw:ℝ}
    (u:HasDerivAt U du r)(v:HasDerivAt V dv r)(w:HasDerivAt W dw r)(i j:STU.Ix):
    ricciFrame U V W r i j=STU.ricci U V W r i j+roundCorrection i j:=by
  have C:=pointwise_correction (U r) (V r) (W r) du dv dw i j
  have D(k a b d:STU.Ix):STU.coordD d (fun z=>connection U V W z k a b) r=
      STU.coordD d (fun z=>STU.christoffel U V W z k b a) r:=by
    rw [no_angular_radial_deriv]
    congr 1
    funext z
    exact flat_connection_symm U V W z k a b
  unfold ricciFrame STU.ricci
  simp only [D]
  simp only [measured_connection,STU.genuine_symbols u v w]
  simp only [STU.sum5,Fin.sum_univ_three] at C ⊢
  linear_combination C

#print axioms actual_koszul
#print axioms actual_round_correction
end AdS5CFT4.Moduli.SphereSTUOne
