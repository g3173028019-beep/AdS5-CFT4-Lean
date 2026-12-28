import AdS5CFT4.Gauge.STULongMatterLinearity
/-! Complex linearity of the original physical constrained first
order radial system, keeping all scalar and electric couplings. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def rhsWithMetric(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(s k:ℂ)(a:State15)(d:TripleC):State15:=
  let F:=stateFields s k a
  ![d.u,d.v,d.w,F.b.dr,bAccelPoint M P F d L,
    (F.x 0).dr,xAccelPoint M P F d L 0,(F.x 1).dr,xAccelPoint M P F d L 1,
    (F.q 0).dr,axAccelPoint M P F (Lq 0) 0,(F.q 1).dr,axAccelPoint M P F (Lq 1) 1,
    (F.q 2).dr,axAccelPoint M P F (Lq 2) 2]
theorem rhs_read(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(s k:ℂ)(a:State15):
    stateRHS M B P L Lq s k a=rhsWithMetric M P L Lq s k a (metricAtState M B P s k a):=rfl
def linV {n:ℕ}(aa bb:ℂ)(a b:Fin n→ℂ):Fin n→ℂ:=fun i=>aa*a i+bb*b i
theorem linV_cons {n:ℕ}(aa bb x y:ℂ)(a b:Fin n→ℂ):
    linV aa bb (Matrix.vecCons x a) (Matrix.vecCons y b)=
      Matrix.vecCons (aa*x+bb*y) (linV aa bb a b):=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;>rfl
theorem linV_empty(aa bb:ℂ):
    linV aa bb (![]:Fin 0→ℂ) (![]:Fin 0→ℂ)=![]:=by
  funext i;exact Fin.elim0 i
theorem linear_with_metric(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(s k aa bb:ℂ)(a b:State15)(d e:TripleC):
    rhsWithMetric M P L Lq s k (linState aa bb a b) (linTriple aa bb d e)=
      linState aa bb (rhsWithMetric M P L Lq s k a d) (rhsWithMetric M P L Lq s k b e):=by
  change _=linV aa bb (rhsWithMetric M P L Lq s k a d) (rhsWithMetric M P L Lq s k b e)
  simp only [rhsWithMetric,linV_cons,linV_empty,b_acc_linear,x_acc_linear,q_acc_linear]
  norm_num [stateFields,linState,linTriple]
theorem actual_state_linearity(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(s k aa bb:ℂ)(a b:State15):
    stateRHS M B P L Lq s k (linState aa bb a b)=
      linState aa bb (stateRHS M B P L Lq s k a) (stateRHS M B P L Lq s k b):=by
  simp only [rhs_read,metric_at_state_linear,linear_with_metric]
theorem combo_add(a b:State15):linState 1 1 a b=a+b:=by ext i;simp [linState]
theorem combo_smul(c:ℂ)(a b:State15):linState c 0 a b=c • a:=by ext i;simp [linState,smul_eq_mul]
def stateLin(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(s k:ℂ):State15→ₗ[ℂ]State15 where
  toFun:=stateRHS M B P L Lq s k
  map_add' a b:=by
    have E:=actual_state_linearity M B P L Lq s k 1 1 a b
    simpa only [combo_add] using E
  map_smul' c a:=by
    have E:=actual_state_linearity M B P L Lq s k c 0 a 0
    simpa only [combo_smul,RingHom.id_apply] using E
#print axioms actual_state_linearity
#print axioms stateLin
end AdS5CFT4.Gauge.STULongDual
