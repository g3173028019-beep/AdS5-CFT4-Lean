import AdS5CFT4.Gauge.STULongFuchsMatter
/-! Complete fifteen-component regular-singular state, with the
six actual matter derivative numerators and the three actual
metric constraint numerators. This is the original physical
state after a diagonal Frobenius rescaling. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def weight(i:Fin 15):ℤ:=
  if i=1∨i=2 then 1 else if i=4∨i=6∨i=8∨i=10∨i=12∨i=14 then -1 else 0
def horNumerator(J:HorCoeff)(x s k:ℂ)(a:State15):State15:=
  let F:=stateFields s k a
  let d:=horMetric J x s k a
  ![d.u,d.v,d.w,F.b.dr,horBAccel J x F d,
    (F.x 0).dr,horXAccel J x F d 0,(F.x 1).dr,horXAccel J x F d 1,
    (F.q 0).dr,horQAccel J x F 0,(F.q 1).dr,horQAccel J x F 1,
    (F.q 2).dr,horQAccel J x F 2]
def horRHS(J:HorCoeff)(x s k ν:ℂ)(a:State15):State15:=
  fun i=>horNumerator J x s k a i-(ν+(weight i:ℂ))*a i
theorem hor_state_read(x:ℂ)(hx:x≠0)(a:State15)(i:Fin 15):
    horToStatic x a i=x^(weight i)*a i:=by
  fin_cases i <;>norm_num [horToStatic,weight] <;>ring
-- Split off the Cramer metric before simplifying the finite vector.
def horNumWithD(J:HorCoeff)(x s k:ℂ)(a:State15)(d:TripleC):State15:=
  let F:=stateFields s k a
  ![d.u,d.v,d.w,F.b.dr,horBAccel J x F d,
    (F.x 0).dr,horXAccel J x F d 0,(F.x 1).dr,horXAccel J x F d 1,
    (F.q 0).dr,horQAccel J x F 0,(F.q 1).dr,horQAccel J x F 1,
    (F.q 2).dr,horQAccel J x F 2]
theorem horNum_read(J:HorCoeff)(x s k:ℂ)(a:State15):
    horNumerator J x s k a=horNumWithD J x s k a (horMetric J x s k a):=rfl
def mulV {n:ℕ}(a b:Fin n→ℂ):Fin n→ℂ:=fun i=>a i*b i
theorem mulV_cons {n:ℕ}(x y:ℂ)(a b:Fin n→ℂ):
    mulV (Matrix.vecCons x a) (Matrix.vecCons y b)=Matrix.vecCons (x*y) (mulV a b):=by
  funext i;refine Fin.cases ?_ (fun j=>?_) i <;>rfl
theorem mulV_empty:mulV (![]:Fin 0→ℂ) (![]:Fin 0→ℂ)=![]:=by
  funext i;exact Fin.elim0 i
def numeratorScale(x:ℂ):State15:=![x,1,1,x,x^2,x,x^2,x,x^2,x,x^2,x,x^2,x,x^2]
theorem numerator_weight(x:ℂ)(i:Fin 15):numeratorScale x i=x^(1-weight i):=by
  fin_cases i <;>norm_num [numeratorScale,weight]
theorem hor_scaled_vector(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)(a:State15)(d:TripleC):
    horNumWithD (horFromStatic M B P L Lq x) x s k a (horScaleD x d)=
      mulV (numeratorScale x) (rhsWithMetric M P L Lq s k (horToStatic x a) d):=by
  simp only [horNumWithD,rhsWithMetric,numeratorScale,mulV_cons,mulV_empty,true_hor_bacc _ _ _ _ _ _ _ _ hx,
    true_hor_xacc _ _ _ _ _ _ _ _ hx,true_hor_qacc _ _ _ _ _ _ _ _ hx]
  norm_num [horScaleD,stateFields,horToStatic,hx]
  have H (z:ℂ):z=x*(z/x):=by field_simp [hx]
  exact ⟨H _,H _,H _,H _,H _,H _⟩
theorem hor_scaled_rows(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)(a:State15)(d:TripleC)(i:Fin 15):
    horNumWithD (horFromStatic M B P L Lq x) x s k a (horScaleD x d) i=
      x^(1-weight i)*rhsWithMetric M P L Lq s k (horToStatic x a) d i:=by
  rw [hor_scaled_vector _ _ _ _ _ _ _ _ hx]
  unfold mulV;rw [numerator_weight]
theorem hor_true_rhs(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k ν:ℂ)(hx:x≠0)
    (nd:conDet M B s (Complex.I*k)≠0)(a:State15)(i:Fin 15):
    horRHS (horFromStatic M B P L Lq x) x s k ν a i=
      x^(1-weight i)*stateRHS M B P L Lq s k (horToStatic x a) i-(ν+(weight i:ℂ))*a i:=by
  unfold horRHS
  rw [horNum_read,true_hor_metric M B P L Lq x s k hx nd,hor_scaled_rows _ _ _ _ _ _ _ _ hx,rhs_read]
#print axioms hor_state_read
#print axioms hor_true_rhs
end AdS5CFT4.Gauge.STULongDual
