import AdS5CFT4.Gauge.CurrentHorizonIndicial
import AdS5CFT4.Gauge.TensorHorizonFormalSeries
/-! Parameter-independent formal continuation for a scalar
regular-singular residual, applied to Maxwell. Reuse old shifted
derivative mathematics; the operator itself and leading compatible
Maxwell data are not inherited from the tensor. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon
open Complex PowerSeries
open scoped PowerSeries
open AdS5CFT4.Gauge.TensorMomentum.Frobenius (indicial indicial_matsubara lowP shifted_deriv_congr)
theorem lower_coeff_congr {m:ℕ}{Y Z:ℂ⟦X⟧}(H:∀r≤m,coeff r Y=coeff r Z)(q κ:ℂ):
    coeff m (lowerOp q κ Y)=coeff m (lowerOp q κ Z):=by
  have A(j:ℕ)(p:2≤j):coeff m (X^j*derivative (derivative Y))=coeff m (X^j*derivative (derivative Z)):=shifted_deriv_congr p H
  have B(j:ℕ)(p:1≤j):coeff m (X^j*derivative Y)=coeff m (X^j*derivative Z):=shifted_deriv_congr p H
  have B1:coeff m (X*derivative Y)=coeff m (X*derivative Z):=by simpa only [pow_one] using B 1 (by norm_num)
  have C1:coeff m (X*Y)=coeff m (X*Z):=by
    simpa only [pow_one,Function.iterate_zero,id_eq] using shifted_deriv_congr (d:=0) (j:=1) (by norm_num) H
  unfold lowerOp lowP lowQ lowR
  simp only [add_mul,sub_mul,mul_assoc,map_add,map_sub,coeff_C_mul]
  rw [A 2 (by norm_num),A 3 (by norm_num),A 4 (by norm_num),A 5 (by norm_num),
      B1,B 2 (by norm_num),B 3 (by norm_num),B 4 (by norm_num),H m le_rfl,C1]
theorem actual_coeff_congr {m:ℕ}{Y Z:ℂ⟦X⟧}(H:∀r≤m+1,coeff r Y=coeff r Z)(q κ:ℂ):
    coeff m (residual q κ Y)=coeff m (residual q κ Z):=by
  rw [residual_coeff,residual_coeff,H (m+1) le_rfl,
       lower_coeff_congr (fun r hr=>H r (hr.trans (Nat.le_succ m))) q κ]
theorem residual_add(q κ:ℂ)(Y Z:ℂ⟦X⟧):
    residual q κ (Y+Z)=residual q κ Y+residual q κ Z:=by
  unfold residual lowerOp; simp only [map_add,mul_add];ring
theorem lower_zero(q κ:ℂ):lowerOp q κ 0=0:=by unfold lowerOp;simp
theorem actual_next {m r:ℕ}(h:r≤m)(q κ c:ℂ):
    coeff r (residual q κ (monomial (m+1) c))=
      if r=m then indicial q m*c else 0:=by
  have E:∀j≤r,coeff j (monomial (m+1) c)=coeff j (0:ℂ⟦X⟧):=by
    intro j hj
    rw [coeff_monomial,if_neg (show j≠m+1 by omega),map_zero]
  rw [residual_coeff,lower_coeff_congr E q κ,lower_zero,map_zero,add_zero,coeff_monomial]
  by_cases e:r=m
  · subst r;simp
  · have n:r+1≠m+1:=by omega
    simp [n,e]

/- Formal lifting for any linear row with these exact coefficient
properties. This is general power-series mathematics, reusable in
other selected channels; it does not encode a physical background. -/
namespace Generic
def stepTower (op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧):ℕ→ℂ⟦X⟧
  | 0 =>Y0
  | d+1 =>let Y:=stepTower op p n Y0 d
    Y+monomial (n+d+1) (-coeff (n+d) (op Y)/p (n+d))
theorem stable1(op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧){d r:ℕ}(h:r≤n+d):
    coeff r (stepTower op p n Y0 (d+1))=coeff r (stepTower op p n Y0 d):=by
  rw [stepTower,map_add,coeff_monomial,if_neg (show r≠n+d+1 by omega),add_zero]
theorem stable(op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧){r d t:ℕ}(h:r≤n+d):
    coeff r (stepTower op p n Y0 (d+t))=coeff r (stepTower op p n Y0 d):=by
  induction t with
  | zero =>simp
  | succ t IH =>exact (stable1 op p n Y0 (d:=d+t) (r:=r) (by omega)).trans IH
theorem good(op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧)
    (oa:∀Y Z,op (Y+Z)=op Y+op Z)
    (next:∀m r:ℕ,r≤m→∀c:ℂ,coeff r (op (monomial (m+1) c))=if r=m then p m*c else 0)
    (nonzero:∀m≥n,p m≠0)(initial:∀r<n,coeff r (op Y0)=0)(d:ℕ):
    ∀r<n+d,coeff r (op (stepTower op p n Y0 d))=0:=by
  induction d with
  | zero =>simpa [stepTower] using initial
  | succ d IH =>
    intro r hr
    have hz:r≤n+d:=by omega
    have nz:=nonzero (n+d) (by omega)
    rw [stepTower,oa,map_add,next _ _ hz]
    by_cases e:r=n+d
    · subst r;rw [if_pos rfl];field_simp [nz];ring
    · rw [if_neg e,add_zero];exact IH r (lt_of_le_of_ne hz e)
def tower(op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧):ℂ⟦X⟧:=
  PowerSeries.mk (fun r=>coeff r (stepTower op p n Y0 r))
theorem tower_coeff(op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧){r d:ℕ}(h:r≤d):
    coeff r (tower op p n Y0)=coeff r (stepTower op p n Y0 d):=by
  unfold tower;rw [coeff_mk]
  have H:=stable op p n Y0 (d:=r) (r:=r) (t:=d-r) (by omega)
  rw [show r+(d-r)=d by omega] at H
  exact H.symm
theorem lift(op:ℂ⟦X⟧→ℂ⟦X⟧)(p:ℕ→ℂ)(n:ℕ)(Y0:ℂ⟦X⟧)
    (oa:∀Y Z,op (Y+Z)=op Y+op Z)
    (next:∀m r:ℕ,r≤m→∀c:ℂ,coeff r (op (monomial (m+1) c))=if r=m then p m*c else 0)
    (sameRows:∀m Y Z,(∀r≤m+1,coeff r Y=coeff r Z)→coeff m (op Y)=coeff m (op Z))
    (nonzero:∀m≥n,p m≠0)(initial:∀r<n,coeff r (op Y0)=0):
    ∃Y,op Y=0 ∧ ∀r≤n,coeff r Y=coeff r Y0:=by
  refine ⟨tower op p n Y0,?_,?_⟩
  · ext m
    have E:∀r≤m+1,coeff r (tower op p n Y0)=coeff r (stepTower op p n Y0 (m+1)):=
      fun r hr=>tower_coeff op p n Y0 hr
    rw [sameRows _ _ _ E,map_zero]
    exact good op p n Y0 oa next nonzero initial (m+1) m (by omega)
  · intro r hr
    unfold tower;rw [coeff_mk]
    have E:=stable op p n Y0 (d:=0) (r:=r) (t:=r) (by omega)
    simpa [stepTower] using E
end Generic

theorem actual_lift(n:ℕ)(κ:ℂ)(Y0:ℂ⟦X⟧)
    (initial:∀r<n,coeff r (residual (horizonQ n) κ Y0)=0):
    ∃Y:ℂ⟦X⟧,residual (horizonQ n) κ Y=0∧∀r≤n,coeff r Y=coeff r Y0:=by
  apply Generic.lift _ (indicial (horizonQ n)) n Y0 (residual_add _ _)
  · intro m r hr c;exact actual_next hr _ _ _
  · intro m Y Z H;exact actual_coeff_congr H _ _
  · intro m hm E
    have F: m+1=n:=(indicial_matsubara n m).mp E
    omega
  · exact initial
#print axioms Generic.lift
#print axioms actual_lift
end AdS5CFT4.Gauge.CurrentHorizon
