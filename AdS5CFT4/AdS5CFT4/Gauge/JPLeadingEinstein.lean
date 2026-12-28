import AdS5CFT4.Gauge.JPLeadingCartan
/-! Original Einstein equation of the frozen leading radial FG
geometry. Each of the four Lorentzian fiber equations and radial
constraint are independently checked by actual Ricci contraction.
The JP s-dependence is fixed in the input family (including its
linear relation), not an all-branch uniqueness theorem for the full
coupled large-time PDE. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Finset
open scoped BigOperators
def Ric(q dq:Rates)(a b:I):ℝ:=∑j:I,sign j*diagCurv q dq j a j b
theorem Ric_diag(q dq:Rates)(a b:I):Ric q dq a b=if a=b then sign a*∑j:I,sectionK q dq j a else 0:=by
  classical
  unfold Ric
  split_ifs with h
  · subst b
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases H:j=a
    · subst j
      cases a <;>simp [diagCurv,AdS5CFT4.Localization.BlackStringCartan.diagonal,sectionK,AdS5CFT4.Localization.BlackStringCartan.sectionK]
    · unfold diagCurv
      simp [AdS5CFT4.Localization.BlackStringCartan.diagonal,H,Ne.symm H,mul_assoc,←mul_assoc,sign_sq]
  · apply sum_eq_zero
    intro j _
    unfold diagCurv
    simp [AdS5CFT4.Localization.BlackStringCartan.diagonal,h]
    by_cases H:j=b <;>simp_all
theorem true_sumH {s x:ℝ}(xp:0<x)(x1:x<1):∑i:Fin 4,H s x i= -4*(1+x^2)/(1-x^2):=by
  have E:=sum_w s
  unfold H
  norm_num [Fin.sum_univ_succ] at E ⊢
  field_simp [show 1-x^2≠0 by nlinarith]
  linear_combination x*E
theorem fiber_Einstein {s x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    DH s x i+H s x i*(∑j:Fin 4,H s x j)=4:=by
  rw [true_sumH xp x1]
  unfold DH H
  field_simp [show 1-x^2≠0 by nlinarith]
  ring
theorem radial_Einstein {s x:ℝ}(xp:0<x)(x1:x<1):
    (∑i:Fin 4,(DH s x i+H s x i^2))=4:=by
  have E:=sum_w s
  have F:=sum_w2 s
  unfold DH H
  norm_num [Fin.sum_univ_succ] at E F ⊢
  field_simp [show 1-x^2≠0 by nlinarith]
  linear_combination x^2*F+(2*x+2*x^3)*E
theorem contracted_fiber(q dq:Rates)(i:Fin 4):
    (∑j:I,sectionK q dq j (some i))= -dq i-q i*(∑k:Fin 4,q k):=by
  unfold sectionK
  rw [Fintype.sum_option]
  simp only [AdS5CFT4.Localization.BlackStringCartan.sectionK]
  have E:(∑j:Fin 4,(if j=i then 0 else -q j*q i))=
      (∑j:Fin 4,(-q i*q j))+q i^2:=by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have T:(∑j ∈ (Finset.univ : Finset (Fin 4)).erase i,(if j=i then 0 else -q j*q i))=
           ∑j ∈ (Finset.univ : Finset (Fin 4)).erase i,(-q i*q j):=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
      ring
    rw [T];ring
  rw [E,←Finset.mul_sum]
  ring
theorem actual_ricci_Einstein {s x:ℝ}(xp:0<x)(x1:x<1)(a b:I):
    (∑j:I,sign j*actualRiemann s x j a j b)=-4*(if a=b then sign a else 0):=by
  simp_rw [metric_riemann xp x1]
  change Ric (H s x) (DH s x) a b=_
  rw [Ric_diag]
  split_ifs with h
  · subst b
    cases a with
    | none=>
      unfold sectionK
      rw [Fintype.sum_option]
      simp [AdS5CFT4.Localization.BlackStringCartan.sectionK,sign]
      have E:=radial_Einstein (s:=s) xp x1
      rw [Finset.sum_add_distrib] at E
      linarith
    | some i=>
      rw [contracted_fiber]
      linear_combination -sign (some i)*fiber_Einstein (s:=s) xp x1 i
  · ring
#print axioms actual_ricci_Einstein
end AdS5CFT4.Gauge.JP
