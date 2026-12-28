import AdS5CFT4.Localization.IndexHaarInfiniteLimit

/-! A nonempty real refined N=4 fugacity chamber. For positive
p,q,Y_i<1 and p ≤ Y_0,q ≤ Y_1 the balanced singleton factor has all
winding coefficients in [0,1), and its actual magnitude decays
geometrically. The balance relation is used later to identify the
physical singleton with the checked factor; this mathematical lemma
does not require it. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Real
open scoped Topology
noncomputable section

def realLetter(p q:ℝ)(Y:Fin 3→ℝ)(n:ℕ):ℝ:=
    1-(1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1))/((1-p^(n+1))*(1-q^(n+1)))

theorem power_unit {x:ℝ}(X:0<x∧x<1)(n:ℕ):0<x^(n+1)∧x^(n+1)<1:=
  ⟨pow_pos X.1 _,pow_lt_one₀ X.1.le X.2 (by omega)⟩

theorem pow_le_base {x:ℝ}(X:0<x∧x<1)(n:ℕ):x^(n+1) ≤ x:=by
  rw [pow_succ']
  exact mul_le_of_le_one_right X.1.le (pow_le_one₀ X.1.le X.2.le)

theorem letter_nonneg_lt {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1)(n:ℕ):
    0 ≤ realLetter p q Y n ∧ realLetter p q Y n<1:=by
  have A:=power_unit P n
  have B:=power_unit Q n
  have C:=power_unit (H 0) n
  have D:=power_unit (H 1) n
  have E:=power_unit (H 2) n
  have F:0<(1-p^(n+1))*(1-q^(n+1)):=mul_pos (sub_pos.mpr A.2) (sub_pos.mpr B.2)
  have G:0<(1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1)):=
    mul_pos (mul_pos (sub_pos.mpr C.2) (sub_pos.mpr D.2)) (sub_pos.mpr E.2)
  have U:1-Y 0^(n+1) ≤ 1-p^(n+1):=sub_le_sub_left (pow_le_pow_left₀ P.1.le P0 _) _
  have V:1-Y 1^(n+1) ≤ 1-q^(n+1):=sub_le_sub_left (pow_le_pow_left₀ Q.1.le Q1 _) _
  have L:(1-Y 0^(n+1))*(1-Y 1^(n+1)) ≤ (1-p^(n+1))*(1-q^(n+1)):=
    mul_le_mul U V (sub_nonneg.mpr D.2.le) (sub_nonneg.mpr A.2.le)
  have J:(1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1)) ≤ (1-p^(n+1))*(1-q^(n+1)):=
    (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr C.2.le) (sub_nonneg.mpr D.2.le)) (by linarith [E.1])).trans L
  unfold realLetter
  exact ⟨sub_nonneg.mpr ((div_le_one F).mpr J),sub_lt_self _ (div_pos G F)⟩

theorem letter_bound {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1)(n:ℕ):
    |realLetter p q Y n| ≤ (Y 0^(n+1)+Y 1^(n+1)+Y 2^(n+1))/((1-p)*(1-q)):=by
  rw [abs_of_nonneg (letter_nonneg_lt P Q H P0 Q1 n).1]
  have A:=power_unit P n;have B:=power_unit Q n
  have C:=power_unit (H 0) n;have D:=power_unit (H 1) n;have E:=power_unit (H 2) n
  let den:ℝ:=(1-p^(n+1))*(1-q^(n+1))
  let prod:ℝ:=(1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1))
  have DN:0<den:=mul_pos (sub_pos.mpr A.2) (sub_pos.mpr B.2)
  have DL:(1-p)*(1-q) ≤ den:=
    mul_le_mul (sub_le_sub_left (pow_le_base P n) 1) (sub_le_sub_left (pow_le_base Q n) 1)
      (sub_nonneg.mpr Q.2.le) (sub_nonneg.mpr A.2.le)
  have DU:den ≤ 1:=(mul_le_of_le_one_right (sub_nonneg.mpr A.2.le) (show 1-q^(n+1) ≤ 1 by linarith [B.1])).trans (by linarith [A.1])
  have X:1-prod ≤ Y 0^(n+1)+Y 1^(n+1)+Y 2^(n+1):=by
    have U:(1-Y 0^(n+1))*Y 1^(n+1) ≤ Y 1^(n+1):=
      mul_le_of_le_one_left D.1.le (by linarith [C.1])
    have V:(1-Y 0^(n+1))*(1-Y 1^(n+1)) ≤ 1:=
      (mul_le_of_le_one_right (sub_nonneg.mpr C.2.le) (show 1-Y 1^(n+1) ≤ 1 by linarith [D.1])).trans (by linarith [C.1])
    have W:=mul_le_of_le_one_left E.1.le V
    unfold prod
    linarith only [U,W,show 1-(1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1))=
      Y 0^(n+1)+(1-Y 0^(n+1))*Y 1^(n+1)+(1-Y 0^(n+1))*(1-Y 1^(n+1))*Y 2^(n+1) by ring]
  change 1-prod/den ≤ _
  calc
    _=(den-prod)/den:=by field_simp [DN.ne']
    _ ≤ (1-prod)/den:=div_le_div_of_nonneg_right (sub_le_sub_right DU _) DN.le
    _ ≤ (Y 0^(n+1)+Y 1^(n+1)+Y 2^(n+1))/den:=div_le_div_of_nonneg_right X DN.le
    _ ≤ _:=div_le_div_of_nonneg_left (add_nonneg (add_nonneg C.1.le D.1.le) E.1.le) (mul_pos (sub_pos.mpr P.2) (sub_pos.mpr Q.2)) DL

theorem letter_summable {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1):
    Summable (fun n=>|realLetter p q Y n|):=by
  have A(i:Fin 3):Summable (fun n:ℕ=>Y i^(n+1)):=by
    simp_rw [pow_succ']
    exact (summable_geometric_of_lt_one (H i).1.le (H i).2).mul_left _
  exact Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (letter_bound P Q H P0 Q1)
    ((((A 0).add (A 1)).add (A 2)).div_const _)

theorem real_letter_actual_limit {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1):
    Filter.Tendsto (fun N:ℕ=>fullIndex N (realLetter p q Y)) Filter.atTop (𝓝 (eulerProduct (realLetter p q Y))):=
  actual_confined_real_index _ (letter_summable P Q H P0 Q1) (fun n=>by
    rw [abs_of_nonneg (letter_nonneg_lt P Q H P0 Q1 n).1];exact (letter_nonneg_lt P Q H P0 Q1 n).2)

#print axioms letter_summable
#print axioms real_letter_actual_limit
end
end AdS5CFT4.Localization.IndexHaarStable
