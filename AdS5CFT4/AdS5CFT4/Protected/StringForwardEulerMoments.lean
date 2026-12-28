import AdS5CFT4.Protected.StringForwardEulerPhysical
noncomputable section
namespace AdS5CFT4.Protected.StringForward
open Real Filter Set Finset
open scoped Topology
open AdS5CFT4.Localization.VirasoroEuler AdS5CFT4.Localization.VirasoroLowEnergy
open AdS5CFT4.Localization.IIBR4Constant (zeta)
def atom(x:ℝ)(j m:ℕ):ℝ:=2/p j^3*(x^2/p j^2)^m
lemma ratio_band {x:ℝ}(hx:|x|≤1/4)(j:ℕ):0≤x^2/p j^2 ∧ x^2/p j^2<1:=by
 have B:=abs_le.mp (scaled_box hx j)
 have H:(x/p j)^2≤1/16:=by nlinarith only [mul_nonneg (show 0≤1/4-x/p j by linarith) (show 0≤x/p j+1/4 by linarith)]
 rw [←div_pow];exact ⟨sq_nonneg _,by linarith⟩
lemma atom_row {x:ℝ}(hx:|x|≤1/4)(j:ℕ):HasSum (atom x j) (pole x j):=by
 have H:=((hasSum_geometric_of_lt_one (ratio_band hx j).1 (ratio_band hx j).2).mul_left (2/p j^3))
 have P:p j^2-x^2≠0:=by
  intro h
  have E:x^2/p j^2=1:=by field_simp [(p_positive j).ne'];linarith
  exact (ne_of_lt (ratio_band hx j).2) E
 convert H using 1 <;> first | rfl | (unfold pole;field_simp [(p_positive j).ne',P,sub_ne_zero.mpr (ne_of_gt (ratio_band hx j).2)] <;>ring)
lemma atom_column(x:ℝ)(m:ℕ):HasSum (fun j=>atom x j m) (2*x^(2*m)*zeta (2*m+3)):=by
 have H:1<2*m+3:=by omega
 convert ((spectrum H).mul_left (2*x^(2*m))) using 1
 funext j;unfold atom;rw [pow_mul,div_pow,←pow_mul];rw [show 2*m+3=3+2*m by omega,pow_add];ring
private theorem tsum_commute(f:ℕ→ℕ→ℝ)(P:Summable (fun p:ℕ×ℕ=>f p.1 p.2)):
 (∑'j,∑'m,f j m)=∑'m,∑'j,f j m:=P.tsum_comm.symm
theorem exact_moments {x:ℝ}(hx:|x|≤1/4):(∑'j,pole x j)=∑'m,2*x^(2*m)*zeta (2*m+3):=by
 have S:Summable (pole x):=(row_summable hx (by norm_num:|(0:ℝ)|≤1/4)).congr (fun j=>row_zero x j)
 have U:Summable (fun p:ℕ×ℕ=>atom x p.1 p.2):=(summable_prod_of_nonneg (fun q=>by unfold atom;positivity [p_positive q.1])).2 ⟨fun j=>(atom_row hx j).summable,by simp_rw [(atom_row hx _).tsum_eq];exact S⟩
 have E:=tsum_commute (atom x) U
 simp_rw [(atom_row hx _).tsum_eq,(atom_column x _).tsum_eq] at E
 exact E
#print axioms exact_moments
end AdS5CFT4.Protected.StringForward
