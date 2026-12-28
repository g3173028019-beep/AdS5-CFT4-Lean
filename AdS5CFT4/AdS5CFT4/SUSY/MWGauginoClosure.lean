import AdS5CFT4.SUSY.MWGauginoBracket

/-! Actual selected classical on-shell gaugino closure from the
verified chiral trilinear Fierz identity. All D_iψ are arbitrary
independent positive-Weyl covariant spinor jets, including the
internal scalar commutator jets in the dimensional reduction.
No auxiliary off-shell fields or interacting quantum operator
definition is assumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWGaugino
open IIBSpin ClassicalSYM MWFierz

def vOp(ε η w:V32):V32:=∑j:I10,(sig10 j*vectorBil ε η j) • (g10 j*ᵥ w)
lemma inner_Fierz {ε η w:V32}(he:chirality*ᵥ ε=ε)(hn:chirality*ᵥ η=η)(hw:chirality*ᵥ w=w):
 inner ε η w+inner η ε w= -(vOp ε η w):=by
 have H:=full_Fierz he hn hw
 have E:fullTri ε η w=inner ε η w+inner η ε w+vOp ε η w:=by
  unfold fullTri inner vOp
  simp only [smul_add,smul_smul,Finset.sum_add_distrib]
 rw [E] at H
 exact eq_neg_of_add_eq_zero_left H

lemma move_gamma(i j:I10)(w:V32):
 -((g10 i*g10 j)*ᵥ w)=((g10 j*g10 i)*ᵥ w)-(2*metric i j) • w:=by
 have E:=metric_cliff i j
 have H:g10 i*g10 j=(2*metric i j) • (1:M32)-g10 j*g10 i:=eq_sub_of_add_eq E
 rw [H,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,neg_sub]
lemma vOp_metric(ε η w:V32)(i j:I10):
 (sig10 j*vectorBil ε η j) • ((2*metric i j) • w)=if i=j then (2*vectorBil ε η i) • w else 0:=by
 by_cases h:i=j
 · subst j
   rw [metric,if_pos rfl,if_pos rfl,smul_smul]
   have E:sig10 i*vectorBil ε η i*(2*sig10 i)=2*vectorBil ε η i:=by
    rw [show sig10 i*vectorBil ε η i*(2*sig10 i)=(sig10 i*sig10 i)*(2*vectorBil ε η i) by ring,sig_sq,one_mul]
   rw [E]
 · rw [metric,if_neg h,mul_zero,zero_smul,smul_zero,if_neg h]
lemma one_move(ε η w:V32)(i:I10):
 -(g10 i*ᵥ vOp ε η w)=
 (∑j:I10,(sig10 j*vectorBil ε η j) • ((g10 j*g10 i)*ᵥ w))+
 velocity ε η i • w:=by
 unfold vOp
 simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec,←Finset.sum_neg_distrib,←smul_neg]
 simp_rw [move_gamma,smul_sub,Finset.sum_sub_distrib,vOp_metric]
 simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [sub_eq_add_neg,←neg_smul,velocity,neg_mul]
lemma moving_sum(ε η:V32)(D:Jets):
 -(∑i:I10,g10 i*ᵥ vOp ε η (D i))=vOp ε η (dirac D)+∑i:I10,velocity ε η i • D i:=by
 rw [←Finset.sum_neg_distrib]
 simp_rw [one_move,Finset.sum_add_distrib]
 have H:(∑i:I10,∑j:I10,(sig10 j*vectorBil ε η j) • ((g10 j*g10 i)*ᵥ D i))=vOp ε η (dirac D):=by
  rw [Finset.sum_comm]
  unfold vOp dirac
  simp only [Matrix.mulVec_sum,Matrix.mulVec_mulVec,Finset.smul_sum]
 rw [H]

/-- The precise classical off-shell remainder is proportional
to the genuine Dirac equation. Its on-shell vanishing is then
an algebraic inference from the original first jets. -/
theorem gaugino_remainder {ε η:V32}(he:chirality*ᵥ ε=ε)(hn:chirality*ᵥ η=η)
 (D:Jets)(hd:∀i,chirality*ᵥ D i=D i):bracket ε η D=
 (∑i:I10,velocity ε η i • D i)+
 (vOp ε η (dirac D)-(bil η (dirac D) chargeC) • ε-(bil ε (dirac D) chargeC) • η):=by
 unfold bracket
 rw [one_split,one_split]
 calc
  _=(∑i:I10,g10 i*ᵥ (inner ε η (D i)+inner η ε (D i)))-
      (bil η (dirac D) chargeC) • ε-(bil ε (dirac D) chargeC) • η:=by
   simp only [Matrix.mulVec_add,Finset.sum_add_distrib]
   abel
  _=-(∑i:I10,g10 i*ᵥ vOp ε η (D i))-
      (bil η (dirac D) chargeC) • ε-(bil ε (dirac D) chargeC) • η:=by
   simp_rw [inner_Fierz he hn (hd _),Matrix.mulVec_neg,Finset.sum_neg_distrib]
  _=_:=by rw [moving_sum];abel

theorem actual_on_shell {ε η:V32}(he:chirality*ᵥ ε=ε)(hn:chirality*ᵥ η=η)
 (D:Jets)(hd:∀i,chirality*ᵥ D i=D i)(eqn:dirac D=0):
 bracket ε η D=∑i:I10,velocity ε η i • D i:=by
 rw [gaugino_remainder he hn D hd,eqn]
 simp [vOp,bil]
lemma oneChange_actual(ε η:V32)(D:Jets)(s:S32):
 oneChange ε η D s=deltaGaugino ε (fChange η D) s:=by
 unfold oneChange deltaGaugino
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 ring
theorem actual_bracket_on_shell {ε η:V32}(he:chirality*ᵥ ε=ε)(hn:chirality*ᵥ η=η)
 (D:Jets)(hd:∀i,chirality*ᵥ D i=D i)(eqn:dirac D=0)(s:S32):
 deltaGaugino ε (fChange η D) s+deltaGaugino η (fChange ε D) s=
 (∑i:I10,velocity ε η i • D i) s:=by
 rw [←oneChange_actual,←oneChange_actual]
 exact congrFun (actual_on_shell he hn D hd eqn) s
#print axioms gaugino_remainder
#print axioms actual_on_shell
#print axioms actual_bracket_on_shell
end AdS5CFT4.SUSY.MWGaugino
