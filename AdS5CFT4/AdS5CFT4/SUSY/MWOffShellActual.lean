import AdS5CFT4.SUSY.MWOffShellBilinear
/-! A concrete original real MW off-shell jet counterexample.
The unmodified Yang-Mills connection odd bracket is a translation
plus gauge-covariant derivative; its gaugino partner has the
explicit nonzero Dirac remainder on the selected first jet.
This is not a prohibition on adding auxiliaries. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWOffShell
open IIBSpin ClassicalSYM MWGaugino SchurKK
def selectedJet:Jets:=fun i=>if i=timeIdx then d else 0
lemma jet_chiral(i:I10):chirality*ᵥ selectedJet i=selectedJet i:=by
 unfold selectedJet
 split
 · exact jet_pos
 · simp
lemma jet_majorana(i:I10):majoranaC (selectedJet i)=selectedJet i:=by
 unfold selectedJet
 split
 · exact real_d
 · have H:conjV (0:V32)=0:=by ext p;simp [conjV]
   simp [majoranaC,H]
lemma actual_dirac:MWGaugino.dirac selectedJet=g10 timeIdx*ᵥ d:=by
 unfold MWGaugino.dirac
 have H(i:I10):g10 i*ᵥ selectedJet i=if i=timeIdx then g10 timeIdx*ᵥ d else 0:=by
  by_cases h:i=timeIdx
  · subst i;simp [selectedJet]
  · simp [selectedJet,h]
 simp_rw [H]
 simp
lemma actual_bil_dirac:bil e (MWGaugino.dirac selectedJet) chargeC=0:=by
 rw [actual_dirac,bil,Matrix.mulVec_mulVec]
 exact actual_orthogonal
lemma tau4_u0:τ 4*ᵥ u0= -u0:=by
 rw [show (4:Fin 5)=Fin.last 4 from rfl,τ_last,Matrix.neg_mulVec]
 ext p;rcases p with p|p <;>fin_cases p <;>
 norm_num [Γ,radial,u0,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Pi.single_apply]
lemma tau4_u1:τ 4*ᵥ u1= -u1:=by
 rw [show (4:Fin 5)=Fin.last 4 from rfl,τ_last,Matrix.neg_mulVec]
 ext p;rcases p with p|p <;>fin_cases p <;>
 norm_num [Γ,radial,u1,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Pi.single_apply]
lemma adS_time_d:aK (ga 0)*ᵥ d16=(-Complex.I) • d16:=by
 rw [d16,Matrix.mulVec_sub,aK_tensor,aK_tensor,u0_ga,u1_ga,tens_linear,tens_linear,smul_sub]
lemma sphere_last_d:sK (τ 4)*ᵥ d16= -d16:=by
 rw [d16,Matrix.mulVec_sub,sK_tensor,sK_tensor,tau4_u0,tau4_u1,tens_negL,tens_negL]
 abel
lemma right_smul'(z:ℂ)(w:V16):right (z • w)=z • right w:=by
 ext i;cases i <;>simp [right]
lemma oddS_right16(A:M)(w:V16):oddS A*ᵥ right w=left (Complex.I • (sK A*ᵥ w)):=by
 ext i;rcases i with i|i <;>simp [oddS,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro a _;ring
lemma gamma_time_time:g10 timeIdx*ᵥ (g10 timeIdx*ᵥ d)= -d:=by
 rw [Matrix.mulVec_mulVec,g10_sq]
 rw [show sig10 timeIdx=(-1:ℂ) from rfl,neg_one_smul,Matrix.neg_mulVec,Matrix.one_mulVec]
lemma gamma_sphere_time:g10 (.inr 4)*ᵥ (g10 timeIdx*ᵥ d)= -d:=by
 change oddS (τ 4)*ᵥ (oddA (ga 0)*ᵥ left d16)= -left d16
 rw [oddA_left_vec,adS_time_d,oddS_right16,Matrix.mulVec_smul,sphere_last_d,smul_smul]
 have H:Complex.I*(-Complex.I)=1:=by rw [mul_neg,Complex.I_mul_I,neg_neg]
 rw [H,one_smul,left_neg]
lemma vOp_selected:
 vOp e e (MWGaugino.dirac selectedJet)= (4:ℂ) • d:=by
 rw [actual_dirac]
 let w:=g10 timeIdx*ᵥ d
 change vOp e e w=_
 have R(j:I10):(sig10 j*vectorBil e e j) • (g10 j*ᵥ w)=
   (if j=timeIdx then (-2:ℂ) • (g10 timeIdx*ᵥ w) else 0)+
   (if j=(Sum.inr 4:I10) then (-2:ℂ) • (g10 (.inr 4)*ᵥ w) else 0):=by
  rw [actual_translation_vector]
  by_cases h:j=timeIdx
  · subst j
    have E:timeIdx≠(Sum.inr 4:I10):=by decide
    norm_num [sig10,timeIdx,E]
  · by_cases k:j=(Sum.inr 4:I10)
    · subst j;norm_num [sig10,timeIdx]
    · simp [h,k]
 unfold vOp
 simp_rw [R,Finset.sum_add_distrib]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 change (-2:ℂ) • (g10 timeIdx*ᵥ (g10 timeIdx*ᵥ d))+(-2:ℂ) • (g10 (.inr 4)*ᵥ (g10 timeIdx*ᵥ d))=_
 rw [gamma_time_time,gamma_sphere_time,smul_neg]
 have E: -((-2:ℂ) • d)=(2:ℂ) • d:=by rw [←neg_smul];norm_num
 rw [E,←add_smul]
 norm_num
theorem actual_nonzero_remainder:
 bracket e e selectedJet= (∑i:I10,velocity e e i • selectedJet i)+(4:ℂ) • d:=by
 rw [gaugino_remainder eps_pos eps_pos selectedJet jet_chiral,vOp_selected,actual_bil_dirac,zero_smul,sub_zero,sub_zero]
theorem actual_offshell_failure:
 bracket e e selectedJet≠(∑i:I10,velocity e e i • selectedJet i):=by
 rw [actual_nonzero_remainder]
 intro E
 have H:(4:ℂ) • d=0:=add_eq_left.mp E
 exact (smul_eq_zero.mp H).elim (by norm_num) d_nonzero
#print axioms jet_majorana
#print axioms vOp_selected
#print axioms actual_nonzero_remainder
#print axioms actual_offshell_failure
end AdS5CFT4.SUSY.MWOffShell
