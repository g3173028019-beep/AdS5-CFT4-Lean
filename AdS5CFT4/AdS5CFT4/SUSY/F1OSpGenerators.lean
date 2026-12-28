import AdS5CFT4.SUSY.F1OSpPhysical
/-! Actual F1 sheet seed identification and selected bosonic
generators: the two AdS₂ Clifford tangent generators and their
commutator, transverse spatial rotations, and all ten sphere
little-group bivectors at the fixed S⁵ point. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK RankWall

theorem whole_sheet_odd{L:ℝ}(hL:0<L)(B:M):
 (∀t z:ℝ,0<z→f1κ L z (packed (pack B) (f1x t) z)=packed (pack B) (f1x t) z)↔oddCond B:=by
 rw [f1_actual_projection_iff hL,exact_physical_odd]

def parity(i:Fin 5):ℂ:=if i=0∨i=4 then 1 else -1
lemma lower_mbar(i:Fin 5):mbar (gLower i)=signA i • gLower i:=by
 unfold gLower
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),mbar_smul,mbar_ga]
 have E:star (algebraMap ℝ ℂ (η i))=algebraMap ℝ ℂ (η i):=by
  change star (η i:ℂ)=(η i:ℂ);simp
 rw [E,smul_smul,smul_smul,mul_comm]
lemma JA_anticomm(i:Fin 5)(h:i≠2):JA*gLower i= -(gLower i*JA):=by
 unfold JA gLower
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [ga_anti_wall 2 i h.symm,smul_neg,mul_comm (-Complex.I)]
lemma actual_gamma_grade(i:Fin 5):JA*mbar (gLower i)=parity i • (gLower i*JA):=by
 rw [lower_mbar,Matrix.mul_smul]
 by_cases h:i=2
 · subst i
   unfold JA gLower
   simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_mul_assoc,mul_smul_comm,smul_smul]
   norm_num [signA,parity,η,Complex.I_mul_I]
 · rw [JA_anticomm i h,smul_neg,←neg_smul]
   have E:-signA i=parity i:=by
    fin_cases i <;>norm_num at h <;>norm_num [signA,parity]
   rw [E]
lemma parity_sq(i:Fin 5):parity i*parity i=1:=by unfold parity;split <;>ring
lemma gamma_pair_carry(i j:Fin 5)(h:parity i=parity j):carry JA JA (gLower i*gLower j):=by
 unfold carry
 rw [mbar_mul,←mul_assoc,actual_gamma_grade,smul_mul_assoc,mul_assoc,actual_gamma_grade,
     mul_smul_comm,smul_smul,h,parity_sq,one_smul,←mul_assoc]
lemma gamma_pair_skew(i j:Fin 5)(h:i≠j): (gLower i*gLower j)ᴴ*diracH+diracH*(gLower i*gLower j)=0:=by
 have H:gLower j*gLower i= -(gLower i*gLower j):=by
  have E:=lower_cliff j i
  rw [if_neg h.symm] at E
  exact eq_neg_of_add_eq_zero_left E
 calc
  _=(gLower j)ᴴ*((gLower i)ᴴ*diracH)+diracH*(gLower i*gLower j):=by rw [Matrix.conjTranspose_mul,mul_assoc]
  _=diracH*(gLower j*gLower i)+diracH*(gLower i*gLower j):=by
   rw [lower_adjoint,mul_neg,←mul_assoc,lower_adjoint,neg_mul,neg_neg,mul_assoc]
  _=0:=by rw [H,mul_neg,neg_add_cancel]

theorem line_tangent(i:Fin 5)(h:i=0∨i=4):evenCond (gLower i) 0:=by
 refine ⟨?_,by simp [carry,mbar_zero],?_,by simp⟩
 · unfold carry
   simpa [parity,h] using actual_gamma_grade i
 · rw [lower_adjoint,neg_add_cancel]
theorem same_grade_bivector(i j:Fin 5)(h:i≠j)(p:parity i=parity j):
 evenCond (gLower i*gLower j) 0:=
 ⟨gamma_pair_carry i j p,by simp [carry,mbar_zero],gamma_pair_skew i j h,by simp⟩

lemma tau_move(i j:Fin 5):
 τ i*τ j=(if i=j then (1:ℂ) else -1) • (τ j*τ i):=by
 by_cases h:i=j
 · subst j;simp
 · rw [if_neg h,tau_anti_wall i j h,neg_one_smul]
lemma move_three(A B C X:M)(a b c:ℂ)(ha:A*X=a • (X*A))
 (hb:B*X=b • (X*B))(hc:C*X=c • (X*C)):
 (A*B*C)*X=(a*b*c) • (X*(A*B*C)):=by
 rw [mul_assoc (A*B) C X,hc,Matrix.mul_smul,mul_assoc A B (X*C),←mul_assoc B X C,hb,
  Matrix.smul_mul,Matrix.mul_smul,smul_smul,←mul_assoc A (X*B) C,←mul_assoc A X B,ha,
  Matrix.smul_mul,Matrix.smul_mul,smul_smul]
 rw [←mul_assoc X (A*B) C,←mul_assoc X A B,show c*b*a=a*b*c by ring]
lemma tau_quaternion(i:Fin 5):carry JS JS (τ i):=by
 unfold carry
 rw [mbar_tau,Matrix.mul_smul,JS,move_three _ _ _ _ _ _ _ (tau_move 1 i) (tau_move 3 i) (tau_move 4 i),smul_smul]
 have E:signTau i*((if (1:Fin 5)=i then (1:ℂ) else -1)*(if (3:Fin 5)=i then 1 else -1)*
      (if (4:Fin 5)=i then 1 else -1))=1:=by fin_cases i <;>norm_num [signTau]
 rw [E,one_smul]
lemma gamma_star(i:Fin 5):(Γ i)ᴴ=Γ i:=by
 fin_cases i <;>ext a b <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [Γ,radial,off,fourth,sig,pauli,Matrix.fromBlocks,Matrix.conjTranspose_apply,Complex.I_mul_I]
lemma tau_star(i:Fin 5):(τ i)ᴴ=τ i:=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [τ_last,Matrix.conjTranspose_neg,gamma_star]
 · rw [τ_cast,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,gamma_star,gamma_star,
     gamma_anti (Fin.succ_ne_zero j),show star Complex.I= -Complex.I by simp,neg_smul,smul_neg,neg_neg]
theorem sphere_bivector(i j:Fin 5)(h:i≠j):evenCond 0 (τ i*τ j):=by
 refine ⟨by simp [carry,mbar_zero],carry_mul (tau_quaternion i) (tau_quaternion j),by simp,?_⟩
 rw [Matrix.conjTranspose_mul,tau_star,tau_star,tau_anti_wall j i h.symm,neg_add_cancel]

def a0:M:=gLower 0
def a1:M:=gLower 4
def a2:M:=a0*a1
def bracket(A B:M):M:=A*B-B*A
lemma a0sq:a0*a0= -1:=by rw [a0,lower_diag];simp [η]
lemma a1sq:a1*a1=1:=by rw [a1,lower_diag];simp [η]
lemma a10:a1*a0= -(a0*a1):=by
 have H:=lower_cliff 4 0
 rw [if_neg (by decide:(4:Fin 5)≠0)] at H
 exact eq_neg_of_add_eq_zero_left H
theorem real_AdS2_generators:
 evenCond a0 0 ∧ evenCond a1 0 ∧ evenCond a2 0:=
 ⟨line_tangent 0 (Or.inl rfl),line_tangent 4 (Or.inr rfl),
  same_grade_bivector 0 4 (by decide) (by norm_num [parity])⟩
theorem sl2_relations:bracket a0 a1=(2:ℂ) • a2 ∧
 bracket a2 a0=(2:ℂ) • a1 ∧ bracket a2 a1=(2:ℂ) • a0:=by
 have P:a0*(a1*a0)=a1:=by rw [a10,mul_neg,←mul_assoc,a0sq,neg_mul,one_mul,neg_neg]
 constructor
 · unfold bracket a2;rw [a10,sub_neg_eq_add,two_smul]
 constructor
 · unfold bracket a2
   rw [mul_assoc a0 a1 a0,P,←mul_assoc,a0sq,neg_mul,one_mul,sub_neg_eq_add,two_smul]
 · unfold bracket a2
   rw [mul_assoc a0 a1 a1,a1sq,mul_one,←mul_assoc a1 a0 a1,a10,neg_mul,mul_assoc,a1sq,mul_one,sub_neg_eq_add,two_smul]

theorem transverse_rotations(i j:Fin 5)(hi:i≠0)(hi4:i≠4)(hj:j≠0)(hj4:j≠4)(hij:i≠j):
 evenCond (gLower i*gLower j) 0:=by
 apply same_grade_bivector i j hij
 simp [parity,hi,hi4,hj,hj4]

#print axioms whole_sheet_odd
#print axioms actual_gamma_grade
#print axioms sphere_bivector
#print axioms sl2_relations
#print axioms transverse_rotations
end AdS5CFT4.SUSY.IIBSpin.F1OSp
