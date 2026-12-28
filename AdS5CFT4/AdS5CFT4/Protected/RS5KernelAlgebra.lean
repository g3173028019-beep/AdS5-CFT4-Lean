import AdS5CFT4.Protected.RS5EuclideanAlgebra

/-! Spin-vector inversion tensor of the actual massless Euclidean
AdS5 kernel. The slash numerator uses the already verified physical
Clifford representation. Complex coefficients here allow a uniform
finite module calculation; real coordinates and actual derivatives
are restored separately. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
def Q(X:I→ℂ):ℂ:=∑a:I,X a^2
def S(X:I→ℂ):Mat:=∑a:I,X a • Γ a
def dotSource(X:I→ℂ)(v:VS):V:=∑a:I,X a • v a
def invVector(X:I→ℂ)(w:VS):VS:=fun a=>w a-(2*X a/Q X) • dotSource X w
lemma slash_apply(X:I→ℂ)(u:V):S X *ᵥu=∑a:I,X a • (Γ a *ᵥu):=by
  unfold S;simp_rw [Matrix.sum_mulVec,Matrix.smul_mulVec]
lemma slash_anti(X:I→ℂ)(a:I):Γ a*S X+S X*Γ a=(2*X a) • (1:Mat):=by
  unfold S
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,←sum_add_distrib,←smul_add,cliff_matrix,smul_smul]
  rw [sum_eq_single a]
  · simp only [de,ite_true,mul_one];rw [mul_comm]
  · intro b hb h;simp [de,Ne.symm h]
  · simp
lemma slash_move (X:I→ℂ)(a:I)(u:V):Γ a *ᵥ(S X *ᵥu)=
    (2*X a) • u-S X *ᵥ(Γ a *ᵥu):=by
  have E:Γ a*S X=(2*X a) • (1:Mat)-S X*Γ a:=by rw [←slash_anti X a];module
  rw [Matrix.mulVec_mulVec,E,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec]
lemma slash_square(X:I→ℂ):S X*S X=Q X • (1:Mat):=by
  have E:S X*S X+S X*S X=(2*Q X) • (1:Mat):=by
    have P:S X*S X=∑a:I,X a • (Γ a*S X):=by
      conv_lhs=>arg 1;rw [show S X=∑a:I,X a • Γ a from rfl]
      simp_rw [Matrix.sum_mul,smul_mul_assoc]
    have R:S X*S X=∑a:I,X a • (S X*Γ a):=by
      conv_lhs=>arg 2;rw [show S X=∑a:I,X a • Γ a from rfl]
      simp_rw [Matrix.mul_sum,mul_smul_comm]
    nth_rw 1 [P]
    rw [R,←sum_add_distrib]
    simp_rw [←smul_add,slash_anti,smul_smul,←sum_smul]
    congr 1;unfold Q;rw [mul_sum]
    apply sum_congr rfl;intro i hi;ring
  have E':(2:ℂ) • (S X*S X)=(2:ℂ) • (Q X • (1:Mat)):=by rw [two_smul,smul_smul,E]
  exact (smul_right_injective Mat (show (2:ℂ)≠0 by norm_num)) E'
lemma slash_square_apply(X:I→ℂ)(u:V):S X *ᵥ(S X *ᵥu)=Q X • u:=by
  rw [Matrix.mulVec_mulVec,slash_square,Matrix.smul_mulVec,Matrix.one_mulVec]
lemma gamma_dot_inv(X:I→ℂ)(w:VS)(hT:traceSpin w=0):
    traceSpin (invVector X w)=(-2/Q X) • (S X *ᵥdotSource X w):=by
  unfold traceSpin invVector
  simp_rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sum_sub_distrib,show (∑a:I,Γ a *ᵥw a)=traceSpin w from rfl,hT,zero_sub]
  rw [slash_apply]
  have E(a:I):(2*X a/Q X) • (Γ a *ᵥdotSource X w)=(2/Q X) • (X a • (Γ a *ᵥdotSource X w)):=by rw [smul_smul];congr 1;ring
  simp_rw [E,←smul_sum,←neg_smul,neg_div]
lemma dot_inv(X:I→ℂ)(w:VS)(hQ:Q X≠0):dotSource X (invVector X w)= -dotSource X w:=by
  unfold dotSource invVector
  simp_rw [smul_sub,smul_smul,sum_sub_distrib,←sum_smul]
  have E:(∑a:I,X a*(2*X a/Q X))=2:=by
    simp_rw [show ∀a:I,X a*(2*X a/Q X)=(2/Q X)*X a^2 from fun a=>by ring]
    rw [←mul_sum,show (∑a:I,X a^2)=Q X from rfl,div_mul_cancel₀ _ hQ]
  rw [E,two_smul];unfold dotSource;abel
lemma trace_slash(X:I→ℂ)(v:VS):
    traceSpin (fun a=>S X *ᵥv a)= (2:ℂ) • dotSource X v-S X *ᵥtraceSpin v:=by
  unfold traceSpin dotSource
  simp_rw [slash_move,sum_sub_distrib,←Matrix.mulVec_sum]
  rw [show (∑a:I,(2*X a) • v a)= (2:ℂ) • (∑a:I,X a • v a) by simp_rw [←smul_smul,←smul_sum]]
theorem inversion_trace_zero(X:I→ℂ)(w:VS)(hQ:Q X≠0)(hT:traceSpin w=0):
    traceSpin (fun a=>S X *ᵥinvVector X w a)=0:=by
  rw [trace_slash,dot_inv X w hQ,gamma_dot_inv X w hT,Matrix.mulVec_smul,slash_square_apply,smul_smul]
  have E:(-2/Q X)*Q X=(-2:ℂ):=div_mul_cancel₀ _ hQ
  rw [E];module
lemma radial_inv(X:I→ℂ)(w:VS)(h0:w 0=0):invVector X w 0=(-2*X 0/Q X) • dotSource X w:=by
  unfold invVector;rw [h0,zero_sub,←neg_smul];congr 1;ring
lemma inversion_radial_chirality(X:I→ℂ)(w:VS)(h:∀a:I,Γ 0 *ᵥw a= -w a)(a:I):
   Γ 0 *ᵥinvVector X w a= -invVector X w a:=by
  have E:Γ 0 *ᵥdotSource X w= -dotSource X w:=by
    unfold dotSource;simp_rw [Matrix.mulVec_sum,Matrix.mulVec_smul,h,smul_neg,sum_neg_distrib]
  unfold invVector;rw [Matrix.mulVec_sub,Matrix.mulVec_smul,h,E];module
#print axioms slash_square
#print axioms inversion_trace_zero
#print axioms inversion_radial_chirality
end AdS5CFT4.Protected.RS5
