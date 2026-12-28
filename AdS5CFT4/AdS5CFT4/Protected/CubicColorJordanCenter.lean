import AdS5CFT4.Protected.CubicColorJordanTrace

/-! Literal deletion of the trace matrix oscillator. The rank-one
operator is in the same N² coordinate chart as Jordan multiplication.
The compressed Jordan product is the symmetric cubic SU(N) color
multiplication, acting on traceless matrices only. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset

def center(N:ℕ):E N:=((N:ℂ)⁻¹)•vecMulVec (flat (1:M N)) (flat (1:M N))
def traceless(N:ℕ):E N:=1-center N
def projected{N:ℕ}(A:M N):E N:=traceless N*Jordan A*traceless N

def centeredMatrix{N:ℕ}(A:M N):M N:=A-((N:ℂ)⁻¹*trace A)•1

lemma identity_dot{N:ℕ}(A:M N):flat (1:M N)⬝ᵥflat A=trace A:=by
 simp [dotProduct,flat,Fintype.sum_prod_type,Matrix.one_apply,trace]

lemma center_vec{N:ℕ}(A:M N):center N*ᵥflat A=flat (((N:ℂ)⁻¹*trace A)•1):=by
 rw [center,smul_mulVec,vecMulVec_mulVec,identity_dot]
 funext i
 simp only [Pi.smul_apply,smul_eq_mul,flat,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
 change (N:ℂ)⁻¹*((1:M N) i.1 i.2*trace A)=((N:ℂ)⁻¹*trace A)*(1:M N) i.1 i.2
 ring

lemma traceless_vec{N:ℕ}(A:M N):traceless N*ᵥflat A=flat (centeredMatrix A):=by
 rw [traceless,sub_mulVec,one_mulVec,center_vec]
 rfl

lemma actual_projected{N:ℕ}(A B:M N)(hB:trace B=0):
 projected A*ᵥflat B=flat (centeredMatrix (jprod A B)):=by
 rw [projected,←mulVec_mulVec,←mulVec_mulVec,traceless_vec,centeredMatrix,hB,mul_zero,zero_smul,sub_zero,actual_jordan,traceless_vec]

lemma center_idem{N:ℕ}(hN:N≠0):center N*center N=center N:=by
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 unfold center
 rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,vecMulVec_mul_vecMulVec,identity_dot,trace_one,Fintype.card_fin]
 rw [vecMulVec_smul,smul_smul,show ((N:ℂ)⁻¹*(N:ℂ)⁻¹)*(N:ℂ)=(N:ℂ)⁻¹ by field_simp]

lemma trace_projector_idem{N:ℕ}(hN:N≠0):traceless N*traceless N=traceless N:=by
 unfold traceless
 simp only [sub_mul,mul_sub,one_mul,mul_one,center_idem hN]
 abel

lemma center_trace_mutiply{N:ℕ}(U:E N):trace (center N*U)=(N:ℂ)⁻¹*(flat (1:M N)⬝ᵥ(U*ᵥflat (1:M N))):=by
 rw [trace_mul_comm,center,Matrix.mul_smul,trace_smul,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
 rfl

lemma center_jordan_center{N:ℕ}(A:M N)(hA:trace A=0):center N*Jordan A*center N=0:=by
 unfold center
 rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,vecMulVec_mul,vecMulVec_mul_vecMulVec,←dotProduct_mulVec,actual_jordan_id,identity_dot,hA,zero_smul]
 ext i j;simp [vecMulVec_apply]

lemma center_trace_two{N:ℕ}(A B:M N):trace (center N*(Jordan A*Jordan B))=(N:ℂ)⁻¹*trace (A*B):=by
 rw [center_trace_mutiply,←mulVec_mulVec,actual_jordan_id,actual_jordan,identity_dot]
 simp only [jprod,trace_smul,trace_add,smul_eq_mul,trace_mul_comm B A]
 ring

lemma center_trace_three{N:ℕ}(A B C:M N):trace (center N*(Jordan A*Jordan B*Jordan C))=(N:ℂ)⁻¹*cubic A B C:=by
 rw [center_trace_mutiply,←mulVec_mulVec,←mulVec_mulVec,actual_jordan_id,actual_jordan,actual_jordan,identity_dot]
 simp only [jprod,cubic,trace_smul,trace_add,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul,add_mul,mul_add]
 rw [trace_mul_comm A (B*C),trace_mul_comm A (C*B),trace_mul_cycle B C A,trace_mul_cycle C B A,trace_mul_cycle A C B]
 ring

#print axioms actual_projected
#print axioms trace_projector_idem
#print axioms center_trace_two
#print axioms center_trace_three
end AdS5CFT4.Protected.CubicColor
