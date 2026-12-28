import AdS5CFT4.SUSY.D3WilsonFermionPhysicalProjection
import AdS5CFT4.SUSY.D3WilsonFermionInverse
import AdS5CFT4.SUSY.MonopoleFermionGram
/-! Actual field redefinition and one-MW gauge readout of the
quadratic D3 operator. Intrinsic spin connection uses only
the AdS2 and S2 bivectors. The electric rotor is constant on
the probe and commutes with both. The Dirac adjoint really
transforms by the same inverse boost from the other side.
Source B.54–B.56. -/
noncomputable section
open Matrix
open scoped Matrix Kronecker
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
local instance fixRing : Ring M64:=Matrix.instRing
local instance fixAlgebra : Algebra ℂ M64:=Matrix.instAlgebra
theorem inverse_coeff_bind{u:ℝ}(hu:0<u):
 coeff u 0=C0 u ∧ coeff u 1=C1 u ∧ coeff u 2=C2 u ∧ coeff u 3=C3 u:=coeffs hu
lemma B_intrinsic(a b:ℂ):B*(a • (G 0*G 1)+b • (G 2*G 3))=(a • (G 0*G 1)+b • (G 2*G 3))*B:=by
 have h0:B*G 0=G 0*B:=by simpa using B_move 0
 have h1:B*G 1=G 1*B:=by simpa using B_move 1
 have h2:B*G 2= -(G 2*B):=by simpa using B_move 2
 have h3:B*G 3= -(G 3*B):=by simpa using B_move 3
 have E:B*(G 0*G 1)=(G 0*G 1)*B:=by rw [←mul_assoc,h0,mul_assoc,h1,←mul_assoc]
 have F:B*(G 2*G 3)=(G 2*G 3)*B:=by rw [←mul_assoc,h2,neg_mul,mul_assoc,h3,mul_neg,neg_neg,←mul_assoc]
 simp [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,E,F]
lemma rotor_back_comm{R:Type*}[Ring R][Algebra ℂ R](a b:ℂ)(D X:R)(h:D*X=X*D):
 Tb0 a b D*X=X*Tb0 a b D:=by
 unfold Tb0
 simp only [add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,mul_one,h]
lemma Tb_intrinsic(u:ℝ)(a b:ℂ):Tb u*(a • (G 0*G 1)+b • (G 2*G 3))=
 (a • (G 0*G 1)+b • (G 2*G 3))*Tb u:=rotor_back_comm _ _ _ _ (B_intrinsic a b)
lemma oddA_H(A:M):(oddA A)ᴴ=oddA Aᴴ:=by
 unfold oddA aK
 rw [Matrix.fromBlocks_conjTranspose]
 simp [Matrix.conjTranspose_kronecker]
lemma g0_H:(g 0)ᴴ= -g 0:=by
 rw [g_time,Matrix.conjTranspose_neg,GA,oddA_H]
 have H:(ga 0)ᴴ= -ga 0:=by
  unfold ga scaleA
  simp [Matrix.conjTranspose_smul,Dyon.base_gamma_hermitian,Complex.star_def,neg_smul]
 rw [H,F1GS.odd_neg]
lemma g1_H:(g 1)ᴴ=g 1:=by
 rw [g_space 1 (by decide),GA,oddA_H,Dyon.ga_spatial_hermitian 1 (by decide)]
lemma A_H:Aᴴ=A:=by
 rw [A,Matrix.conjTranspose_mul,g0_H,g1_H,mul_neg,g_anti (i:=1) (j:=0) (by decide),neg_neg]
lemma chi_H:chiralityᴴ=chirality:=by simp [chirality,Matrix.fromBlocks_conjTranspose]
lemma Sf_H(X:M32):(Sf X)ᴴ=Sf Xᴴ:=by simp [Sf,Matrix.fromBlocks_conjTranspose]
lemma B_H:Bᴴ=B:=by rw [B,Sf_H,Matrix.conjTranspose_mul,chi_H,A_H,A_chi]
lemma Tb_H(u:ℝ):(Tb u)ᴴ=Tb u:=by
 have hα:star (α u)=α u:=by unfold α D5Wilson.ch;exact Complex.conj_ofReal _
 have hβ:star (β u)=β u:=by unfold β D5Wilson.sh;exact Complex.conj_ofReal _
 unfold Tb Tb0
 rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,hα,hβ,
  Matrix.conjTranspose_one,B_H]
theorem real_dirac_adjoint(u:ℝ):(Tb u)ᴴ*G 0=G 0*Tb u:=by
 rw [Tb_H,Tb,Tb0]
 have H:B*G 0=G 0*B:=by simpa using B_move 0
 simp [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,H]
lemma kinetic_move{R:Type*}[Ring R](T V K X Y:R)(h:T*V=1):
 (T*X*T)*(V*Y)=T*(X*Y):=by
 calc
  _=(T*X)*(T*V)*Y:=by simp only [mul_assoc]
  _=_:=by rw [h,mul_one,mul_assoc]
theorem actual_rotated_kinetic{u:ℝ}(hu:0<u)(X Y:M64)
 (hx:chi*X= -(X*chi))(hy:chi*Y=Y):
 Tb u*((1-kappa u)*((T u*X*T u)*(Tb u*Y)))=(1+K)*(X*Y):=by
 have E:chi*(X*Y)= -(X*Y):=by rw [←mul_assoc,hx,neg_mul,mul_assoc,hy]
 rw [kinetic_move (T u) (Tb u) K X Y (T_Tb u),kappa_rot hu _ E,←mul_assoc,Tb_T,Matrix.one_mul]
theorem upper_doublet(X:M32):((1+K)*Lf X).submatrix Sum.inl Sum.inl=X:=by
 rw [add_mul,Matrix.one_mul,K,JL]
 ext i j
 simp [Lf,Jf,Matrix.submatrix_apply]
theorem actual_open_measure{u:ℝ}(hu:0<u):
 Real.sqrt (-(Localization.D3Open.raw (Real.cosh u) (Real.sinh u)).det)/(Real.sinh u)^4=
 Real.cosh u/Real.sinh u:=by
 rw [Localization.D3Open.actual_volume hu]
 field_simp [(Real.sinh_pos_iff.mpr hu).ne']
#print axioms inverse_coeff_bind
#print axioms Tb_intrinsic
#print axioms real_dirac_adjoint
#print axioms actual_rotated_kinetic
#print axioms upper_doublet
#print axioms actual_open_measure
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
