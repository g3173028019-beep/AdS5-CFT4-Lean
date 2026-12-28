import AdS5CFT4.SUSY.PPWaveKSEConnection
/-! Actual affine transverse transport and flatness of the
source pp-wave superconnection at A_ij=−4λ²δ_ij. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon Finset
def Xmat(lam:ℝ)(x:Trans→ℝ):M32:=∑i,(x i:ℂ) • A lam i
def Gmat(lam:ℝ)(x:Trans→ℝ):M32:=∑i,(x i:ℂ) • gravK lam i
def Pmat(lam:ℝ)(x:Trans→ℝ):M32:=1-Xmat lam x
def timeConn(lam:ℝ)(x:Trans→ℝ):M32:=U lam+Gmat lam x
lemma Xsq(lam:ℝ)(x:Trans→ℝ):Xmat lam x*Xmat lam x=0:=by
 unfold Xmat
 simp_rw [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,A_A_zero,smul_zero,Finset.sum_const_zero]
lemma A_X(lam:ℝ)(x:Trans→ℝ)(i:Trans):A lam i*Xmat lam x=0:=by
 unfold Xmat
 simp_rw [mul_sum,mul_smul_comm,A_A_zero,smul_zero,Finset.sum_const_zero]
lemma G_X(lam:ℝ)(x:Trans→ℝ):Gmat lam x*Xmat lam x=0:=by
 unfold Gmat Xmat
 simp_rw [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,grav_A_zero,smul_zero,Finset.sum_const_zero]
lemma X_comm(lam:ℝ)(x:Trans→ℝ):U lam*Xmat lam x-Xmat lam x*U lam=Gmat lam x:=by
 unfold Xmat Gmat
 simp_rw [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,←Finset.sum_sub_distrib,←smul_sub,measured_comm]
lemma P_inverse(lam:ℝ)(x:Trans→ℝ):Pmat lam x*(1+Xmat lam x)=1:=by
 unfold Pmat
 rw [sub_mul,mul_add,mul_add,one_mul,one_mul,mul_one,Xsq,add_zero]
 abel
theorem transverse_read(lam:ℝ)(x:Trans→ℝ)(i:Trans):A lam i*Pmat lam x=A lam i:=by
 rw [Pmat,mul_sub,mul_one,A_X,sub_zero]
theorem time_transport(lam:ℝ)(x:Trans→ℝ):timeConn lam x*Pmat lam x=Pmat lam x*U lam:=by
 unfold timeConn Pmat
 rw [mul_sub,add_mul,add_mul,mul_one,mul_one,G_X,add_zero,sub_mul,one_mul,←X_comm]
 abel
lemma X_even(lam:ℝ)(x:Trans→ℝ):evenOp (Xmat lam x):=by
 unfold evenOp Xmat
 simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc]
 apply Finset.sum_congr rfl;intro i hi
 rw [show chirality*A lam i=A lam i*chirality from A_evenOp lam i]
lemma P_even(lam:ℝ)(x:Trans→ℝ):evenOp (Pmat lam x):=by
 unfold Pmat evenOp
 rw [mul_sub,sub_mul,mul_one,one_mul,show chirality*Xmat lam x=Xmat lam x*chirality from X_even lam x]
lemma A_grav_zero(lam:ℝ)(i j:Trans):A lam i*gravK lam j=0:=by
 unfold A Ω gravK
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (K i*V i)*K j=K i*(V i*Lplus)*Tr j by unfold K;noncomm_ring,V_plus,
  show K i*(Lplus*V i)*Tr j=(K i*Lplus)*V i*Tr j by noncomm_ring,K_plus,zero_mul,zero_mul,smul_zero]
lemma A_G(lam:ℝ)(x:Trans→ℝ)(i:Trans):A lam i*Gmat lam x=0:=by
 unfold Gmat
 simp_rw [mul_sum,mul_smul_comm,A_grav_zero,smul_zero,Finset.sum_const_zero]
lemma G_A(lam:ℝ)(x:Trans→ℝ)(i:Trans):Gmat lam x*A lam i=0:=by
 unfold Gmat
 simp_rw [sum_mul,smul_mul_assoc,grav_A_zero,smul_zero,Finset.sum_const_zero]
theorem mixed_flat(lam:ℝ)(x:Trans→ℝ)(i:Trans):
 gravK lam i+A lam i*timeConn lam x-timeConn lam x*A lam i=0:=by
 unfold timeConn
 rw [mul_add,add_mul,A_G,G_A,add_zero,add_zero,←measured_comm]
 abel
#print axioms P_inverse
#print axioms transverse_read
#print axioms time_transport
#print axioms mixed_flat
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
