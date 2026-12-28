import AdS5CFT4.SUSY.SL2FiniteSpinTwoSingle
/-! The same actual spin-two source acts on each physical
double trace and joins different cycles with 1/N coefficient.
No use of the planar spectral matrix to infer the color mixing. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
lemma split_pair{N:ℕ}(hN:0<N)(a b:Fin 3):
 splitRead (N:=N) a b 1 1=(-(2*(N:ℂ))) • T2 N a b:=by
 unfold splitRead T2
 simp only [Matrix.mul_one,Matrix.one_mul,S_trace hN,zero_mul,zero_add,zero_sub,Matrix.trace_one,neg_mul]
 rw [Matrix.trace_mul_comm (S b) (S a)]
 simp only [Fintype.card_fin,MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_ofNat,map_natCast]
 ring
theorem H_DA{N:ℕ}(hN:0<N):
 H (DA N)=(2:ℂ) • (DA N-DB N)+(4/(N:ℂ)) • (SC N-SB N):=by
 change H (T22 N 0 0 0 2)=_
 rw [H_double_unordered hN]
 simp only [cuts22,J4,J22,ss00,ss01,ss10,ss02,ss20,ss11,split_pair hN,join_4,
   mul_sub,sub_mul,add_mul,mul_add,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_DB{N:ℕ}(hN:0<N):
 H (DB N)=(4:ℂ) • (DB N-DA N)+(8/(N:ℂ)) • (SB N-SC N):=by
 change H (T22 N 0 0 1 1)=_
 rw [H_double_unordered hN]
 simp only [cuts22,J4,J22,ss00,ss01,ss10,ss02,ss20,ss11,split_pair hN,join_4,
   mul_sub,sub_mul,add_mul,mul_add,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_DC{N:ℕ}(hN:0<N):H (DC N)=0:=by
 change H (T22 N 0 1 0 1)=_
 rw [H_double_unordered hN]
 simp only [cuts22,J4,J22,ss00,ss01,ss10,ss02,ss20,ss11,split_pair hN,join_4,
   mul_sub,sub_mul,add_mul,mul_add,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
#print axioms H_DA
#print axioms H_DB
#print axioms H_DC
end AdS5CFT4.SUSY.SL2Finite
