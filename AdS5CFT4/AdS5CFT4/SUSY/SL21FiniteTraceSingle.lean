import AdS5CFT4.SUSY.SL21FiniteTraceBasis
/-! Actual finite-N noncompact mixed spin-one derivative
trace transitions, from the measured physical color cuts
and the real harmonic density. Every coefficient is checked
against the original polynomial Hamiltonian. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (T4 T22 T2 Poly)
set_option backward.isDefEq.respectTransparency false
theorem H_SA{N:ℕ}(hN:0<N):H (SA N)=(2:ℂ) • SA N-(2:ℂ) • SB N-(2:ℂ) • SD N+(4/(N:ℂ)) • (DG N-DF N):=by
 change H (T4 N 3 0 0 0)=_
 rw [H_single]
 simp only [JS_last]
 simp only [JS,JJ,CJ,
   ss00,ss01,ss10,ss02,ss20,ss12,ss21,ss03,ss30,split_adj hN,split_sep hN,split_pair hN,join_4,
   mul_sub,sub_mul,mul_add,add_mul,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   sA0,sA1,sA2,sA3,sB0,sB1,sB2,sB3,sC0,sC1,sC2,sC3,sD0,sD1,sD2,sD3,
   e0,e1,e2,e3,f0,f1,f2,f3,g0,g1,g2,g3,g4,g5,g6,g7]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_SB{N:ℕ}(hN:0<N):H (SB N)=(4:ℂ) • SB N-SA N-(2:ℂ) • SC N+(1/(N:ℂ)) • ((2:ℂ) • DF N-DE N):=by
 change H (T4 N 2 1 0 0)=_
 rw [H_single]
 simp only [JS_last]
 simp only [JS,JJ,CJ,
   ss00,ss01,ss10,ss02,ss20,ss12,ss21,ss03,ss30,split_adj hN,split_sep hN,split_pair hN,join_4,
   mul_sub,sub_mul,mul_add,add_mul,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   sA0,sA1,sA2,sA3,sB0,sB1,sB2,sB3,sC0,sC1,sC2,sC3,sD0,sD1,sD2,sD3,
   e0,e1,e2,e3,f0,f1,f2,f3,g0,g1,g2,g3,g4,g5,g6,g7]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_SC{N:ℕ}(hN:0<N):H (SC N)=(4:ℂ) • SC N-(2:ℂ) • SB N-(2:ℂ) • SD N+(2/(N:ℂ)) • (DE N-(2:ℂ) • DG N):=by
 change H (T4 N 2 0 1 0)=_
 rw [H_single]
 simp only [JS_last]
 simp only [JS,JJ,CJ,
   ss00,ss01,ss10,ss02,ss20,ss12,ss21,ss03,ss30,split_adj hN,split_sep hN,split_pair hN,join_4,
   mul_sub,sub_mul,mul_add,add_mul,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   sA0,sA1,sA2,sA3,sB0,sB1,sB2,sB3,sC0,sC1,sC2,sC3,sD0,sD1,sD2,sD3,
   e0,e1,e2,e3,f0,f1,f2,f3,g0,g1,g2,g3,g4,g5,g6,g7]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_SD{N:ℕ}(hN:0<N):H (SD N)=(4:ℂ) • SD N-SA N-(2:ℂ) • SC N+(1/(N:ℂ)) • ((2:ℂ) • DF N-DE N):=by
 change H (T4 N 2 0 0 1)=_
 rw [H_single]
 simp only [JS_last]
 simp only [JS,JJ,CJ,
   ss00,ss01,ss10,ss02,ss20,ss12,ss21,ss03,ss30,split_adj hN,split_sep hN,split_pair hN,join_4,
   mul_sub,sub_mul,mul_add,add_mul,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   sA0,sA1,sA2,sA3,sB0,sB1,sB2,sB3,sC0,sC1,sC2,sC3,sD0,sD1,sD2,sD3,
   e0,e1,e2,e3,f0,f1,f2,f3,g0,g1,g2,g3,g4,g5,g6,g7]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
#print axioms H_SA
#print axioms H_SB
#print axioms H_SC
#print axioms H_SD
end AdS5CFT4.SUSY.SL21Finite
