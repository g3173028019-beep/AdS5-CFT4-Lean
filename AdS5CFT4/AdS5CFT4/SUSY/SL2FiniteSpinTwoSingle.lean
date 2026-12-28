import AdS5CFT4.SUSY.SL2FiniteSpinTwo
/-! Physical twist four, collinear spin two. The three single
and three double traces below are literal finite-color operators.
Their transitions are evaluated without treating these polynomials
as independent when Cayley-Hamilton reduces them. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def SA(N:ℕ):Poly 3 N:=T4 N 0 0 0 2
def SB(N:ℕ):Poly 3 N:=T4 N 0 0 1 1
def SC(N:ℕ):Poly 3 N:=T4 N 0 1 0 1
def DA(N:ℕ):Poly 3 N:=T22 N 0 0 0 2
def DB(N:ℕ):Poly 3 N:=T22 N 0 0 1 1
def DC(N:ℕ):Poly 3 N:=T22 N 0 1 0 1
lemma sa_read(N:ℕ):T4 N 0 0 0 2=SA N:=rfl
lemma sb_read(N:ℕ):T4 N 0 0 1 1=SB N:=rfl
lemma sc_read(N:ℕ):T4 N 0 1 0 1=SC N:=rfl
lemma da_read(N:ℕ):T22 N 0 0 0 2=DA N:=rfl
lemma db_read(N:ℕ):T22 N 0 0 1 1=DB N:=rfl
lemma dc_read(N:ℕ):T22 N 0 1 0 1=DC N:=rfl
lemma pair_product{K:ℕ}(N:ℕ)(i j k l:Fin K):T2 N i j*T2 N k l=T22 N i j k l:=rfl
lemma a20(N:ℕ):T4 N 0 0 2 0=SA N:=(T4_cycle N 0 0 0 2).symm
lemma a200(N:ℕ):T4 N 0 2 0 0=SA N:=(T4_cycle N 0 0 2 0).symm.trans (a20 N)
lemma a2000(N:ℕ):T4 N 2 0 0 0=SA N:=(T4_cycle N 0 2 0 0).symm.trans (a200 N)
lemma b0110(N:ℕ):T4 N 0 1 1 0=SB N:=(T4_cycle N 0 0 1 1).symm
lemma b1100(N:ℕ):T4 N 1 1 0 0=SB N:=(T4_cycle N 0 1 1 0).symm.trans (b0110 N)
lemma b1001(N:ℕ):T4 N 1 0 0 1=SB N:=(T4_cycle N 1 1 0 0).symm.trans (b1100 N)
lemma c1010(N:ℕ):T4 N 1 0 1 0=SC N:=(T4_cycle N 0 1 0 1).symm
lemma J4_last{N:ℕ}(i j k l:Fin 3):
 J4 (N:=N) i j (S k*S l) 1=J4 j i 1 (S k*S l):=J4_flip _ _ _ _
lemma dA20(N:ℕ):T22 N 0 0 2 0=DA N:=by change T2 N _ _*T2 N _ _=T2 N 0 0*T2 N 0 2;rw [T2_swap N 2 0]
lemma dA02(N:ℕ):T22 N 0 2 0 0=DA N:=mul_comm _ _
lemma dA2000(N:ℕ):T22 N 2 0 0 0=DA N:=by change T2 N _ _*T2 N _ _=T2 N 0 0*T2 N 0 2;rw [T2_swap N 2 0,mul_comm]
lemma dB1100(N:ℕ):T22 N 1 1 0 0=DB N:=mul_comm _ _
lemma dC0110(N:ℕ):T22 N 0 1 1 0=DC N:=by unfold DC; simp only [T22,T2_swap N 1 0]
lemma dC1001(N:ℕ):T22 N 1 0 0 1=DC N:=by unfold DC; simp only [T22,T2_swap N 1 0]
lemma dC1010(N:ℕ):T22 N 1 0 1 0=DC N:=by unfold DC; simp only [T22,T2_swap N 1 0]
theorem H_SA{N:ℕ}(hN:0<N):
 H (SA N)=(2:ℂ) • (SA N-SB N)+(2/(N:ℂ)) • (DC N-DB N):=by
 change H (T4 N 0 0 0 2)=_
 rw [H_trace4_unordered]
 simp only [J4_last]
 simp only [J4,ss00,ss01,ss10,ss02,ss20,ss11,split_adj hN,split_sep hN,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_SB{N:ℕ}(hN:0<N):
 H (SB N)= (4:ℂ) • SB N-(2:ℂ) • SA N-(2:ℂ) • SC N+
   (2/(N:ℂ)) • (DB N-DA N):=by
 change H (T4 N 0 0 1 1)=_
 rw [H_trace4_unordered]
 simp only [J4_last]
 simp only [J4,ss00,ss01,ss10,ss02,ss20,ss11,split_adj hN,split_sep hN,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
theorem H_SC{N:ℕ}(hN:0<N):
 H (SC N)= (4:ℂ) • (SC N-SB N)+(4/(N:ℂ)) • (DA N-DC N):=by
 change H (T4 N 0 1 0 1)=_
 rw [H_trace4_unordered]
 simp only [J4_last]
 simp only [J4,ss00,ss01,ss10,ss02,ss20,ss11,split_adj hN,split_sep hN,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
#print axioms H_SA
#print axioms H_SB
#print axioms H_SC
end AdS5CFT4.SUSY.SL2Finite
