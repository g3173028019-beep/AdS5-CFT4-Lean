import AdS5CFT4.SUSY.SL21FiniteTrace
/-! Seven selected trace structures with one genuine fermion
and one derivative among four color letters. Only the real
cyclic and product trace equalities are used; no independence
at any fixed rank is assumed in the source computation. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly Mat T4 T22 T2 S S_trace splitRead joinRead br T4_cycle cycle4 T2_swap)
set_option backward.isDefEq.respectTransparency false
def SA(N:ℕ):Poly 4 N:=T4 N 3 0 0 0
def SB(N:ℕ):Poly 4 N:=T4 N 2 1 0 0
def SC(N:ℕ):Poly 4 N:=T4 N 2 0 1 0
def SD(N:ℕ):Poly 4 N:=T4 N 2 0 0 1
def DE(N:ℕ):Poly 4 N:=T22 N 3 0 0 0
def DF(N:ℕ):Poly 4 N:=T22 N 2 1 0 0
def DG(N:ℕ):Poly 4 N:=T22 N 2 0 0 1
lemma JS_last{N:ℕ}(i j k l:Fin 4):
 JS (N:=N) i j (S k*S l) 1=JS j i 1 (S k*S l):=JS_flip _ _ _ _
lemma split_adj{N:ℕ}(hN:0<N)(a b k l:Fin 4):
 splitRead (N:=N) a b 1 (S k*S l)= -(T22 N a b k l)-(N:ℂ) • T4 N a b k l:=by
 unfold splitRead T22 T2 T4
 simp only [Matrix.mul_one,S_trace hN,zero_mul,zero_add,zero_sub,Matrix.trace_one]
 have E:trace (S (N:=N) k*S l*S a*S b)=trace (S a*S b*S k*S l):=(cycle4 _ _ _ _).trans (cycle4 _ _ _ _)
 rw [Matrix.trace_mul_comm (S b) (S a),E]
 simp only [Fintype.card_fin,MvPolynomial.smul_eq_C_mul,map_natCast]
lemma split_sep{N:ℕ}(hN:0<N)(a b j l:Fin 4):
 splitRead (N:=N) a b (S j) (S l)=T22 N a j b l+T22 N b j a l:=by
 unfold splitRead T22 T2
 rw [S_trace hN,S_trace hN,mul_zero,zero_mul,sub_zero,sub_zero]
lemma split_pair{N:ℕ}(hN:0<N)(a b:Fin 4):
 splitRead (N:=N) a b 1 1=(-(2*(N:ℂ))) • T2 N a b:=by
 unfold splitRead T2
 simp only [Matrix.mul_one,Matrix.one_mul,S_trace hN,zero_mul,zero_add,zero_sub,Matrix.trace_one,neg_mul]
 rw [Matrix.trace_mul_comm (S b) (S a)]
 simp only [Fintype.card_fin,MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_ofNat,map_natCast]
 ring
lemma join_4{N:ℕ}(a b i j:Fin 4):
 joinRead (N:=N) a b (S i) (S j)=
 T4 N a i b j-T4 N a i j b-T4 N i a b j+T4 N i a j b:=by
 unfold joinRead br T4
 simp only [mul_sub,sub_mul,Matrix.trace_sub,←mul_assoc]
 abel
lemma pair_product(N:ℕ)(i j k l:Fin 4):T2 N i j*T2 N k l=T22 N i j k l:=rfl
-- Canonical physical trace reads for the cyclic permutations.
lemma sA0(N:ℕ):T4 N 3 0 0 0=SA N:=rfl
lemma sA1(N:ℕ):T4 N 0 0 0 3=SA N:=(T4_cycle N 3 0 0 0).symm
lemma sA2(N:ℕ):T4 N 0 0 3 0=SA N:=(T4_cycle N 0 0 0 3).symm.trans (sA1 N)
lemma sA3(N:ℕ):T4 N 0 3 0 0=SA N:=(T4_cycle N 0 0 3 0).symm.trans (sA2 N)
lemma sB0(N:ℕ):T4 N 2 1 0 0=SB N:=rfl
lemma sB1(N:ℕ):T4 N 1 0 0 2=SB N:=(T4_cycle N 2 1 0 0).symm
lemma sB2(N:ℕ):T4 N 0 0 2 1=SB N:=(T4_cycle N 1 0 0 2).symm.trans (sB1 N)
lemma sB3(N:ℕ):T4 N 0 2 1 0=SB N:=(T4_cycle N 0 0 2 1).symm.trans (sB2 N)
lemma sC0(N:ℕ):T4 N 2 0 1 0=SC N:=rfl
lemma sC1(N:ℕ):T4 N 0 1 0 2=SC N:=(T4_cycle N 2 0 1 0).symm
lemma sC2(N:ℕ):T4 N 1 0 2 0=SC N:=(T4_cycle N 0 1 0 2).symm.trans (sC1 N)
lemma sC3(N:ℕ):T4 N 0 2 0 1=SC N:=(T4_cycle N 1 0 2 0).symm.trans (sC2 N)
lemma sD0(N:ℕ):T4 N 2 0 0 1=SD N:=rfl
lemma sD1(N:ℕ):T4 N 0 0 1 2=SD N:=(T4_cycle N 2 0 0 1).symm
lemma sD2(N:ℕ):T4 N 0 1 2 0=SD N:=(T4_cycle N 0 0 1 2).symm.trans (sD1 N)
lemma sD3(N:ℕ):T4 N 1 2 0 0=SD N:=(T4_cycle N 0 1 2 0).symm.trans (sD2 N)
lemma e0(N:ℕ):T22 N 3 0 0 0=DE N:=rfl
lemma e1(N:ℕ):T22 N 0 3 0 0=DE N:=by change T2 N 0 3*T2 N 0 0=T2 N 3 0*T2 N 0 0;rw [T2_swap N 0 3]
lemma e2(N:ℕ):T22 N 0 0 3 0=DE N:=mul_comm _ _
lemma e3(N:ℕ):T22 N 0 0 0 3=DE N:=by change T2 N 0 0*T2 N 0 3=T2 N 3 0*T2 N 0 0;rw [T2_swap N 0 3,mul_comm]
lemma f0(N:ℕ):T22 N 2 1 0 0=DF N:=rfl
lemma f1(N:ℕ):T22 N 1 2 0 0=DF N:=by change T2 N 1 2*T2 N 0 0=T2 N 2 1*T2 N 0 0;rw [T2_swap N 1 2]
lemma f2(N:ℕ):T22 N 0 0 2 1=DF N:=mul_comm _ _
lemma f3(N:ℕ):T22 N 0 0 1 2=DF N:=by change T2 N 0 0*T2 N 1 2=T2 N 2 1*T2 N 0 0;rw [T2_swap N 1 2,mul_comm]
lemma g0(N:ℕ):T22 N 2 0 0 1=DG N:=rfl
lemma g1(N:ℕ):T22 N 0 2 0 1=DG N:=by change T2 N 0 2*T2 N 0 1=T2 N 2 0*T2 N 0 1;rw [T2_swap N 0 2]
lemma g2(N:ℕ):T22 N 2 0 1 0=DG N:=by change T2 N 2 0*T2 N 1 0=T2 N 2 0*T2 N 0 1;rw [T2_swap N 1 0]
lemma g3(N:ℕ):T22 N 0 2 1 0=DG N:=by change T2 N 0 2*T2 N 1 0=T2 N 2 0*T2 N 0 1;rw [T2_swap N 0 2,T2_swap N 1 0]
lemma g4(N:ℕ):T22 N 0 1 2 0=DG N:=mul_comm _ _
lemma g5(N:ℕ):T22 N 0 1 0 2=DG N:=by change T2 N 0 1*T2 N 0 2=T2 N 2 0*T2 N 0 1;rw [T2_swap N 0 2,mul_comm]
lemma g6(N:ℕ):T22 N 1 0 2 0=DG N:=by change T2 N 1 0*T2 N 2 0=T2 N 2 0*T2 N 0 1;rw [T2_swap N 1 0,mul_comm]
lemma g7(N:ℕ):T22 N 1 0 0 2=DG N:=by change T2 N 1 0*T2 N 0 2=T2 N 2 0*T2 N 0 1;rw [T2_swap N 1 0,T2_swap N 0 2,mul_comm]
end AdS5CFT4.SUSY.SL21Finite
