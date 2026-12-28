import AdS5CFT4.SUSY.F1GSRR
import AdS5CFT4.SUSY.SchurIIBMajoranaRRDoublet
/-! Actual 64-component (before chirality/gauge) IIB doublet matrices
for the Lorentzian AdS2×S2 symmetric Wilson D3. Source Faraggi–Pando
Zayas arXiv:1101.5145v2 Appendix B.2. The electric matrix in the
fermion kinetic inverse contains chi⊗sigma3, whereas the kappa
matrix contains sigma3. Keep both chiralities until the odd output. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
abbrev S64:=S32⊕S32
abbrev M64:=Matrix S64 S64 ℂ
def Lf(A:M32):M64:=fromBlocks A 0 0 A
def Sf(A:M32):M64:=fromBlocks A 0 0 (-A)
def Jf(A:M32):M64:=fromBlocks 0 A (-A) 0
def Xf(A:M32):M64:=fromBlocks 0 A A 0
lemma LL(A B:M32):Lf A*Lf B=Lf (A*B):=by simp [Lf,Matrix.fromBlocks_multiply]
lemma SS(A B:M32):Sf A*Sf B=Lf (A*B):=by simp [Sf,Lf,Matrix.fromBlocks_multiply]
lemma JJ(A B:M32):Jf A*Jf B= -Lf (A*B):=by simp [Jf,Lf,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
lemma LS(A B:M32):Lf A*Sf B=Sf (A*B):=by simp [Lf,Sf,Matrix.fromBlocks_multiply]
lemma SL(A B:M32):Sf A*Lf B=Sf (A*B):=by simp [Lf,Sf,Matrix.fromBlocks_multiply]
lemma LJ(A B:M32):Lf A*Jf B=Jf (A*B):=by simp [Lf,Jf,Matrix.fromBlocks_multiply]
lemma JL(A B:M32):Jf A*Lf B=Jf (A*B):=by simp [Lf,Jf,Matrix.fromBlocks_multiply]
lemma SJ(A B:M32):Sf A*Jf B=Xf (A*B):=by simp [Sf,Jf,Xf,Matrix.fromBlocks_multiply]
lemma JS(A B:M32):Jf A*Sf B= -Xf (A*B):=by simp [Sf,Jf,Xf,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
lemma Lneg(A:M32):Lf (-A)= -Lf A:=by simp [Lf,Matrix.fromBlocks_neg]
lemma Sneg(A:M32):Sf (-A)= -Sf A:=by simp [Sf,Matrix.fromBlocks_neg]
lemma Jneg(A:M32):Jf (-A)= -Jf A:=by simp [Jf,Matrix.fromBlocks_neg]
lemma Xneg(A:M32):Xf (-A)= -Xf A:=by simp [Xf,Matrix.fromBlocks_neg]
lemma Ladd(A B:M32):Lf (A+B)=Lf A+Lf B:=by simp [Lf,Matrix.fromBlocks_add]
lemma Ssmul(a:ℂ)(A:M32):Sf (a • A)=a • Sf A:=by simp [Sf,Matrix.fromBlocks_smul]
lemma Jsmul(a:ℂ)(A:M32):Jf (a • A)=a • Jf A:=by simp [Jf,Matrix.fromBlocks_smul]
lemma Lsmul(a:ℂ)(A:M32):Lf (a • A)=a • Lf A:=by simp [Lf,Matrix.fromBlocks_smul]
lemma Lone:Lf (1:M32)=1:=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>simp [Lf,Matrix.one_apply]

def g(i:Fin 5):M32:=GALower i
lemma g_time:g 0= -GA 0:=by simp [g,GALower,η]
lemma g_space(i:Fin 5)(h:i≠0):g i=GA i:=by simp [g,GALower,η,h]
lemma g_sq(i:Fin 5):g i*g i=(η i:ℂ) • (1:M32):=by
 by_cases E:i=0
 · subst i;rw [g_time,neg_mul_neg]
   simpa [g10,sig10,η] using g10_sq (Sum.inl 0)
 · rw [g_space i E]
   simpa [g10,sig10,η,E] using g10_sq (Sum.inl i)
lemma g_anti{i j:Fin 5}(h:i≠j):g i*g j= -(g j*g i):=by
 have H:g10 (Sum.inl i)*g10 (Sum.inl j)= -(g10 (Sum.inl j)*g10 (Sum.inl i)):=g10_anti (by simpa using h)
 change GA i*GA j= -(GA j*GA i) at H
 unfold g GALower
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,H,smul_neg]
 rw [mul_comm (η i) (η j)]
lemma g_chi(i:Fin 5):chirality*g i= -(g i*chirality):=by
 have H:=chirality_anti10 (Sum.inl i)
 change chirality*GA i= -(GA i*chirality) at H
 simp [g,GALower,H,mul_smul_comm,smul_mul_assoc,smul_neg]
lemma chi_sq:chirality*chirality=1:=by
 simp [chirality,Matrix.fromBlocks_multiply]

def A:M32:=g 0*g 1
def C:M32:=g 2*g 3
def W:M32:=A*C
def V:M32:=W*g 4
def G(i:Fin 5):M64:=Lf (g i)
def chi:M64:=Lf chirality
def twist:M64:=Sf chirality
def K:M64:=Jf W
def B:M64:=Sf (A*chirality)
def bareB:M64:=Sf A
lemma A_read:A= -gPair (Sum.inl 0) (Sum.inl 1):=by simp [A,g_time,g_space 1 (by decide),gPair,g10]
lemma C_read:C=gPair (Sum.inl 2) (Sum.inl 3):=by simp [C,g_space 2 (by decide),g_space 3 (by decide),gPair,g10]
lemma A_sq:A*A=1:=by rw [A_read,neg_mul_neg,gPair_sq (by decide)];norm_num [sig10]
lemma C_sq:C*C= -1:=by rw [C_read,gPair_sq (by decide)];norm_num [sig10]
lemma A_move(i:Fin 5):A*g i=(if i=0∨i=1 then (-1:ℂ) else 1) • (g i*A):=by
 have H:=pair_move (i:=Sum.inl 0) (j:=Sum.inl 1) (by decide) (Sum.inl i)
 rw [A_read]
 by_cases E:i=0
 · subst i;simpa [g_time,g10,legSign] using H
 · rw [g_space i E]
   change gPair _ _*GA i=legSign _ _ (.inl i) • (GA i*gPair _ _) at H
   rw [neg_mul,H,mul_neg,smul_neg]
   simp [legSign,E]
lemma A_chi:chirality*A=A*chirality:=by
 rw [A_read,mul_neg,neg_mul,chirality_pair]
lemma C_chi:chirality*C=C*chirality:=by rw [C_read,chirality_pair]
lemma AC:A*C=C*A:=by
 unfold C
 rw [←mul_assoc,A_move 2]
 norm_num
 rw [mul_assoc,A_move 3]
 norm_num
 rw [←mul_assoc]
lemma W_sq:W*W= -1:=by
 calc
  _=A*(C*A)*C:=by unfold W;noncomm_ring
  _=A*(A*C)*C:=by rw [AC]
  _=(A*A)*(C*C):=by noncomm_ring
  _=_:=by rw [A_sq,C_sq,one_mul]
lemma W4:W*g 4=g 4*W:=by
 unfold W C
 calc
  _=A*(g 2*(g 3*g 4)):=by noncomm_ring
  _=A*(g 4*(g 2*g 3)):=by rw [g_anti (i:=3) (j:=4) (by decide),mul_neg,←mul_assoc (g 2),g_anti (i:=2) (j:=4) (by decide)];noncomm_ring
  _=_:=by rw [←mul_assoc,A_move 4];norm_num;noncomm_ring
lemma V_read:V= -va:=by
 unfold V W A C va
 rw [g_time,g_space 1 (by decide),g_space 2 (by decide),g_space 3 (by decide),g_space 4 (by decide)]
 noncomm_ring
lemma W_chi:chirality*W=W*chirality:=by rw [W,←mul_assoc,A_chi,mul_assoc,C_chi,←mul_assoc]
lemma WA:W*A=A*W:=by unfold W;rw [mul_assoc,←AC,←mul_assoc]
lemma K_sq:K*K=1:=by rw [K,JJ,W_sq,Lneg,Lone,neg_neg]
lemma B_sq:B*B=1:=by
 rw [B,SS,show (A*chirality)*(A*chirality)=(A*(chirality*A))*chirality by noncomm_ring,A_chi]
 rw [show A*(A*chirality)*chirality=(A*A)*(chirality*chirality) by noncomm_ring,A_sq,chi_sq,one_mul,Lone]
lemma twist_sq:twist*twist=1:=by rw [twist,SS,chi_sq,Lone]
lemma chi2:chi*chi=1:=by rw [chi,LL,chi_sq,Lone]
lemma B_K:B*K= -(K*B):=by
 unfold B K
 rw [SJ,JS,neg_neg]
 apply congrArg Xf
 rw [mul_assoc,W_chi,←mul_assoc,←WA,mul_assoc]
lemma K4:K*G 4=G 4*K:=by rw [K,G,JL,LJ,W4]
lemma B_chi:chi*B=B*chi:=by
 rw [chi,B,LS,SL]
 apply congrArg Sf
 rw [←mul_assoc,A_chi,mul_assoc]
lemma K_chi:chi*K=K*chi:=by rw [chi,K,LJ,JL,W_chi]
lemma G_chi(i:Fin 5):chi*G i= -(G i*chi):=by rw [chi,G,LL,LL,g_chi,Lneg]
lemma bare_chi:bareB*chi=B:=by rw [bareB,chi,SL,B]
lemma G_sq(i:Fin 5):G i*G i=(η i:ℂ) • (1:M64):=by rw [G,LL,g_sq,Lsmul,Lone]
lemma B_move(i:Fin 5):B*G i=(if i=0∨i=1 then (1:ℂ) else -1) • (G i*B):=by
 rw [B,G,SL,LS,mul_assoc,g_chi]
 rw [mul_neg,←mul_assoc]
 -- avoid unfolding pair in the move
 change Sf (-(A*g i*chirality))=_
 rw [A_move,smul_mul_assoc,Sneg,Ssmul,mul_assoc]
 split_ifs <;>simp
lemma B0:B*G 0=twist*G 1:=by
 change Sf (A*chirality)*Lf (g 0)=Sf chirality*Lf (g 1)
 rw [SL,SL]
 apply congrArg Sf
 rw [mul_assoc,g_chi,mul_neg,←mul_assoc,A]
 have E:g 0*g 1*g 0=g 1:=by
  rw [mul_assoc,g_anti (i:=1) (j:=0) (by decide),mul_neg,←mul_assoc,g_sq]
  norm_num [η]
 rw [E,g_chi]
lemma B1:B*G 1=twist*G 0:=by
 change Sf (A*chirality)*Lf (g 1)=Sf chirality*Lf (g 0)
 rw [SL,SL]
 apply congrArg Sf
 rw [mul_assoc,g_chi,mul_neg]
 calc
  _= -(g 0*(g 1*g 1)*chirality):=by unfold A;noncomm_ring
  _=_:=by rw [g_sq,g_chi];norm_num [η]
#print axioms B_sq
#print axioms K_sq
#print axioms B_K
#print axioms B_move
#print axioms B0
#print axioms B1
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
