import AdS5CFT4.SUSY.RankHardIntertwiner
/-! Original four 4d-Majorana flavour Yukawa matrices in
arXiv:1611.04603 Eqs.(2.17),(3.15),(3.17), after physical MW
decomposition. On complexification the literal negative Nahm
pole gives −G_i L_i/z. Same actual finite colour spaces as
the bosons but a *linear signed* Dirac mass, not its square. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex BigOperators
def G1:M4:=!![0,0,-I,0;0,0,0,I;I,0,0,0;0,-I,0,0]
def G2:M4:=!![0,0,0,I;0,0,I,0;0,-I,0,0;-I,0,0,0]
def G3:M4:=!![0,-I,0,0;I,0,0,0;0,0,0,-I;0,0,I,0]
def G:Fin 3→M4:=![G1,G2,G3]
def Uferm:M4:=!![0,-I,-1,0;0,1,I,0;-1,0,0,I;I,0,0,-1]
theorem Uferm_left:Ufermᴴ*Uferm=(2:ℂ)•(1:M4):=by
 ext i j;fin_cases i <;>fin_cases j <;>
  norm_num [Uferm,Matrix.mul_apply,Fin.sum_univ_four,Matrix.conjTranspose_apply,
    Matrix.one_apply,Complex.I_mul_I]
theorem Uferm_right:Uferm*Ufermᴴ=(2:ℂ)•(1:M4):=by
 ext i j;fin_cases i <;>fin_cases j <;>
  norm_num [Uferm,Matrix.mul_apply,Fin.sum_univ_four,Matrix.conjTranspose_apply,
    Matrix.one_apply,Complex.I_mul_I]
theorem original_fermion_intertwiner(i:Fin 3):(-G i)*Uferm=Uferm*P i:=by
 fin_cases i <;>ext a b <;>fin_cases a <;>fin_cases b <;>
  norm_num [G,G1,G2,G3,Uferm,P,P1,P2,P3,Matrix.mul_apply,Fin.sum_univ_four,Matrix.neg_apply,Complex.I_mul_I]
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def fToOrig(v:Field V):Field V:=fa Uferm v
def fFromOrig(v:Field V):Field V:=(1/2:ℂ)•fa Ufermᴴ v
theorem f_from_to(v:Field V):fFromOrig (fToOrig v)=v:=by
 unfold fFromOrig fToOrig
 rw [←fa_mul,Uferm_left,fa_scale,fa_one,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
theorem f_to_from(v:Field V):fToOrig (fFromOrig v)=v:=by
 unfold fFromOrig fToOrig
 rw [fa_smul_field,←fa_mul,Uferm_right,fa_scale,fa_one,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
def fSigned(E F Z:Op V)(v:Field V):Field V:=spin4 (fun i=>-G i) E F Z v
theorem actual_fermion_intertwiner(E F Z:Op V)(v:Field V):
 fSigned E F Z (fToOrig v)=fToOrig (spin4 P E F Z v):=by
 unfold fSigned spin4 fToOrig
 have H(i:Fin 3):fa (-G i) (ca (cart E F Z i) (fa Uferm v))=
   fa Uferm (fa (P i) (ca (cart E F Z i) v)):=by
  rw [←fa_comm_color,←fa_mul,original_fermion_intertwiner,fa_mul]
 simp_rw [H]
 rw [Fin.sum_univ_three,Fin.sum_univ_three,fa_add,fa_add]
theorem actual_fermion_split(E F Z:Op V)(v:Field V):
 fSigned E F Z v=fToOrig (join (spinDot E F Z (top (fFromOrig v)))
                                (spinDot E F Z (bot (fFromOrig v)))):=by
 nth_rewrite 1 [←f_to_from v]
 rw [actual_fermion_intertwiner]
 congr 1
 rw [←top_spin,←bot_spin,join_split]
#print axioms Uferm_left
#print axioms Uferm_right
#print axioms original_fermion_intertwiner
#print axioms actual_fermion_intertwiner
#print axioms actual_fermion_split
end AdS5CFT4.SUSY.RankHard
