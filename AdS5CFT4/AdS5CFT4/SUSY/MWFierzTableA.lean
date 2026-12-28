import AdS5CFT4.SUSY.MWFierzTableData

/-! Structural derivation of the actual small A tables, using
the common two-by-two Pauli blocks. This replaces a timed-out
entrywise expansion of products of the 4x4 matrices. There are
only three true 2x2 products; all remaining entries are reads
of literal block matrices. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin SchurKK

def eps:Bispinor:=!![0,1;-1,0]
def es:Fin 3→Bispinor:=![!![1,0;0,-1],!![Complex.I,0;0,Complex.I],!![0,-1;-1,0]]
lemma eps_sig(i:Fin 3):eps*sig i=es i:=by
 fin_cases i <;> ext a b <;>fin_cases a <;>fin_cases b <;>
 norm_num [eps,sig,es,pauli,Matrix.mul_apply,Fin.sum_univ_two]
lemma I_sig:Complex.I • sig 1=eps:=by
 ext a b
 fin_cases a <;>fin_cases b <;>norm_num [eps,sig,pauli,Matrix.smul_apply,smul_eq_mul,Complex.I_mul_I]

lemma JA_block:JA=fromBlocks eps 0 0 (-eps):=by
 have A:ga 2=off 1:=by simp [ga,scaleA,Γ]
 have B:ga 4=fourth:=by simp [ga,scaleA,Γ]
 rw [JA,A,B]
 simp [off,fourth,Matrix.fromBlocks_multiply,mul_smul_comm,smul_neg,neg_smul,I_sig]
lemma JS_factor:JS= -(JA*Γ 0):=by
 unfold JS JA
 have H:=τ_pair (1:Fin 4) (3:Fin 4)
 change τ 1*τ 3=Γ 2*Γ 4 at H
 rw [H,show τ 4= -Γ 0 from τ_last,mul_neg]
 simp [ga,scaleA]
lemma JS_block:JS=fromBlocks (-eps) 0 0 (-eps):=by
 rw [JS_factor,JA_block]
 simp [Γ,radial,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]

def Apart:Fin 5→M:=![
 fromBlocks ((-Complex.I) • eps) 0 0 ((-Complex.I) • eps),
 fromBlocks 0 (es 0) (-(es 0)) 0,
 fromBlocks 0 (es 1) (-(es 1)) 0,
 fromBlocks 0 (es 2) (-(es 2)) 0,
 fromBlocks 0 ((-Complex.I) • eps) ((-Complex.I) • eps) 0]
lemma Apart_true(i:Fin 5):JA*ga i=Apart i:=by
 rw [JA_block]
 fin_cases i <;>
 simp [ga,scaleA,Γ,radial,off,fourth,Apart,Matrix.fromBlocks_multiply,Matrix.fromBlocks_smul,
   Matrix.fromBlocks_neg,eps_sig,mul_smul_comm,smul_mul_assoc,smul_neg,neg_smul]
lemma JA_read(p q:Spin):JA p q=ev (tabJA (code p) (code q)):=by
 rw [JA_block]
 rcases p with p|p <;>rcases q with q|q <;>fin_cases p <;>fin_cases q <;>
 norm_num [eps,code,tabJA,ev,Matrix.neg_apply]
lemma JS_read(p q:Spin):JS p q=ev (tabJS (code p) (code q)):=by
 rw [JS_block]
 rcases p with p|p <;>rcases q with q|q <;>fin_cases p <;>fin_cases q <;>
 norm_num [eps,code,tabJS,ev,Matrix.neg_apply]
lemma A_read(i:Fin 5)(p q:Spin):(JA*ga i) p q=ev (tabA i (code p) (code q)):=by
 rw [Apart_true]
 fin_cases i <;>rcases p with p|p <;>rcases q with q|q <;>fin_cases p <;>fin_cases q <;>
 norm_num [Apart,eps,es,code,tabA,ev,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
#print axioms JA_block
#print axioms Apart_true
#print axioms JA_read
#print axioms JS_read
#print axioms A_read
end AdS5CFT4.SUSY.MWFierz
