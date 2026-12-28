import AdS5CFT4.SUSY.SchurIIBLocalGamma
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! Literal 10d Clifford matrices in a local product coframe. The
convention agrees with arXiv:2004.02909 equations (16)–(19), including
the sign of the Lorentz factor and chiral volume. -/
noncomputable section
open Matrix
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
abbrev S16:=SchurKK.Spin×SchurKK.Spin
abbrev S32:=S16⊕S16
abbrev M16:=Matrix S16 S16 ℂ
abbrev M32:=Matrix S32 S32 ℂ
def aK(A:M):M16:=(1:M) ⊗ₖ A
def sK(A:M):M16:=A ⊗ₖ (1:M)
lemma aK_mul(A B:M):aK A*aK B=aK (A*B):=by rw [aK,aK,←Matrix.mul_kronecker_mul,one_mul,aK]
lemma sK_mul(A B:M):sK A*sK B=sK (A*B):=by rw [sK,sK,←Matrix.mul_kronecker_mul,one_mul,sK]
lemma aK_one:aK 1=1:=Matrix.one_kronecker_one
lemma sK_one:sK 1=1:=Matrix.one_kronecker_one
lemma aK_add(A B:M):aK (A+B)=aK A+aK B:=Matrix.kronecker_add _ _ _
lemma sK_add(A B:M):sK (A+B)=sK A+sK B:=Matrix.add_kronecker _ _ _
lemma aK_smul(z:ℂ)(A:M):aK (z • A)=z • aK A:=Matrix.kronecker_smul _ _ _
lemma sK_smul(z:ℂ)(A:M):sK (z • A)=z • sK A:=Matrix.smul_kronecker _ _ _
lemma aK_zero:aK 0=0:=by simp [aK]
lemma sK_zero:sK 0=0:=by simp [sK]
lemma crossK(A B:M):aK A*sK B=sK B*aK A:=by
 rw [aK,sK,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul]
 simp
def oddA(A:M):M32:=fromBlocks 0 (aK A) (aK A) 0
def oddS(A:M):M32:=fromBlocks 0 (Complex.I • sK A) ((-Complex.I) • sK A) 0
def evenA(A:M):M32:=fromBlocks (aK A) 0 0 (aK A)
def evenS(A:M):M32:=fromBlocks (sK A) 0 0 (sK A)
lemma aa(A B:M):oddA A*oddA B=evenA (A*B):=by
 simp [oddA,evenA,Matrix.fromBlocks_multiply,aK_mul]
lemma ss(A B:M):oddS A*oddS B=evenS (A*B):=by
 simp [oddS,evenS,Matrix.fromBlocks_multiply,sK_mul,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
lemma ea(A B:M):evenA A*oddA B=oddA (A*B):=by
 simp [evenA,oddA,Matrix.fromBlocks_multiply,aK_mul]
lemma es(A B:M):evenS A*oddS B=oddS (A*B):=by
 simp [evenS,oddS,Matrix.fromBlocks_multiply,sK_mul,mul_smul_comm]
lemma cross(A B:M):oddA A*oddS B+oddS B*oddA A=0:=by
 simp [oddA,oddS,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_zero,
       smul_mul_assoc,mul_smul_comm,crossK]
def GA(j:Fin 5):M32:=oddA (ga j)
def GS(j:Fin 5):M32:=oddS (τ j)
lemma evenA_add(A B:M):evenA A+evenA B=evenA (A+B):=by
 simp [evenA,Matrix.fromBlocks_add,aK_add]
lemma evenS_add(A B:M):evenS A+evenS B=evenS (A+B):=by
 simp [evenS,Matrix.fromBlocks_add,sK_add]
lemma evenA_zero:evenA 0=0:=by simp [evenA,aK_zero,Matrix.fromBlocks_zero]
lemma evenS_zero:evenS 0=0:=by simp [evenS,sK_zero,Matrix.fromBlocks_zero]
lemma evenA_smul_one(z:ℂ):evenA (z • 1)=z • (1:M32):=by
 rw [evenA,aK_smul,aK_one]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>simp [Matrix.one_apply]
lemma evenS_smul_one(z:ℂ):evenS (z • 1)=z • (1:M32):=by
 rw [evenS,sK_smul,sK_one]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>simp [Matrix.one_apply]
theorem aCliff(i j:Fin 5):
 GA i*GA j+GA j*GA i=if i=j then (if i=0 then (-2:ℂ) else 2) • (1:M32) else 0:=by
 rw [GA,GA,aa,aa,evenA_add,ga_cliff]
 split_ifs
 · exact evenA_smul_one _
 · exact evenA_smul_one _
 · exact evenA_zero
theorem sCliff(i j:Fin 5):
 GS i*GS j+GS j*GS i=if i=j then (2:ℂ) • (1:M32) else 0:=by
 rw [GS,GS,ss,ss,evenS_add,tau_cliff]
 split_ifs
 · exact evenS_smul_one _
 · exact evenS_zero
theorem crossCliff(i j:Fin 5):GA i*GS j+GS j*GA i=0:=cross _ _
def va:M32:=GA 0*GA 1*GA 2*GA 3*GA 4
def vs:M32:=GS 0*GS 1*GS 2*GS 3*GS 4
theorem aVolume:va=fromBlocks 0 (Complex.I • (1:M16)) (Complex.I • (1:M16)) 0:=by
 simp only [va,GA]
 rw [aa,ea,aa,ea,ga_volume,oddA,aK_smul,aK_one]
theorem sVolume:vs=fromBlocks 0 (Complex.I • (1:M16)) ((-Complex.I) • (1:M16)) 0:=by
 simp only [vs,GS]
 rw [ss,es,ss,es,tau_volume,oddS,sK_one]
def chirality:M32:=fromBlocks 1 0 0 (-1)
theorem volume_chirality:va*vs=chirality:=by
 rw [aVolume,sVolume]
 simp [chirality,Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
/-- In the paper's oriented frame F'_AdS=F'_sphere=1/L, where
F'=F_phys/4. The antisymmetric exterior Clifford contraction divided
by 5! uses increasing-index components, giving exactly va+vs
at L=1. This is the unit-radius mass contribution in Eq.(15).
No full interacting IIB action is claimed. -/
def rrUnit:M32:=(Complex.I/2) • (va+vs)
theorem rrUnit_exact:rrUnit=fromBlocks 0 (-1) 0 0:=by
 rw [rrUnit,aVolume,sVolume,Matrix.fromBlocks_add,Matrix.fromBlocks_smul]
 ext a b
 rcases a with a|a <;>rcases b with b|b <;>
 simp [Matrix.one_apply,←mul_assoc,Complex.I_mul_I] <;>split_ifs <;>ring_nf <;>simp [Complex.I_mul_I]
#print axioms aCliff
#print axioms sCliff
#print axioms crossCliff
#print axioms volume_chirality
#print axioms rrUnit_exact
end AdS5CFT4.SUSY.IIBSpin
