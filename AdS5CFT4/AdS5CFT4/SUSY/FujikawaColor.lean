import AdS5CFT4.SUSY.FujikawaDensity
import AdS5CFT4.Gauge.BackgroundColorTrace
import AdS5CFT4.SUSY.N1TrialRCubic
/-! Finite rank commuting Cartan field in the actual adjoint
matrix representation. Each ordered pair (i,j) has signed
charges B_i−B_j and C_i−C_j in the same two real flux planes.
Their chiral heat density, not the bosonic W determinant,
adds over all colour eigenvectors. The centre is uncharged.
-/
noncomputable section
open scoped Matrix Kronecker
namespace AdS5CFT4.SUSY.Fujikawa
open AdS5CFT4.Perturbative.AdjointBox
open AdS5CFT4.Gauge.Background
variable {N:ℕ}
def diagField(a:Fin N→ℝ):M N:=Matrix.diagonal fun i=>(a i:ℂ)
def root(a:Fin N→ℝ)(p:Fin N×Fin N):ℝ:=a p.1-a p.2
theorem actual_root_matrix(a:Fin N→ℝ):
 insertion (diagField a)=Matrix.diagonal fun p=>(root a p:ℂ):=by
 ext p q
 rcases p with ⟨i,j⟩;rcases q with ⟨k,l⟩
 by_cases A:i=k <;>by_cases B:j=l <;>
 simp [insertion,lr,diagField,root,Matrix.kronecker_apply,Matrix.transpose_apply,
  Matrix.diagonal_apply,Matrix.one_apply,A,B]
theorem actual_root_trace(a b:Fin N→ℝ):
 (∑p:Fin N×Fin N,(root a p*root b p:ℝ):ℂ)=
 (insertion (diagField a)*insertion (diagField b)).trace:=by
 rw [actual_root_matrix,actual_root_matrix,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
 push_cast
 rfl
theorem root_sum(a b:Fin N→ℝ):
 ∑p:Fin N×Fin N,root a p*root b p=
  2*(N:ℝ)*∑i:Fin N,a i*b i-2*(∑i:Fin N,a i)*(∑i:Fin N,b i):=by
 have E:=actual_root_trace a b
 rw [adjoint_bilinear] at E
 simp [diagField,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,←Complex.ofReal_sum,←Complex.ofReal_mul] at E
 exact_mod_cast E
def adjointDensity(a b:Fin N→ℝ)(s:ℝ):ℝ:=∑p:Fin N×Fin N,density (root a p) (root b p) s
theorem actual_adjoint_density(a b:Fin N→ℝ)(s:ℝ)(hs:0<s):
 adjointDensity a b s=(2*(N:ℝ)*∑i:Fin N,a i*b i-2*(∑i:Fin N,a i)*(∑i:Fin N,b i))/(4*Real.pi^2):=by
 simp_rw [adjointDensity,fun p=>exact_regulator (root a p) (root b p) s hs]
 rw [←Finset.sum_div,root_sum]
theorem actual_SU_density(a b:Fin N→ℝ)(s:ℝ)(hs:0<s)(ha:∑i:Fin N,a i=0):
 adjointDensity a b s=(N:ℝ)*(∑i:Fin N,a i*b i)/(2*Real.pi^2):=by
 rw [actual_adjoint_density a b s hs,ha]
 ring
/-- Central matrix modes have zero charge, hence no index
density, without deleting any diagonal pair by hand. -/
theorem central_zero(a b:Fin N→ℝ)(s:ℝ)(hs:0<s)(i:Fin N):
 density (root a (i,i)) (root b (i,i)) s=0:=by
 rw [exact_regulator _ _ _ hs]
 simp [root]
/-- Four actual Weyl species. Weighted chiral phase measure
variation is the selected one-loop Fujikawa input. For the
genuine preserved N=1 trial R current its mixed gauge anomaly
cancels; the common Konishi chiral-multiplet phase is distinct.
-/
def weighted(a b:Fin N→ℝ)(s:ℝ)(q:Fin 4→ℝ):ℝ:=
 ∑i:Fin 4,q i*adjointDensity a b s
def konishiQ:Fin 4→ℝ:=![0,1,1,1]
open AdS5CFT4.SUSY.Singleton.N1Trial
theorem actual_R_cancel(a b:Fin N→ℝ)(s x y:ℝ):
 weighted a b s (charge x y)=0:=by
 rw [weighted,←Finset.sum_mul,charge_sum,zero_mul]
theorem actual_Konishi(a b:Fin N→ℝ)(s:ℝ)(hs:0<s)(ha:∑i:Fin N,a i=0):
 weighted a b s konishiQ=3*(N:ℝ)*(∑i:Fin N,a i*b i)/(2*Real.pi^2):=by
 rw [weighted,←Finset.sum_mul,actual_SU_density a b s hs ha]
 norm_num [konishiQ,Fin.sum_univ_four]
 ring
/-- Same original cubic's classical phase variation. It
does not vanish, so the quantum measure term is not the
sole divergence of the interacting Konishi current.
-/
theorem actual_Konishi_classical(X Y Z:ColourMat N):
 dW X Y Z X Y Z=3*W X Y Z:=by
 simpa only [one_smul,show (1:ℂ)+1+1=3 by norm_num] using actual_cubic_weight (1:ℂ) 1 1 X Y Z
#print axioms actual_root_matrix
#print axioms actual_root_trace
#print axioms actual_SU_density
#print axioms actual_R_cancel
#print axioms actual_Konishi
#print axioms actual_Konishi_classical
end AdS5CFT4.SUSY.Fujikawa
