import AdS5CFT4.Protected.SO6TwentyWeightedPacketGram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace AdS5CFT4.Protected.TwentyKSource.Long
open AdS5CFT4.Protected.TwentyKSource Matrix Finset MvPolynomial
open scoped Classical ComplexConjugate
variable {ι a:Type*}[Fintype ι][DecidableEq ι][Fintype a][DecidableEq a]

def state20(Z:ZFields a ι)(i:Fin 4):P ι:= (∑ t:F,packet Z i 0 t)-(∑ t:F,packet Z i 1 t)
theorem actual_split20(Z:ZFields a ι)(i:Fin 4):state20 Z i=diagP Z i+wrow Z i:=by
 unfold state20 diagP wrow rsum
 simp [lo,hi,Fin.sum_univ_six,Fin.sum_univ_four,packet_sym Z i 1 0] <;>ring
lemma actual_C20(Z:ZFields a ι):state20 Z 2=sourceC (ι:=ι) 0 1:=by rw [actual_split20,actual_C_split Z]
lemma actual_E20(Z:ZFields a ι):state20 Z 3=sourceE (ι:=ι) 0 1:=by rw [actual_split20,actual_E_split Z]

def tt20(n:ℂ):ℂ:=4*d n*(n^4-6*n^2+18)/n^2
def td20(n:ℂ):ℂ:=8*d n*(2*n^2-3)/n
def dd20(n:ℂ):ℂ:=8*d n*(n^2+1)
def diagTab(n:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![tt20 n,tt20 n,td20 n,td20 n;tt20 n,tt20 n,td20 n,td20 n;
 td20 n,td20 n,dd20 n,dd20 n;td20 n,td20 n,dd20 n,dd20 n]
/-- Independent actual same-flavor original Hermitian frame Gaussian
packet Gram from historical SO6SingleFlavorFrame + SO6SingletMeasuredGram.
The two kinds A=B=T₄, C=E=T₂² in each diagonal flavor are the same
actual packet fields; no equality of generic states is assumed. -/
def DiagFacts(n:ℂ)(Z:ZFields a ι):Prop:=∀ s:F,∀ i j:Fin 4,Gaussian.inner (packet Z i s s) (packet Z j s s)=diagTab n i j

theorem diag_gram20(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(D:DiagFacts n Z)(i j:Fin 4):
 Gaussian.inner (diagP Z i) (diagP Z j)=2*diagTab n i j:=by
 have E:Gaussian.inner (packet Z i 0 0) (packet Z j 1 1)=0:=G.orth i j 0 0 1 1 (by norm_num [flavorMatch])
 have F:Gaussian.inner (packet Z i 1 1) (packet Z j 0 0)=0:=G.orth i j 1 1 0 0 (by norm_num [flavorMatch])
 unfold diagP
 rw [iSubL,iSubR,iSubR,D 0 i j,D 1 i j,E,F]
 ring
lemma row_orth_diag(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(i j:Fin 4):Gaussian.inner (wrow Z i) (diagP Z j)=0:=by
 rw [inner_swap_all,diagP_orth n Z G,map_zero]

def measured20(Z:ZFields a ι):Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>Gaussian.inner (state20 Z i) (state20 Z j)
def closed20(n:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 let D:=d n
 !![16*D*(n^4-5*n^2+15)/n^2,8*D*(n^4-10*n^2+30)/n^2,16*D*(4*n^2-5)/n,16*D*(3*n^2-5)/n;
 8*D*(n^4-10*n^2+30)/n^2,8*D*(3*n^4-10*n^2+30)/n^2,16*D*(2*n^2-5)/n,16*D*(4*n^2-5)/n;
 16*D*(4*n^2-5)/n,16*D*(2*n^2-5)/n,16*D*(3*n^2-1),16*D*(n^2+3);
 16*D*(3*n^2-5)/n,16*D*(4*n^2-5)/n,16*D*(n^2+3),16*D*(2*n^2+1)]

theorem actual_measured20(n:ℂ)(N:n≠0)(Z:ZFields a ι)(G:PairFacts n Z)(D:DiagFacts n Z):measured20 Z=closed20 n:=by
 ext i j
 change Gaussian.inner (state20 Z i) (state20 Z j)=closed20 n i j
 rw [actual_split20,actual_split20,addL,addR,addR,diag_gram20 n Z G D,diagP_orth n Z G,row_orth_diag n Z G,actual_weighted_gram n Z G]
 fin_cases i <;>fin_cases j <;>norm_num [closed20,diagTab,tt20,td20,dd20,tab,d] <;>field_simp [N] <;>ring

theorem actual_det20(n:ℂ)(N:n≠0):(closed20 n).det=409600*n^2*(n^2-9)*(n^2-4)^2*(n^2-1)^4:=by
 unfold closed20
 rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,d]
 field_simp [N] <;>ring

theorem actual_nondegenerate20(N:ℕ)(H:4≤N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z)(D:DiagFacts (N:ℂ) Z):(measured20 Z).det≠0:=by
 have J:4≤(N:ℝ):=by exact_mod_cast H
 have C:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have A:(N:ℂ)^2-9≠0:=by exact_mod_cast (show (N:ℝ)^2-9≠0 by nlinarith)
 have B:(N:ℂ)^2-4≠0:=by exact_mod_cast (show (N:ℝ)^2-4≠0 by nlinarith)
 have E:(N:ℂ)^2-1≠0:=by exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 rw [actual_measured20 _ C Z G D,actual_det20 _ C]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ C)) A) (pow_ne_zero _ B)) (pow_ne_zero _ E)

/-- Nonzero true Gaussian Gram implies independence of the four
actual local polynomial operators, not a presumed formal trace basis. -/
theorem actual_independent20(N:ℕ)(H:4≤N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z)(D:DiagFacts (N:ℂ) Z)(v:Fin 4→ℂ)
 (A:(∑ j:Fin 4,C (v j)*state20 Z j)=0):v=0:=by
 apply Matrix.mulVec_injective_of_det_ne_zero (M:=measured20 Z) (actual_nondegenerate20 N H Z G D)
 rw [Matrix.mulVec_zero]
 funext i
 change (∑ j:Fin 4,Gaussian.inner (state20 Z i) (state20 Z j)*v j)=0
 calc
  _ = Gaussian.inner (state20 Z i) (∑ j:Fin 4,C (v j)*state20 Z j) := by
    rw [iSumR];simp_rw [iScalarR];apply sum_congr rfl;intro j _;ring
  _ = 0 := by rw [A,zeroR]

#print axioms actual_split20
#print axioms actual_measured20
#print axioms actual_det20
#print axioms actual_independent20
end AdS5CFT4.Protected.TwentyKSource.Long
