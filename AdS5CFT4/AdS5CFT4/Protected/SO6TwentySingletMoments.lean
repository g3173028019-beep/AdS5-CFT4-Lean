import AdS5CFT4.Protected.SO6TwentySingletSource
/-! The finite-N singlet component of two normalized 20' external
operators, with internal lower-degree contractions removed. These
are exact Gaussian-weighted spectral moments in the closed pure
scalar one-loop sector, not a single inferred anomalous dimension. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def twentySource : Fin 4→ℂ:=![0,0,-1/6,1]
def twentyImage : Fin 4→ℂ:=![16,-16,0,0]

theorem actual_row_action(n:ℂ): (d2Rows n).transpose *ᵥ twentySource=twentyImage:=by
 ext i;fin_cases i <;>norm_num [d2Rows,twentySource,twentyImage,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;>ring

theorem source_state_read(B:TraceBasis N ι):
 linearState B twentySource=(∑s:Fin 6,∑t:Fin 6,twenty s t*twenty s t:R ι):=by
 rw [actual_singlet_source,←frame_C B,←frame_E B,frame_C_full B,frame_E_full B]
 unfold linearState twentySource
 simp [Fin.sum_univ_four,map_div₀,map_neg,map_ofNat]
 rw [show (-1/6:ℂ)= -(1/6) by ring,map_neg]
 ring

def m0(n:ℝ):ℝ:=160*(n^2-1)*(3*n^2-1)/3
def m1(n:ℝ):ℝ:= -2560*n*(n^2-1)
def m2(n:ℝ):ℝ:=46080*n^2*(n^2-1)

theorem measured_moments(B:TraceBasis N ι)(H:HermitianColor B)(hN:0<N):
 Gaussian.inner (linearState B twentySource) (linearState B twentySource)=(m0 N:ℂ) ∧
 Gaussian.inner (linearState B twentySource) (linearState B twentyImage)=(m1 N:ℂ) ∧
 Gaussian.inner (linearState B twentyImage) (linearState B twentyImage)=(m2 N:ℂ):=by
 simp only [linear_state_gram,actual_closedGram B H hN]
 constructor
 · norm_num [closedGram,twentySource,Fin.sum_univ_four,m0,map_neg,map_div₀,map_ofNat,Complex.ofReal_sub,Complex.ofReal_mul]
   ring
 constructor
 · norm_num [closedGram,twentySource,twentyImage,Fin.sum_univ_four,m1,map_neg,map_div₀,map_ofNat,Complex.ofReal_sub,Complex.ofReal_mul]
   field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']
   ring
 · norm_num [closedGram,twentyImage,Fin.sum_univ_four,m2,map_neg,map_ofNat,Complex.ofReal_sub,Complex.ofReal_mul]
   field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']
   ring

/-- One external component has norm 2d times the rank 20
orthogonal projector. The squared normalization of the bare
singlet contraction is (2d)^2·20. -/
theorem normalized_tree_weight(n:ℝ)(h:2≤n):
 m0 n/(80*(n^2-1)^2)=2+4/(3*(n^2-1)):=by
 have H:n^2-1≠0:=by nlinarith
 unfold m0
 field_simp [H];ring

theorem normalized_mean(n:ℝ)(h:2≤n):m1 n/m0 n= -48*n/(3*n^2-1):=by
 have A:n^2-1≠0:=by nlinarith
 have B:3*n^2-1≠0:=by nlinarith
 unfold m1 m0
 field_simp [A,B];ring
theorem normalized_variance(n:ℝ)(h:2≤n):
 m2 n/m0 n-(m1 n/m0 n)^2=288*n^2*(9*n^2-11)/(3*n^2-1)^2:=by
 rw [normalized_mean n h]
 have A:n^2-1≠0:=by nlinarith
 have B:3*n^2-1≠0:=by nlinarith
 unfold m2 m0
 field_simp [A,B];ring
theorem variance_pos(n:ℝ)(h:2≤n):
 0<m2 n/m0 n-(m1 n/m0 n)^2:=by
 rw [normalized_variance n h]
 exact div_pos (by have U:0<n^2:=by positivity
                   have V:0<9*n^2-11:=by nlinarith
                   positivity) (sq_pos_of_ne_zero (by nlinarith))

#print axioms actual_row_action
#print axioms source_state_read
#print axioms measured_moments
#print axioms normalized_variance
#print axioms variance_pos
end AdS5CFT4.Protected.RectangularGram
