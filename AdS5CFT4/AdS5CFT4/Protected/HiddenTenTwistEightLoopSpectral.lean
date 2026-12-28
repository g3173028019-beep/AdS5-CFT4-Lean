import AdS5CFT4.Protected.HiddenTenTwistEightLoopMoments
/-! Independent spectral reconstruction of the mixed
unitarity cut from actual previously measured mode data.
Eigenvector signs need not agree between external channels. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.EightLoop
open Matrix Finset
def wgram:Fin 3→ℝ:=![1/882,1/63,2/105]
def modes:Mat:=!![7,-4,84;-4,1,18;5,1,5]
def energies:Fin 3→ℝ:=![-210,-15/2,-1]
def norms:Fin 3→ℝ:=![11/14,13/245,286/21]
def overlap(p a:Fin 3):ℝ:=wgram p*modes p a
def weight(p q a:Fin 3):ℝ:=overlap p a*overlap q a/norms a

theorem norm_pos(a:Fin 3):0<norms a:=by fin_cases a <;>norm_num [norms]
theorem independently_gram(p q:Fin 3):
 (∑a,weight p q a)=gram p q:=by
 fin_cases p <;>fin_cases q <;>
  norm_num [weight,overlap,modes,wgram,norms,gram,Fin.sum_univ_succ]
theorem independently_tree(p q:Fin 3):
 (∑a,weight p q a*energies a)=tree p q:=by
 fin_cases p <;>fin_cases q <;>
  norm_num [weight,overlap,modes,wgram,norms,energies,tree,Fin.sum_univ_succ]

theorem independently_loop(p q:Fin 3):
 (∑a,weight p q a*energies a^2/2)=cut p q:=by
 rw [measured_all_six]
 fin_cases p <;>fin_cases q <;>
  norm_num [weight,overlap,modes,wgram,norms,energies,Fin.sum_univ_succ]

/-- Explicit squares for a real source superposition, with
no positivity assumption on individual off-diagonal weights. -/
theorem source_quadratic(x y z:ℝ):
 (523/294:ℝ)*x^2+2*(-397/28)*x*y+2*(127/6)*x*z+
 (6343/56:ℝ)*y^2+2*(-4747/28)*y*z+(10699/42:ℝ)*z^2=
  (∑a:Fin 3,(energies a)^2/(2*norms a)*
    (x*overlap 0 a+y*overlap 1 a+z*overlap 2 a)^2):=by
 norm_num [Fin.sum_univ_succ,overlap,wgram,modes,norms,energies]
 ring
theorem source_nonnegative(x y z:ℝ):
 0≤(523/294:ℝ)*x^2+2*(-397/28)*x*y+2*(127/6)*x*z+
 (6343/56:ℝ)*y^2+2*(-4747/28)*y*z+(10699/42:ℝ)*z^2:=by
 rw [source_quadratic]
 exact sum_nonneg fun a _=>mul_nonneg (div_nonneg (sq_nonneg _) (by positivity [norm_pos a])) (sq_nonneg _)

#print axioms independently_loop
#print axioms source_quadratic
#print axioms source_nonnegative
end AdS5CFT4.Protected.HiddenTen.EightLoop
