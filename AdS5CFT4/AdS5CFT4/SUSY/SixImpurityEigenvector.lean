import AdS5CFT4.SUSY.SixImpurityRootBranch
/-! Explicit nonzero, continuous coefficient eigenvector
of the real truncated two-loop pencil. Cross the first two
literal rows; the third component of its row read is the
actual determinant. At t=0 the first coefficient is 2ω/N,
so every selected simple positive root admits this chart. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix Filter
open scoped Topology BigOperators

def rows {R:Type*}[Field R](n t x:R):Matrix (Fin 3) (Fin 3) R:=
  x • (1:Matrix (Fin 3) (Fin 3) R)-pencil n t
def eigvec {R:Type*}[Field R](n t x:R):Fin 3→R:=
  let A:=rows n t x
  ![A 0 1*A 1 2-A 0 2*A 1 1,
    A 0 2*A 1 0-A 0 0*A 1 2,
    A 0 0*A 1 1-A 0 1*A 1 0]

lemma cross_rows {R:Type*}[Field R](n t x:R):
    rows n t x *ᵥ eigvec n t x=![0,0,char n t x]:=by
  change _=![0,0,(rows n t x).det]
  unfold eigvec
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.det_fin_three] <;>ring

theorem cross_eigen {R:Type*}[Field R](n t x:R)(H:char n t x=0):
    pencil n t *ᵥ eigvec n t x=x • eigvec n t x:=by
  have T:=cross_rows n t x
  rw [H] at T
  have Z:(![0,0,0]:Fin 3→R)=0:=by funext i;fin_cases i <;>rfl
  rw [Z,rows,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at T
  exact T.symm

lemma vec_first_zero {n:ℝ}(hn:n≠0)(x:ℝ):eigvec n 0 x 0=2*x/n:=by
  unfold eigvec rows pencil D2Mat D4Mat
  simp [Matrix.one_apply]
  field_simp [hn]
  ring

lemma eigvec_continuous (n:ℝ):Continuous (fun q:ℝ×ℝ=>eigvec n q.1 q.2):=by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> unfold eigvec rows pencil D2Mat D4Mat <;>
    simp [Matrix.one_apply] <;>fun_prop

#print axioms cross_eigen
#print axioms eigvec_continuous
end AdS5CFT4.SUSY.SixImpurity
