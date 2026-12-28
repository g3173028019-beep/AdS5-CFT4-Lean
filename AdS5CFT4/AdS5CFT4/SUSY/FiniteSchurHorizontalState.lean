import AdS5CFT4.SUSY.FiniteSchurStateConnection
/-! Actual normalized state derivative splits into the physical
orthogonal connection and an imaginary phase connection.
The horizontal part does not depend on the positive seed gauge
used to obtain the local branch. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def statePhase(v:ℝ→Option I→ℂ)(t:ℝ):ℂ:=overlap (v t) (tangentVec v t)
def horizontalVec(v:ℝ→Option I→ℂ)(t:ℝ):Option I→ℂ:=
  tangentVec v t-statePhase v t • v t

theorem actual_state_phase_imaginary(v:ℝ→Option I→ℂ)(t:ℝ)
    (N:∀ᶠ u in 𝓝 t,normVecSq (v u)=1)
    (D:∀i,DifferentiableAt ℝ (fun u=>v u i) t):
    (statePhase v t).re=0:=by
  have J(i:Option I):HasDerivAt (fun u=>v u i) (tangentVec v t i) t:=(D i).hasDerivAt
  have L(i:Option I):HasDerivAt (fun u=>star (v u i)*v u i)
    (star (tangentVec v t i)*v t i+star (v t i)*tangentVec v t i) t:=
    ((Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t (J i)).mul (J i)
  have S:HasDerivAt (fun u=>overlap (v u) (v u))
    (overlap (tangentVec v t) (v t)+statePhase v t) t:=by
    have U:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>L i)
    convert U using 1
    · funext u
      simp [overlap,dotProduct,Finset.sum_apply]
    · simp [statePhase,overlap,dotProduct,Finset.sum_add_distrib]
  have A:(fun u=>overlap (v u) (v u))=ᶠ[𝓝 t](fun _=> (1:ℂ)):=by
    filter_upwards [N] with u hu
    exact overlap_self_normalized _ hu
  have K:=S.unique ((hasDerivAt_const t (1:ℂ)).congr_of_eventuallyEq A)
  have B:overlap (tangentVec v t) (v t)=star (statePhase v t):=by
    unfold statePhase overlap
    rw [star_dotProduct]
  rw [B] at K
  have Q:=congrArg Complex.re K
  simp [Complex.star_def] at Q
  linarith

theorem actual_horizontal_orthogonal(v:ℝ→Option I→ℂ)(t:ℝ)(N:normVecSq (v t)=1):
    overlap (v t) (horizontalVec v t)=0:=by
  unfold horizontalVec overlap
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have J:=overlap_self_normalized (v t) N
  unfold overlap at J
  rw [J,mul_one]
  exact sub_self _

lemma horizontal_split(v:ℝ→Option I→ℂ)(t:ℝ):
    tangentVec v t=horizontalVec v t+statePhase v t • v t:=by
  unfold horizontalVec
  abel

theorem actual_horizontal_marginal_read(H C:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)
    (t e a:ℝ)(hH:(H t).IsHermitian)
    (he:∀ᶠ u in 𝓝 t,H u *ᵥ v u=(E u:ℂ) • v u)
    (dE:HasDerivAt E e t)(dH:∀i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t)
    (dv:∀i,DifferentiableAt ℝ (fun u=>v u i) t)
    (w:Option I→ℂ)(hw:H t *ᵥ w=(a:ℂ) • w)(gap:a≠E t):
    overlap w (horizontalVec v t)=
      (-(2*Real.pi^2:ℝ):ℂ)*mixedRead w (C t) (v t)/((E t:ℂ)-(a:ℂ)):=by
  have A:=actual_distinct_eigen_overlap (H t) hH a (E t) w (v t) hw he.self_of_nhds gap
  have B:=actual_marginal_offdiag_connection H C E v t e a hH he dE dH dv w hw gap
  unfold overlap at A B
  unfold horizontalVec overlap
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,A,mul_zero,sub_zero]
  exact B

#print axioms actual_state_phase_imaginary
#print axioms actual_horizontal_orthogonal
#print axioms actual_horizontal_marginal_read
end AdS5CFT4.SUSY.FiniteSchur
