import AdS5CFT4.SUSY.FiniteSchurLocalMarginal
/-! The actual constructed marginal path admits a genuine spectral
connection. Differentiate its literal finite Hermitian eigenvalue
equation on an open interval, then project onto an actual different
energy eigenstate. No derivative of the complementary basis is
necessary. -/
noncomputable section
open BigOperators Matrix Filter Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def tangentVec(v:ℝ→Option I→ℂ)(t:ℝ):Option I→ℂ:=fun i=>deriv (fun u=>v u i) t

lemma actual_state_equation_jet(H:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)
    (t e:ℝ)(D:HMat I)
    (h:∀ᶠ u in 𝓝 t,H u *ᵥ v u=(E u:ℂ) • v u)
    (dE:HasDerivAt E e t)(dH:∀i j,HasDerivAt (fun u=>H u i j) (D i j) t)
    (dv:∀i,DifferentiableAt ℝ (fun u=>v u i) t):
    D *ᵥ v t+H t *ᵥ tangentVec v t=(e:ℂ) • v t+(E t:ℂ) • tangentVec v t:=by
  funext i
  have V(j:Option I):HasDerivAt (fun u=>v u j) (tangentVec v t j) t:=(dv j).hasDerivAt
  have L:HasDerivAt (fun u=>(H u *ᵥ v u) i)
      ((D *ᵥ v t) i+(H t *ᵥ tangentVec v t) i) t:=by
    have J:=HasDerivAt.sum (u:=Finset.univ)
      (fun j _=>(dH i j).mul (V j))
    convert J using 1
    · funext u
      simp [Matrix.mulVec,dotProduct,Finset.sum_apply]
    · simp [Matrix.mulVec,dotProduct,Finset.sum_add_distrib]
  have R:HasDerivAt (fun u=>((E u:ℂ) • v u) i)
      ((e:ℂ)*v t i+(E t:ℂ)*tangentVec v t i) t:=(dE.ofReal_comp).mul (V i)
  have J:(fun u=>(H u *ᵥ v u) i)=ᶠ[𝓝 t](fun u=>((E u:ℂ) • v u) i):=by
    filter_upwards [h] with u hu
    exact congrFun hu i
  exact L.unique (R.congr_of_eventuallyEq J)

lemma actual_distinct_eigen_overlap(H:HMat I)(h:H.IsHermitian)(a b:ℝ)
    (u v:Option I→ℂ)(ha:H *ᵥ u=(a:ℂ) • u)(hb:H *ᵥ v=(b:ℂ) • v)(ne:a≠b):
    overlap u v=0:=by
  have L:=left_eigen_read H h a u v ha
  unfold mixedRead at L
  rw [hb] at L
  unfold overlap at L
  rw [dotProduct_smul,smul_eq_mul] at L
  have J:((a:ℂ)-(b:ℂ))*(star u ⬝ᵥ v)=0:=by linear_combination -L
  exact (mul_eq_zero.mp J).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ne))

lemma actual_marginal_mixed_read(u v:Option I→ℂ)(C:HMat I):
    mixedRead u (marginalMatrix C) v=(-(2*π^2:ℝ):ℂ)*mixedRead u C v:=by
  have M:marginalMatrix C=((- (2*π^2:ℝ):ℂ)) • C:=by
    ext i j
    rw [marginalMatrix,MarginalSpectral.actual_cylinder_read]
    simp [Complex.real_smul,neg_mul]
  rw [M]
  unfold mixedRead overlap
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem actual_marginal_offdiag_connection(H C:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)
    (t e a:ℝ)(hH:(H t).IsHermitian)
    (he:∀ᶠ u in 𝓝 t,H u *ᵥ v u=(E u:ℂ) • v u)
    (dE:HasDerivAt E e t)(dH:∀i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t)
    (dv:∀i,DifferentiableAt ℝ (fun u=>v u i) t)
    (w:Option I→ℂ)(hw:H t *ᵥ w=(a:ℂ) • w)(gap:a≠E t):
    overlap w (tangentVec v t)=
      (-(2*π^2:ℝ):ℂ)*mixedRead w (C t) (v t)/((E t:ℂ)-(a:ℂ)):=by
  have L:=congrArg (overlap w) (actual_state_equation_jet H E v t e (marginalMatrix (C t)) he dE dH dv)
  unfold overlap at L
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at L
  have A:=left_eigen_read (H t) hH a w (tangentVec v t) hw
  unfold mixedRead overlap at A
  have O:=actual_distinct_eigen_overlap (H t) hH a (E t) w (v t) hw he.self_of_nhds gap
  unfold overlap at O
  rw [A,O] at L
  have B:=actual_marginal_mixed_read w (v t) (C t)
  unfold mixedRead overlap at B
  rw [B, mul_zero,zero_add] at L
  unfold mixedRead overlap
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast gap.symm))).mpr
  linear_combination L.symm

#print axioms actual_state_equation_jet
#print axioms actual_marginal_offdiag_connection
end AdS5CFT4.SUSY.FiniteSchur
