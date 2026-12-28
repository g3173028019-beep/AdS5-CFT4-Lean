import AdS5CFT4.SUSY.FiniteSchurContinuousState
import AdS5CFT4.SUSY.FiniteSchurFHDerivative
import AdS5CFT4.SUSY.FiniteSchurDifferentiableState
import AdS5CFT4.SUSY.MarginalSphereMatrix
/-! A genuine finite-packet marginal path of normalized eigenstates,
including their differentiability, from the measured Hermitian gap.
The raw dimension-four source derivative and fixed frame/connection
are physical input. For scalar primary entries the original cylinder
integral is exactly 2π² C; any other matrix entry here uses the
corresponding renormalized angular-average source and prescribed frame.
No assumption of differentiable eigenvectors or selected branch. -/
noncomputable section
open BigOperators Matrix Real
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def marginalMatrix(C:HMat I):HMat I := fun i j=> -MarginalSpectral.cylinderTransition (C i j)

lemma actual_marginal_expectation(v:Option I→ℂ)(C:HMat I):
    (mixedRead v (marginalMatrix C) v).re= -(2*π^2)*(mixedRead v C v).re:=by
  have M:marginalMatrix C=((- (2*π^2:ℝ):ℂ)) • C:=by
    ext i j
    rw [marginalMatrix,MarginalSpectral.actual_cylinder_read]
    simp [Complex.real_smul,neg_mul]
  rw [M]
  unfold mixedRead overlap
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem actual_differentiable_marginal_path(H C:ℝ→HMat I)(hH:∀t,(H t).IsHermitian)(g:ℝ)(hg:0<g)
    (hc:∀t i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|)
    (hB:∀t,∑i,couplingWeight (measuredCoupling (H t) (hH t)) i≤g^2/16)
    (dH:∀t i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t):
    ∃E:ℝ→ℝ,∃v:ℝ→Option I→ℂ,Continuous E∧Continuous v∧∀t,
      E t∈window (seedEnergy (H t)) g∧normVecSq (v t)=1∧
      H t *ᵥ v t=(E t:ℂ) • v t∧49/53≤Complex.normSq (v t none)∧
      0<(v t none).re∧(v t none).im=0∧
      HasDerivAt E (-(2*π^2)*(mixedRead (v t) (C t) (v t)).re) t∧
      ∀i,DifferentiableAt ℝ (fun u=>v u i) t:=by
  have cont(i j:Option I):Continuous (fun u=>H u i j):=
    continuous_iff_continuousAt.mpr fun t=>(dH t i j).continuousAt
  obtain ⟨E,cE,Exist⟩:=actual_hermitian_continuous_branch H hH g hg hc hB cont
  choose w hw using Exist
  have G(t:ℝ):∀i,E t≠compE (H t) (hH t) i:=
    selected_resolvent_gap (H t) (hH t) (E t) g hg (hc t) (hw t).1
  have D(t:ℝ):(resolvent (H t) (E t)).det≠0:=actual_resolvent_det _ _ _ (G t)
  let v:=fun t=>seedUnit (H t) (E t)
  have cv:Continuous v:=continuous_seedUnit H E cont cE D
  have hv(t:ℝ):normVecSq (v t)=1:=seedUnit_norm _ _
  have read(t:ℝ):H t *ᵥ v t=(E t:ℂ) • v t∧
    Complex.normSq (v t none)=Complex.normSq (w t none):=
    actual_seedUnit_read (H t) (hH t) (E t) (G t) (w t) (hw t).2.1 (hw t).2.2.1
  refine ⟨E,v,cE,cv,?_⟩
  intro t
  have phase:=seedUnit_phase (H t) (E t)
  refine ⟨(hw t).1,hv t,(read t).1,?_,phase.1,phase.2,?_,?_⟩
  · rw [(read t).2]
    exact (hw t).2.2.2.1
  · have J:=actual_real_FH_from_cont_state H E v t (marginalMatrix (C t)) (hH t)
      (fun u=>(read u).1) (hv t) cv.continuousAt (dH t)
    rwa [actual_marginal_expectation] at J
  · intro i
    have J:=actual_FH_from_cont_state H E v t (marginalMatrix (C t)) (hH t)
      (fun u=>(read u).1) (hv t) cv.continuousAt (dH t)
    exact differentiable_seedUnit_entry H E t (fun i j=>(dH t i j).differentiableAt)
      J.differentiableAt (D t) i

#print axioms actual_marginal_expectation
#print axioms actual_differentiable_marginal_path
end AdS5CFT4.SUSY.FiniteSchur
