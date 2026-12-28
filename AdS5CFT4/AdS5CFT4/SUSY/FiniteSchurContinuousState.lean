import AdS5CFT4.SUSY.FiniteSchurSeedVector
import AdS5CFT4.SUSY.FiniteSchurPhysicalContinuity
import Mathlib.Topology.Instances.Matrix
/-! Actual continuous normalized physical eigenstate in the
original measured finite-dimensional frame. This is stronger
than an eigenvalue branch or assumed differentiable chart.
Neither spectral ordering of the complement nor a continuous
complementary diagonalizing basis is an input. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]
variable {X:Type*}[TopologicalSpace X]

lemma continuous_resolvent(H:X→HMat I)(E:X→ℝ)(cH:∀i j,Continuous (fun t=>H t i j))
    (cE:Continuous E):Continuous (fun t=>resolvent (H t) (E t)):=by
  apply continuous_matrix
  intro i j
  change Continuous (fun t=>((E t:ℂ) • (1:Matrix I I ℂ)) i j-H t (some i) (some j))
  exact ((Complex.continuous_ofReal.comp cE).mul continuous_const).sub (cH _ _)

lemma continuous_seedVec(H:X→HMat I)(E:X→ℝ)(cH:∀i j,Continuous (fun t=>H t i j))
    (cE:Continuous E)(G:∀t,(resolvent (H t) (E t)).det≠0):
    Continuous (fun t=>seedVec (H t) (E t)):=by
  let A:X→Matrix I I ℂ:=fun t=>resolvent (H t) (E t)
  have hA:Continuous A:=continuous_resolvent H E cH cE
  have hInv:Continuous (fun t=>(A t)⁻¹):=by
    apply continuous_iff_continuousAt.mpr
    intro t
    have J:ContinuousAt Ring.inverse (A t).det:=by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (G t)
    exact (continuousAt_matrix_inv (A t) J).comp hA.continuousAt
  have B:Continuous (fun t=>sourceColumn (H t)):=continuous_pi fun i=>cH (some i) none
  have K:=hInv.matrix_mulVec B
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_const
  | some i => exact (continuous_apply i).comp K

lemma continuous_seedUnit(H:X→HMat I)(E:X→ℝ)(cH:∀i j,Continuous (fun t=>H t i j))
    (cE:Continuous E)(G:∀t,(resolvent (H t) (E t)).det≠0):
    Continuous (fun t=>seedUnit (H t) (E t)):=by
  have V:=continuous_seedVec H E cH cE G
  have N:Continuous (fun t=>normVecSq (seedVec (H t) (E t))):=by
    unfold normVecSq
    exact continuous_finsetSum _ (fun i _=>Complex.continuous_normSq.comp ((continuous_apply i).comp V))
  have J:Continuous (fun t=>(Real.sqrt (normVecSq (seedVec (H t) (E t))):ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp N)
  have nz:∀t,(Real.sqrt (normVecSq (seedVec (H t) (E t))):ℂ)≠0:=by
    intro t
    exact_mod_cast (Real.sqrt_pos.2 (seedVec_norm_pos (H t) (E t))).ne'
  exact (J.inv₀ nz).smul V

theorem actual_continuous_normalized_state(H:X→HMat I)(hH:∀t,(H t).IsHermitian)(g:ℝ)(hg:0<g)
    (hc:∀t i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|)
    (hB:∀t,∑i,couplingWeight (measuredCoupling (H t) (hH t)) i≤g^2/16)
    (cont:∀i j,Continuous (fun t=>H t i j)):
    ∃E:X→ℝ,∃v:X→Option I→ℂ,Continuous E∧Continuous v∧∀t,
      E t∈window (seedEnergy (H t)) g∧normVecSq (v t)=1∧
      H t *ᵥ v t=(E t:ℂ) • v t∧49/53≤Complex.normSq (v t none)∧
      0<(v t none).re∧(v t none).im=0:=by
  obtain ⟨E,cE,Exist⟩:=actual_hermitian_continuous_branch H hH g hg hc hB cont
  choose w hw using Exist
  have G(t:X):∀i,E t≠compE (H t) (hH t) i:=
    selected_resolvent_gap (H t) (hH t) (E t) g hg (hc t) (hw t).1
  have D(t:X):(resolvent (H t) (E t)).det≠0:=actual_resolvent_det _ _ _ (G t)
  let v:=fun t=>seedUnit (H t) (E t)
  refine ⟨E,v,cE,continuous_seedUnit H E cont cE D,?_⟩
  intro t
  obtain ⟨L,R⟩:=actual_seedUnit_read (H t) (hH t) (E t) (G t) (w t)
    (hw t).2.1 (hw t).2.2.1
  exact ⟨(hw t).1,seedUnit_norm _ _,L,R.symm ▸ (hw t).2.2.2.1,seedUnit_phase _ _⟩

#print axioms continuous_seedUnit
#print axioms actual_continuous_normalized_state
end AdS5CFT4.SUSY.FiniteSchur
