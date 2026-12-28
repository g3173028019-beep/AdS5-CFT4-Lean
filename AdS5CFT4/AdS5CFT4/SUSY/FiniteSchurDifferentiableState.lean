import AdS5CFT4.SUSY.FiniteSchurDifferentiableInverse
import AdS5CFT4.SUSY.FiniteSchurSeedVector
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! The actual original-frame normalized state is differentiable
at a point with differentiable matrix coefficients and selected
energy, because its phase-fixed seed-coordinate formula is
rational with a strictly positive measured normalization.
No differentiability of any eigenbasis is required. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma differentiable_resolvent_entry(H:ℝ→HMat I)(E:ℝ→ℝ)(t₀:ℝ)
    (dH:∀i j,DifferentiableAt ℝ (fun t=>H t i j) t₀)
    (dE:DifferentiableAt ℝ (fun t=>(E t:ℂ)) t₀)(i j:I):
    DifferentiableAt ℝ (fun t=>resolvent (H t) (E t) i j) t₀:=by
  change DifferentiableAt ℝ (fun t=>(E t:ℂ)*(1:Matrix I I ℂ) i j-H t (some i) (some j)) t₀
  exact (dE.mul_const _).sub (dH _ _)

lemma differentiable_seedVec_entry(H:ℝ→HMat I)(E:ℝ→ℝ)(t₀:ℝ)
    (dH:∀i j,DifferentiableAt ℝ (fun t=>H t i j) t₀)
    (dE:DifferentiableAt ℝ (fun t=>(E t:ℂ)) t₀)
    (G:(resolvent (H t₀) (E t₀)).det≠0)(i:Option I):
    DifferentiableAt ℝ (fun t=>seedVec (H t) (E t) i) t₀:=by
  cases i with
  | none => exact (differentiableAt_const (1:ℂ))
  | some i =>
    -- Explicit finite contraction; no normed matrix algebra instance needed.
    change DifferentiableAt ℝ (fun t=>∑j, (resolvent (H t) (E t))⁻¹ i j * H t (some j) none) t₀
    apply DifferentiableAt.fun_sum
    intro j _
    exact (differentiable_inverse_entry (fun t=>resolvent (H t) (E t)) t₀
      (differentiable_resolvent_entry H E t₀ dH dE) G i j).mul (dH _ _)

lemma differentiable_normSq_entry(f:ℝ→ℂ)(t₀:ℝ)(D:DifferentiableAt ℝ f t₀):
    DifferentiableAt ℝ (fun t=>Complex.normSq (f t)) t₀:=by
  have R:DifferentiableAt ℝ (fun t=>(f t).re) t₀:=Complex.differentiable_re.differentiableAt.comp t₀ D
  have J:DifferentiableAt ℝ (fun t=>(f t).im) t₀:=Complex.differentiable_im.differentiableAt.comp t₀ D
  change DifferentiableAt ℝ (fun t=>(f t).re*(f t).re+(f t).im*(f t).im) t₀
  exact (R.mul R).add (J.mul J)

theorem differentiable_seedUnit_entry(H:ℝ→HMat I)(E:ℝ→ℝ)(t₀:ℝ)
    (dH:∀i j,DifferentiableAt ℝ (fun t=>H t i j) t₀)
    (dE:DifferentiableAt ℝ (fun t=>(E t:ℂ)) t₀)
    (G:(resolvent (H t₀) (E t₀)).det≠0)(i:Option I):
    DifferentiableAt ℝ (fun t=>seedUnit (H t) (E t) i) t₀:=by
  have V(j:Option I):DifferentiableAt ℝ (fun t=>seedVec (H t) (E t) j) t₀:=
    differentiable_seedVec_entry H E t₀ dH dE G j
  have N:DifferentiableAt ℝ (fun t=>normVecSq (seedVec (H t) (E t))) t₀:=by
    unfold normVecSq
    apply DifferentiableAt.fun_sum
    intro j _
    exact differentiable_normSq_entry _ t₀ (V j)
  have P:0<normVecSq (seedVec (H t₀) (E t₀)):=seedVec_norm_pos _ _
  have S:=N.sqrt P.ne'
  have C:DifferentiableAt ℝ (fun t=>(Real.sqrt (normVecSq (seedVec (H t) (E t))):ℂ)) t₀:=
    Complex.differentiable_ofReal.differentiableAt.comp t₀ S
  have Z:(Real.sqrt (normVecSq (seedVec (H t₀) (E t₀))):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 P).ne'
  change DifferentiableAt ℝ (fun t=>(Real.sqrt (normVecSq (seedVec (H t) (E t))):ℂ)⁻¹*
    seedVec (H t) (E t) i) t₀
  exact (C.inv Z).mul (V i)

#print axioms differentiable_seedVec_entry
#print axioms differentiable_seedUnit_entry
end AdS5CFT4.SUSY.FiniteSchur
