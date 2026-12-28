import AdS5CFT4.SUSY.SpinningMarginalSphere
import AdS5CFT4.Protected.RoundFiveCartesian
/-! Exact geometric dimensional reduction for even homogeneous
observables depending on four of the six real Cartesian entries.
The unused complex Gaussian plane factors out with measured mass π;
the different radial Gamma factors convert S⁵ moments to actual S³
moments. No identification of the two angular measures is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators
open scoped ComplexConjugate
abbrev R6:=AdS5CFT4.Protected.RoundFive.T
abbrev S5:=AdS5CFT4.Protected.RoundFive.S
local notation "A6" => AdS5CFT4.Protected.RoundFive.angular
local notation "C6" => AdS5CFT4.Protected.RoundFive.coords
local notation "W6" => AdS5CFT4.Protected.RoundFive.raw

def cut:(ℂ×(Fin 2→ℂ))≃ᵐ(Fin 3→ℂ):=
  (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℂ) 0).symm
theorem cut_mp:MeasurePreserving cut:=
  (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℂ) 0).symm
lemma cut_zero(p:ℂ×(Fin 2→ℂ)):cut p 0=p.1:=by
  simp [cut,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
lemma cut_rest(p:ℂ×(Fin 2→ℂ))(i:Fin 2):cut p i.succ=p.2 i:=by
  change cut p ((0:Fin 3).succAbove i)=_
  simp [cut,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

def rest(x:R6):T:=coords (fun i=>x i.succ)
def lifted(F:T→ℂ)(x:R6):ℂ:=F (rest x)

lemma rest_cut(p:ℂ×(Fin 2→ℂ)):rest (C6 (cut p))=coords p.2:=by
  unfold rest
  congr 1

lemma raw_split(p:ℂ×(Fin 2→ℂ)):
    W6 (C6 (cut p))=(Real.exp (-(‖p.1‖^2)):ℂ)*raw (coords p.2):=by
  unfold AdS5CFT4.Protected.RoundFive.raw raw
  change (Real.exp (-(‖WithLp.toLp 2 (cut p)‖^2)):ℂ)=
    (Real.exp (-(‖p.1‖^2)):ℂ)*(Real.exp (-(‖WithLp.toLp 2 p.2‖^2)):ℂ)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  change (Real.exp (-(‖cut p 0‖^2+∑i:Fin 2,‖cut p i.succ‖^2)):ℂ)=_
  simp_rw [cut_zero,cut_rest]
  rw [neg_add,Real.exp_add,Complex.ofReal_mul]

theorem flat_reduce(F:T→ℂ):
    (∫x:R6,lifted F x*W6 x)=(Real.pi:ℂ)*(∫x:T,F x*raw x):=by
  rw [←AdS5CFT4.Protected.RoundFive.coords_preserving.integral_comp
    (C6).toHomeomorph.measurableEmbedding,←cut_mp.integral_comp cut.measurableEmbedding]
  have E(p:ℂ×(Fin 2→ℂ)):(lifted F (C6 (cut p))*W6 (C6 (cut p)))=
      (Real.exp (-(‖p.1‖^2)):ℂ)*(F (coords p.2)*raw (coords p.2)):=by
    rw [lifted,rest_cut,raw_split];ring
  simp_rw [E]
  change (∫p:ℂ×(Fin 2→ℂ),(Real.exp (-(‖p.1‖^2)):ℂ)*(F (coords p.2)*raw (coords p.2))
    ∂((volume:Measure ℂ).prod (volume:Measure (Fin 2→ℂ))))=_
  rw [integral_prod_mul (fun z:ℂ=>(Real.exp (-(‖z‖^2)):ℂ))
    (fun v:Fin 2→ℂ=>F (coords v)*raw (coords v)),
    coords_preserving.integral_comp coords.toHomeomorph.measurableEmbedding (fun x:T=>F x*raw x)]
  rw [integral_complex_ofReal]
  have h:=AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial_integral 0
  simpa [AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial] using
    congrArg (fun y:ℝ=>(y:ℂ)*(∫x:T,F x*raw x)) h

theorem angular_reduce(n:ℕ)(F:T→ℂ)
    (hf:∀r:ℝ,0<r→∀x:T,F (r • x)=(r:ℂ)^(2*n)*F x):
    (∫s:S,F s.val ∂angular)=(n+2:ℂ)/(Real.pi:ℂ)*(∫s:S5,lifted F s.val ∂A6):=by
  have H:=AdS5CFT4.Protected.RoundFive.polar_split (n:=n) (lifted F)
    (fun r hr x=>by
      have E:rest (r • x)=r • rest x:=rfl
      unfold lifted
      rw [E,hf r hr])
  rw [flat_reduce,polar_split F hf] at H
  have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have hF:((n+1).factorial:ℂ)≠0:=by positivity
  rw [Nat.factorial_succ (n+1)] at H
  push_cast at H
  have Q:(Real.pi:ℂ)*(∫s:S,F s.val ∂angular)=
      (n+2:ℂ)*(∫s:S5,lifted F s.val ∂A6):=mul_right_cancel₀ hF (by linear_combination H*2)
  field_simp [hpi]
  linear_combination Q

#print axioms flat_reduce
#print axioms angular_reduce
end AdS5CFT4.SUSY.SpinningMarginal
