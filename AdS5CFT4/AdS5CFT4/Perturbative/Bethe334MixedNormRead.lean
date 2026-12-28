import AdS5CFT4.Perturbative.BetheGaussianFlavorFlip
import AdS5CFT4.Perturbative.Bethe334ColorNorms

/-! Transport actual measured symmetric three-flavor polynomial
norms to the literal mixed cubic traces in the nonextremal
network, using the proved coordinate Gaussian reflection
symmetry. Thus no postulated replacement of the physical
two-point flavor covariance. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Complex MvPolynomial Finset Matrix MeasureTheory Filter
open AdS5CFT4.Protected.Nonextremal334 (Label field split3 term3 actual_trace3)
open AdS5CFT4.Protected.KonishiN1 (Ftrace Rtrace forward reverse word)
open AdS5CFT4.Protected.Gaussian (ensemble inner integrable_pair)
open scoped ComplexConjugate Classical

def holoSym{N:ℕ}(X:Label N→ℂ):ℂ:=
  trace (field X 0*field X 1*field X 2)+trace (field X 0*field X 2*field X 1)

theorem holoSym_eval{N:ℕ}(X:Label N→ℂ):
    eval X (Ftrace N+Rtrace N)=holoSym X:=by
  rw [map_add]
  have A:eval X (Ftrace N)=trace (field X 0*field X 1*field X 2):=by
    rw [Ftrace,map_sum,←Equiv.sum_comp split3]
    simp only [forward,split3,AdS5CFT4.Protected.KonishiN1.word,map_mul,eval_X,map_one,mul_one]
    rw [←actual_trace3 (field X 0) (field X 1) (field X 2)]
    apply sum_congr rfl;intro i _
    simp [term3,field]
    ring
  have B:eval X (Rtrace N)=trace (field X 0*field X 2*field X 1):=by
    rw [Rtrace,map_sum,←Equiv.sum_comp split3]
    simp only [reverse,split3,AdS5CFT4.Protected.KonishiN1.word,map_mul,eval_X,map_one,mul_one]
    rw [←actual_trace3 (field X 0) (field X 2) (field X 1)]
    apply sum_congr rfl;intro i _
    simp [term3,field]
    ring
  rw [A,B]
  rfl

theorem physical_symA_flip{N:ℕ}(X:Label N→ℂ):
    symA X=holoSym (flavorFlip (fun _=>true) X):=by
  simp [symA,holoSym,Atrace,field_flip]

theorem physical_symB_flip{N:ℕ}(X:Label N→ℂ):
    symB X=holoSym (flavorFlip (fun k=>decide (k≠0)) X):=by
  simp [symB,holoSym,Btrace,field_flip]

theorem holoSym_integrable(N:ℕ):
    Integrable (fun X:Label N→ℂ=>conj (holoSym X)*holoSym X) (ensemble (Label N)):=by
  simpa only [holoSym_eval] using integrable_pair (Ftrace N+Rtrace N) (Ftrace N+Rtrace N)

theorem symFlip_norm(N:ℕ)(f:Fin 3→Bool):
    (∫X:Label N→ℂ,conj (holoSym (flavorFlip f X))*holoSym (flavorFlip f X) ∂ensemble (Label N))=
      AdS5CFT4.Protected.Gaussian.inner (Ftrace N+Rtrace N) (Ftrace N+Rtrace N):=by
  have M:=flip_preserves N f
  have I:AEStronglyMeasurable (fun X:Label N→ℂ=>conj (holoSym X)*holoSym X)
    (Measure.map (flavorFlip f) (ensemble (Label N))):=by rw [M.map_eq];exact (holoSym_integrable N).aestronglyMeasurable
  calc
    _ = ∫ X:Label N→ℂ,conj (holoSym X)*holoSym X ∂Measure.map (flavorFlip f) (ensemble (Label N)) :=
      (integral_map M.measurable.aemeasurable I).symm
    _ = _ := by
      rw [M.map_eq]
      unfold AdS5CFT4.Protected.Gaussian.inner
      simp_rw [holoSym_eval]

theorem actual_symA_norm(N:ℕ):
    (∫X:Label N→ℂ,conj (symA X)*symA X ∂ensemble (Label N))=2*((N:ℂ)^3+N):=by
  simp_rw [physical_symA_flip]
  rw [symFlip_norm,measured_symCube_norm]
theorem actual_symB_norm(N:ℕ):
    (∫X:Label N→ℂ,conj (symB X)*symB X ∂ensemble (Label N))=2*((N:ℂ)^3+N):=by
  simp_rw [physical_symB_flip]
  rw [symFlip_norm,measured_symCube_norm]
#print axioms actual_symA_norm
#print axioms actual_symB_norm
end AdS5CFT4.Perturbative.Bethe334
