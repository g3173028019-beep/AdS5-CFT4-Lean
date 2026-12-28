import AdS5CFT4.Perturbative.Bethe334TraceRead
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! The unit independent complex-entry Gaussian is actually
invariant under conjugate transpose of any selected flavor.
This justifies transporting measured all-holomorphic
two-point color norms to the mixed cubic BPS polarizations
used by the physical three-boundary chart. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Complex MeasureTheory Set Matrix
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ)
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS5CFT4.Protected.Nonextremal334 (Label field)
open scoped ComplexConjugate ENNReal Matrix

theorem gaussianConj:MeasurePreserving (fun z:ℂ=>conj z) μ μ:=by
  have V:MeasurePreserving (fun z:ℂ=>conj z) volume volume:=Complex.conjLIE.measurePreserving
  have E(z:ℂ):AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.density (conj z)=AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.density z:=by simp only [AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.density,norm_conj]
  refine ⟨Complex.continuous_conj.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply Complex.continuous_conj.measurable hs,
    AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.μ,
    withDensity_apply _ (Complex.continuous_conj.measurable hs),withDensity_apply _ hs]
  have H:=V.setLIntegral_comp_preimage_emb Complex.conjCLE.toHomeomorph.measurableEmbedding
    (fun z=>((AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.density z):ℝ≥0∞)) s
  simp_rw [E] at H
  exact H

/-- Any set of flavors may be conjugated independently. -/
def conjugateSelected{N:ℕ}(f:Fin 3→Bool)(X:Label N→ℂ)(k:Label N):ℂ:=
  if f k.1 then conj (X k) else X k

theorem selected_conj_preserves(N:ℕ)(f:Fin 3→Bool):
    MeasurePreserving (conjugateSelected (N:=N) f) (ensemble (Label N)) (ensemble (Label N)):=by
  unfold ensemble conjugateSelected
  have H(k:Label N):MeasurePreserving (fun z:ℂ=>if f k.1 then conj z else z) μ μ:=by
    by_cases h:f k.1=true
    · simp only [h,ite_true]
      exact gaussianConj
    · simp only [h,ite_false]
      exact MeasurePreserving.id μ
  exact measurePreserving_pi _ _ H

def swapSelected{N:ℕ}(f:Fin 3→Bool)(k:Label N):Label N:=
  if f k.1 then (k.1,k.2.2,k.2.1) else k

def labelSwap(N:ℕ)(f:Fin 3→Bool):Equiv.Perm (Label N) where
  toFun:=swapSelected f
  invFun:=swapSelected f
  left_inv k:=by rcases k with ⟨i,j,l⟩;by_cases h:f i=true <;>simp [swapSelected,h]
  right_inv k:=by rcases k with ⟨i,j,l⟩;by_cases h:f i=true <;>simp [swapSelected,h]

theorem selected_swap_preserves(N:ℕ)(f:Fin 3→Bool):
    MeasurePreserving (fun X:Label N→ℂ=>X∘labelSwap N f) (ensemble (Label N)) (ensemble (Label N)):=by
  have H:=measurePreserving_piCongrLeft (α:=fun _:Label N=>ℂ) (fun _=>μ) (labelSwap N f)
  have E:(fun X:Label N→ℂ=>X∘labelSwap N f)=(MeasurableEquiv.piCongrLeft (fun _:Label N=>ℂ) (labelSwap N f)):=by
    funext X k
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
    simp [labelSwap, Function.comp_apply]
  rw [E]
  exact H

def flavorFlip{N:ℕ}(f:Fin 3→Bool)(X:Label N→ℂ):Label N→ℂ:=
  conjugateSelected f (X∘labelSwap N f)

theorem flip_preserves(N:ℕ)(f:Fin 3→Bool):
    MeasurePreserving (flavorFlip (N:=N) f) (ensemble (Label N)) (ensemble (Label N)):=
  (selected_conj_preserves N f).comp (selected_swap_preserves N f)

theorem field_flip{N:ℕ}(f:Fin 3→Bool)(X:Label N→ℂ)(k:Fin 3):
    field (flavorFlip f X) k=if f k then (field X k)ᴴ else field X k:=by
  ext i j
  by_cases h:f k=true <;>simp [flavorFlip,conjugateSelected,labelSwap,swapSelected,field,Matrix.conjTranspose_apply,h]
#print axioms gaussianConj
#print axioms flip_preserves
#print axioms field_flip
end AdS5CFT4.Perturbative.Bethe334
