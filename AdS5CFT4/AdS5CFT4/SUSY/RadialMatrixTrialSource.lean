import AdS5CFT4.SUSY.RadialMatrixRitzBound

/-! A finite linear change of actual source variables
produces the genuine pulled-back correlation read. Its
reference spectral weights remain summable by finite
Cauchy-Schwarz, without assuming an upper energy cutoff.
This is needed for a real trial space with independent
overlaps onto the lowest states. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialMatrix
open Real Finset Filter Set
open scoped Topology BigOperators

def trialBasis {k:ℕ}(i:Fin k):Fin k→ℝ:=fun j=>if j=i then 1 else 0

lemma trialBasis_expansion {k:ℕ}(x:Fin k→ℝ):
    (∑i:Fin k,x i • trialBasis i)=x:=by
  funext j
  simp [trialBasis,Finset.sum_apply,smul_eq_mul,mul_ite]

def trialRow {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ))
    (n:ℕ)(i:Fin k):ℝ:=overlap d n (B (trialBasis i))

lemma actual_trial_overlap {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ))
    (n:ℕ)(x:Fin k→ℝ):
    overlap d n (B x)=∑i:Fin k,trialRow d B n i*x i:=by
  have H:=congrArg ((overlapLinear d n).comp B) (trialBasis_expansion x)
  simp only [map_sum,map_smul,LinearMap.comp_apply,smul_eq_mul] at H
  change ∑i:Fin k,x i*trialRow d B n i=overlap d n (B x) at H
  rw [←H]
  apply sum_congr rfl
  intro i _
  ring

def trialSpectrum {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ)):Spectrum k where
  energy:=d.energy
  ordered:=d.ordered
  nonnegative:=d.nonnegative
  row:=trialRow d B
  finiteReference:=by
    apply summable_sum
    intro i _
    have H:=actual_positive_summable d (B (trialBasis i)) (t:=0) le_rfl
    change Summable (fun n=>positiveCell d 0 (B (trialBasis i)) n) at H
    simpa [positiveCell,trialRow] using H

theorem actual_pullback_read {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ))
    (x:Fin k→ℝ)(t:ℝ):
    positiveRead d t (B x)=positiveRead (trialSpectrum d B) t x:=by
  unfold positiveRead
  apply tsum_congr
  intro n
  unfold positiveCell
  rw [actual_trial_overlap]
  rfl

/-- Exact low-state right inverse in the chosen finite
trial basis. The hypothesis is an actual overlap identity,
not an assumed gap or fitted eigenvector. -/
def lowRightInverse {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ)):Prop:=
  ∀i:Fin k,∀x:Fin k→ℝ,overlap d i.val (B x)=x i

lemma low_trial_row {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ))
    (H:lowRightInverse d B)(i j:Fin k):(trialSpectrum d B).row i.val j=if i=j then 1 else 0:=by
  change overlap d i.val (B (trialBasis j))=_
  rw [H]
  rfl

lemma low_trial_injective {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ))
    (H:lowRightInverse d B):Function.Injective B:=by
  intro x y E
  funext i
  rw [←H i x,←H i y,E]

#print axioms actual_trial_overlap
#print axioms trialSpectrum
#print axioms actual_pullback_read
#print axioms low_trial_injective
end AdS5CFT4.SUSY.RadialMatrix
