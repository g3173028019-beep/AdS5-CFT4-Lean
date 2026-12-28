import AdS5CFT4.SUSY.HarmonicKernelPhysical
import AdS5CFT4.SUSY.HarmonicMarkedCompression

/-! A true finite marked pair compression cannot manufacture
zero-energy states: vanishing measured compressed quadratic
form is equivalent to every unprojected SO(2) site rotation
fixing its actual physical oscillator state. No exact closure
assumption is needed for this kernel claim; a nonzero spectral
value still needs closure to be a full operator eigenvalue. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed Finset
open scoped Classical BigOperators

def synth {K L:ℕ}(M:Mark K L)(z:LPair K L→ℂ):HarmonicPair.PairFock:=
  ∑u:LPair K L,z u • vector M u

lemma synth_physical {K L:ℕ}(M:Mark K L)(z:LPair K L→ℂ):
    HarmonicPair.physical (synth M z)=synth M z:=by
  simp [synth,map_sum,map_smul,actual_mark_phys]

def energy {K L:ℕ}(M:Mark K L)(z:LPair K L→ℂ):ℝ:=
  (∑u:LPair K L,∑v:LPair K L,star (z u)*matrixRead M HarmonicPair.integratedH u v*z v).re

lemma energy_read {K L:ℕ}(M:Mark K L)(h:orthonormal M)(z:LPair K L→ℂ):
    energy M z=(HarmonicPair.gram (synth M z) (HarmonicPair.integratedH (synth M z))).re:=by
  unfold energy synth
  rw [map_sum,pair_gram_sum_left]
  simp only [map_smul,pair_gram_sum_right,HarmonicPair.gram_smul_left,
    HarmonicPair.gram_smul_right,←matrixRead_gram M h,mul_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem marked_kernel {K L:ℕ}(M:Mark K L)(h:orthonormal M)(z:LPair K L→ℂ):
    energy M z=0 ↔ ∀θ:ℝ,HarmonicPair.T θ (synth M z)=synth M z:=by
  rw [energy_read M h,HarmonicPair.actual_zero_energy_iff,
    HarmonicPair.actual_physical_kernel _ (synth_physical M z)]

theorem marked_exact_null {K L:ℕ}(M:Mark K L)(h:orthonormal M)(z:LPair K L→ℂ):
    energy M z=0 ↔ HarmonicPair.integratedH (synth M z)=0:=by
  rw [energy_read M h,HarmonicPair.actual_zero_energy_iff]

#print axioms marked_kernel
#print axioms marked_exact_null
end AdS5CFT4.SUSY.MarkedAngular
