import AdS5CFT4.Localization.GiantOrientationD3Limit
/-! The actual finite-color overlap with a single flavor rotated by
exp(it) gives its exact charge expectation. The independently
evaluated classical D3 Noether charge (34) has the identical maximal
giant limit. This is a charge dictionary, not just a matching state count. -/
noncomputable section
open Complex Finset Filter
open scoped Classical ComplexConjugate Topology
namespace AdS5CFT4.Localization.GiantOrientation
open AdS5CFT4.Protected WickReal.Frame
def phaseMode(a:Mode)(i:Fin 3)(t:ℝ):Mode:=
  fun j↦if i=j then Complex.exp ((t:ℂ)*I)*a j else a j
lemma phase_pair(a:Mode)(i:Fin 3)(t:ℝ):
    pairing a (phaseMode a i t)=pairing a a+
      (Complex.exp ((t:ℂ)*I)-1)*(normSq (a i):ℂ):=by
  unfold pairing phaseMode
  have H:∀ j:Fin 3,conj (a j)*(if i=j then cexp ((t:ℂ)*I)*a j else a j)=
     conj (a j)*a j+(if i=j then (cexp ((t:ℂ)*I)-1)*((normSq (a i)):ℂ) else 0):=by
    intro j
    by_cases E:i=j
    · subst j
      simp only [if_true]
      rw [←Complex.mul_conj (a i)]
      ring
    · simp [E]
  simp_rw [H,Finset.sum_add_distrib]
  congr 1
  simp [eq_comm]
def phaseOverlap(N:ℕ)(z:Chart)(i:Fin 3)(t:ℝ):ℂ:=
  Gaussian.inner (coherent N (chart z)) (coherent N (phaseMode (chart z) i t))/
    Gaussian.inner (coherent N (chart z)) (coherent N (chart z))
lemma phase_read(N:ℕ)(z:Chart)(i:Fin 3)(t:ℝ):
    phaseOverlap N z i t=
      (((norm2 z:ℂ)+(cexp ((t:ℂ)*I)-1)*(normSq (chart z i):ℂ))/(norm2 z:ℂ))^N:=by
  have E:(norm2 z:ℂ)≠0:=by exact_mod_cast (positive z).ne'
  have F:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  rw [phaseOverlap,true_Gram,true_Gram,phase_pair,chart_self,div_pow]
  field_simp
lemma phase_jet(N:ℕ)(z:Chart)(i:Fin 3):
    HasDerivAt (phaseOverlap N z i) ((N:ℂ)*I*(normSq (chart z i):ℂ)/(norm2 z:ℂ)) 0:=by
  have E:(norm2 z:ℂ)≠0:=by exact_mod_cast (positive z).ne'
  have P:HasDerivAt (fun t:ℝ↦cexp ((t:ℂ)*I)) I 0:=by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=0)).mul_const I).cexp
  have J:=((((P.sub_const 1).mul_const (normSq (chart z i):ℂ)).const_add (norm2 z:ℂ)).div_const (norm2 z:ℂ)).pow N
  convert J using 1
  · funext t;exact phase_read N z i t
  · simp [E];ring
def quantumCharge(N:ℕ)(z:Chart)(i:Fin 3):ℝ:=(deriv (phaseOverlap N z i) 0).im
theorem charge_match(N:ℕ)(z:Chart)(i:Fin 3):
    quantumCharge N z i=(N:ℝ)*normSq (chart z i)/norm2 z:=by
  rw [quantumCharge,(phase_jet N z i).deriv]
  simp [Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_ofReal]
  field_simp [(positive z).ne']
theorem true_charge_dictionary(N:ℕ)(z:Chart)(i:Fin 3):
    Tendsto (fun R:ℝ↦charge N R z i) atTop (𝓝 (quantumCharge N z i)):=by
  rw [charge_match];exact charge_limit N z i
theorem total_quantum_charge(N:ℕ)(z:Chart):
    ∑ i,quantumCharge N z i=(N:ℝ):=by
  simp_rw [charge_match,←Finset.sum_div,←Finset.mul_sum]
  have E:∑ i:Fin 3,normSq (chart z i)=norm2 z:=by
    simp [Fin.sum_univ_three,chart,norm2]
  rw [E]
  field_simp [(positive z).ne']
#print axioms true_charge_dictionary
#print axioms total_quantum_charge
end AdS5CFT4.Localization.GiantOrientation
