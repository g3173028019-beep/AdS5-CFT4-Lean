import AdS5CFT4.Perturbative.AFDressedSource
import AdS5CFT4.Perturbative.OctagonFermiMoments

/-! The actual Fermi moments in the SU2 dressed energy coefficient.
The positive second moment is inherited from the already checked
real logistic/Bose integral. The zero moment is the elementary
log(1+e^-t) boundary integral, genuinely absolutely convergent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AF
open Real Set Filter MeasureTheory BES BES.Cusp
open scoped Topology

theorem fermi_to_logistic(t:ℝ):fermi t=Octagon.logistic t:=by unfold fermi Octagon.logistic;ring
theorem fermi_weight_L1(k:ℕ):IntegrableOn (fun t:ℝ=>t^k*fermi t) (Ioi 0):=by
  have E:(fun t:ℝ=>t^k*fermi t)=Octagon.fermiMom k:=by funext t;rw [fermi_to_logistic];rfl
  rw [E]
  exact Octagon.fermiMom_L1 k

theorem fermi_L1:IntegrableOn fermi (Ioi 0):=by
  simpa only [pow_zero,one_mul] using fermi_weight_L1 0

def fermiPrimitive(t:ℝ):ℝ:=log (1+exp (-t))
theorem fermiPrimitive_deriv(t:ℝ):HasDerivAt fermiPrimitive (-fermi t) t:=by
  have A:=((hasDerivAt_id' t).neg.exp).const_add 1
  have B:1+exp (-t)≠0:=by positivity
  convert A.log B using 1
  · rfl
  · unfold fermi
    change -(1/(exp t+1))=exp (-t)*(-1)/(1+exp (-t))
    rw [exp_neg]
    field_simp [(exp_pos t).ne',show exp t+1≠0 by positivity]
    <;> ring

theorem fermiPrimitive_limit:Tendsto fermiPrimitive atTop (𝓝 0):=by
  have A:Tendsto (fun t:ℝ=>exp (-t)) atTop (𝓝 0):=tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have B:Tendsto (fun t:ℝ=>1+exp (-t)) atTop (𝓝 1):=by simpa using A.const_add 1
  unfold fermiPrimitive
  simpa only [Function.comp_def,log_one] using (continuousAt_log one_ne_zero).tendsto.comp B

theorem actual_fermi_mass:(∫t in Ioi (0:ℝ),fermi t)=log 2:=by
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun t _=>fermiPrimitive_deriv t) fermi_L1.neg fermiPrimitive_limit
  change (∫t in Ioi (0:ℝ),-fermi t)=0-fermiPrimitive 0 at E
  rw [integral_neg] at E
  norm_num [fermiPrimitive] at E
  linarith

theorem actual_fermi_second:(∫t in Ioi (0:ℝ),t^2*fermi t)=(3/2)*zeta 3:=by
  have E:(fun t:ℝ=>t^2*fermi t)=Octagon.fermiMom 2:=by funext t;rw [fermi_to_logistic];rfl
  rw [E]
  rw [Octagon.fermi_eval 2 (by decide)]
  norm_num

#print axioms actual_fermi_mass
#print axioms actual_fermi_second
end AdS5CFT4.Perturbative.AF
