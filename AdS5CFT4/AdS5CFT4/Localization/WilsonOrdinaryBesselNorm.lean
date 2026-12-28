import AdS5CFT4.Localization.WilsonOrdinaryBesselRecurrence
import AdS5CFT4.Localization.WilsonOrdinaryBesselDecay
/-! From the true independent Bessel recurrences and measured
decay, the exact positive normalization ∫₀∞ J1(x)² dx/x=1/2
is a genuine improper integral. No guessed Weber–Schafheitlin
or asymptotic normalization. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOrdinaryBessel

def energy(x:ℝ):ℝ:=-(J0 x^2+J1 x^2)/2
def normDensity(x:ℝ):ℝ:=J1 x^2/x
lemma energy_jet{x:ℝ}(X:0<x):HasDerivAt energy (normDensity x) x:=by
  have H:=(((J0_jet x).pow 2).add ((J1_jet_recurrence X).pow 2)).neg.div_const 2
  convert H using 1
  · rfl
  · simp only [normDensity,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
lemma energy_zero:energy 0= -1/2:=by simp [energy,J0_zero,J1_zero]
lemma energy_cont:Continuous energy:=by
  have A:Continuous J0:=continuous_iff_continuousAt.mpr (fun x↦(J0_jet x).continuousAt)
  have B:Continuous J1:=continuous_iff_continuousAt.mpr (fun x↦(J1_jet x).continuousAt)
  exact (((A.pow 2).add (B.pow 2)).neg).div_const 2
lemma energy_top:Tendsto energy atTop (𝓝 0):=by
  change Tendsto (fun x:ℝ↦ -(J0 x^2+J1 x^2)/2) atTop (𝓝 0)
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,neg_zero,zero_div] using
    (((J0_decay.pow 2).add (J1_decay.pow 2)).neg).div_const 2
theorem norm_L1:IntegrableOn normDensity (Ioi (0:ℝ)):=by
  apply integrableOn_Ioi_deriv_of_nonneg (g:=energy)
  · exact energy_cont.continuousAt.continuousWithinAt
  · exact fun x X↦energy_jet X
  · intro x X
    exact div_nonneg (sq_nonneg _) X.le
  · exact energy_top
theorem genuine_norm:∫x in Ioi (0:ℝ),normDensity x=1/2:=by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (a:=(0:ℝ)) (f:=energy) (f':=normDensity) energy_cont.continuousAt.continuousWithinAt
    (fun x X↦energy_jet X) norm_L1 energy_top,energy_zero]
  ring
#print axioms genuine_norm
end AdS5CFT4.Localization.WilsonOrdinaryBessel
