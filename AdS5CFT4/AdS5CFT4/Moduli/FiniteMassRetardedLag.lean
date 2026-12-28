import AdS5CFT4.Moduli.FiniteMassRetardedTime
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
/-! Exact Lebesgue change from the weighted past primitive to
the positive-lag convolution. The Fourier and time-domain
readouts use the same actual causal kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Real Set MeasureTheory

theorem past_reflection(t:ℝ)(f:ℝ→ℝ):
    (∫s in Iic t,f s)=∫s in Ioi (0:ℝ),f (t-s):=by
  have M:MeasurePreserving (fun s:ℝ=>t-s) volume volume:=by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left (volume:Measure ℝ) t).comp (Measure.measurePreserving_neg (volume:Measure ℝ))
  have J:MeasurableEmbedding (fun s:ℝ=>t-s):=by
    have E:(fun s:ℝ=>t-s)=((Homeomorph.neg ℝ).trans (Homeomorph.addLeft t)):=
      funext (fun s=>by simp [sub_eq_add_neg])
    rw [E]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft t)).isClosedEmbedding.measurableEmbedding
  have H:=M.setIntegral_preimage_emb J f (Iic t)
  have E:(fun s:ℝ=>t-s) ⁻¹' Iic t=Ici 0:=by
    ext s
    change t-s≤t ↔ 0≤s
    constructor <;> intro Hs <;> linarith
  rw [E,integral_Ici_eq_integral_Ioi] at H
  exact H.symm

theorem exact_lag_convolution(zm m:ℝ)(a:ℝ→ℝ)(t:ℝ):
    forceMemory m zm a t=∫s in Ioi (0:ℝ),m*lagKernel zm s*a (t-s):=by
  unfold forceMemory past
  rw [past_reflection t,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  change (m/zm*Real.exp (-t/zm))*weighted zm a (t-s)=m*lagKernel zm s*a (t-s)
  unfold weighted lagKernel
  calc
    _=(m/zm)*(Real.exp (-t/zm)*Real.exp ((t-s)/zm))*a (t-s):=by ring
    _=_:=by rw [←Real.exp_add,show -t/zm+(t-s)/zm= -s/zm by ring];ring

#print axioms past_reflection
#print axioms exact_lag_convolution
end AdS5CFT4.Moduli.FiniteMassResponse
