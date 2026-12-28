import AdS5CFT4.Protected.ScalarKLRetardedPoisson

/-! Exact subtracted positive spectral weight and a local
timelike cutoff. The unbounded spectral tail is not treated as
a globally bounded test for the Cauchy approximate identity. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Filter Real
open scoped Topology

def spectralWeight(n:ℕ)(d M μ:ℝ):ℝ:=density d μ/(μ+M)^n
def spectralBase(n:ℕ)(d M μ:ℝ):ℝ:=rhoFactor d*moment n d M μ
lemma base_L1(n:ℕ)(d M:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M):
    Integrable (spectralBase n d M) posMeasure:=(moment_L1 n d M hd hn hM).const_mul _
lemma weight_base(n:ℕ)(d M μ:ℝ)(hM:0<M)(hμ:0<μ):
    spectralWeight n d M μ=spectralBase n d M μ*(μ+M):=by
  unfold spectralWeight spectralBase moment density
  rw [pow_succ]
  field_simp [show 0<μ+M by positivity]
lemma weight_pos(n:ℕ)(d M μ:ℝ)(hd:1<d)(hM:0<M)(hμ:0<μ):
    0<spectralWeight n d M μ:=div_pos (density_pos d μ hd hμ) (by positivity)
lemma base_pos(n:ℕ)(d M μ:ℝ)(hd:1<d)(hM:0<M)(hμ:0<μ):0<spectralBase n d M μ:=by
  have E:=weight_base n d M μ hM hμ
  have J:=weight_pos n d M μ hd hM hμ
  rw [E] at J
  exact pos_of_mul_pos_left J (by positivity:0≤μ+M)
lemma weight_cont(n:ℕ)(d M μ:ℝ)(hM:0<M)(hμ:0<μ):
    ContinuousAt (spectralWeight n d M) μ:=by
  unfold spectralWeight density
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const μ (d-2) (Or.inl hμ.ne'))).div
    ((continuousAt_id.add continuousAt_const).pow n) (by positivity)
lemma weight_meas(n:ℕ)(d M:ℝ):Measurable (spectralWeight n d M):=by
  unfold spectralWeight density
  fun_prop
def poleWindow(s:ℝ):Set ℝ:=Ioo (s/2) (s+s/2)
def localWeight(n:ℕ)(d M s:ℝ):ℝ→ℝ:=(poleWindow s).indicator (spectralWeight n d M)
lemma local_meas(n:ℕ)(d M s:ℝ):Measurable (localWeight n d M s):=
  (weight_meas n d M).indicator measurableSet_Ioo
lemma local_at(n:ℕ)(d M s:ℝ)(hs:0<s):localWeight n d M s s=spectralWeight n d M s:=by
  apply indicator_of_mem
  exact ⟨by linarith,by linarith⟩
lemma local_cont(n:ℕ)(d M s:ℝ)(hM:0<M)(hs:0<s):ContinuousAt (localWeight n d M s) s:=by
  have E:localWeight n d M s=ᶠ[𝓝 s] spectralWeight n d M:=by
    filter_upwards [Ioo_mem_nhds (show s/2<s by linarith) (show s<s+s/2 by linarith)] with x hx
    exact indicator_of_mem hx _
  exact (weight_cont n d M s hM hs).congr_of_eventuallyEq E
lemma local_bound(n:ℕ)(d M s:ℝ)(hM:0<M)(hs:0<s):
    ∃B:ℝ,0≤B∧∀μ,‖localWeight n d M s μ‖≤B:=by
  have C:ContinuousOn (spectralWeight n d M) (Icc (s/2) (s+s/2)):=fun μ hμ=>
    (weight_cont n d M μ hM (lt_of_lt_of_le (half_pos hs) hμ.1)).continuousWithinAt
  obtain ⟨B,H⟩:=isCompact_Icc.exists_bound_of_continuousOn C
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro μ
  by_cases Hμ:μ∈poleWindow s
  · rw [localWeight,indicator_of_mem Hμ]
    exact (H μ ⟨Hμ.1.le,Hμ.2.le⟩).trans (le_max_left _ _)
  · simp [localWeight,Hμ]
lemma local_ray(n:ℕ)(d M s e:ℝ)(hs:0<s):
    (∫μ:ℝ,localWeight n d M s μ*poisson e (μ-s))=
      ∫μ:ℝ,localWeight n d M s μ*poisson e (μ-s) ∂posMeasure:=by
  rw [show posMeasure=volume.restrict (Ioi 0) from rfl,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with μ
  by_cases h:μ∈Ioi (0:ℝ)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    have J:μ∉poleWindow s:=by intro H; exact h (lt_of_lt_of_le (half_pos hs) H.1.le)
    simp [localWeight,J]
theorem local_poisson_limit(n:ℕ)(d M s:ℝ)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>∫μ:ℝ,localWeight n d M s μ*poisson e (μ-s) ∂posMeasure)
      (𝓝[>] 0) (𝓝 (π*spectralWeight n d M s)):=by
  obtain ⟨B,hB,H⟩:=local_bound n d M s hM hs
  have J:=bounded_poisson_limit (localWeight n d M s) s B (local_meas n d M s)
    (local_cont n d M s hM hs) hB H
  rwa [local_at n d M s hs,show (fun e:ℝ=>∫μ:ℝ,localWeight n d M s μ*poisson e (μ-s))=
    (fun e:ℝ=>∫μ:ℝ,localWeight n d M s μ*poisson e (μ-s) ∂posMeasure) from funext fun e=>local_ray n d M s e hs] at J
#print axioms weight_base
#print axioms local_poisson_limit
end AdS5CFT4.Protected.ScalarKL
