import AdS5CFT4.Gauge.HTLAngularResponse
/-! Actual retarded boundary approach inside the spacelike region |ω|<k.
The original complex angular integral has a logarithmic discontinuity with
the sign fixed by an upper-half-plane approach, not an arbitrary iπ choice. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real Complex Set Filter
open scoped Topology
def freq (w ε:ℝ):ℂ:=(w:ℂ)+Complex.I*(ε:ℂ)
theorem freq_pos(w:ℝ){ε:ℝ}(p:0<ε):0<(freq w ε).im:=by simpa [freq] using p

theorem freq_limit(w:ℝ):Tendsto (freq w) (𝓝[>] (0:ℝ)) (𝓝 (w:ℂ)):=by
  have C:Continuous (freq w):=by unfold freq;fun_prop
  have T:Tendsto (freq w) (𝓝[>] (0:ℝ)) (𝓝 (freq w 0)):= (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa [freq] using T

theorem log_positive_limit {s:ℝ}(p:0<s):
    Tendsto (fun ε=>Complex.log (freq s ε)) (𝓝[>] (0:ℝ)) (𝓝 (Real.log s:ℂ)):=by
  have h:(s:ℂ)∈Complex.slitPlane:=Or.inl (by simpa using p)
  have T:=(Complex.hasDerivAt_log h).continuousAt.tendsto.comp (freq_limit s)
  simpa [Complex.ofReal_log p.le,Function.comp_def] using T

theorem log_negative_limit {s:ℝ}(p:s<0):
    Tendsto (fun ε=>Complex.log (freq s ε)) (𝓝[>] (0:ℝ)) (𝓝 ((Real.log (-s):ℂ)+π*Complex.I)):=by
  have F:Tendsto (freq s) (𝓝[>] (0:ℝ)) (𝓝[{z:ℂ|0≤z.im}] (s:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨freq_limit s,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hp:0<ε)
    exact (freq_pos s hp).le
  have A:=Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z:=(s:ℂ)) (by simpa using p) (by simp)
  have B:=A.comp F
  simpa [Complex.norm_real,abs_of_neg p,Function.comp_def] using B

theorem spacelike_log_limit {w k:ℝ}(p:-k<w)(q:w<k):
    Tendsto (fun ε=>logRatio (freq w ε) k) (𝓝[>] (0:ℝ))
      (𝓝 (((Real.log (w+k)-Real.log (k-w):ℝ):ℂ)-π*Complex.I)):=by
  have A:=log_positive_limit (show 0<w+k by linarith)
  have B:=log_negative_limit (show w-k<0 by linarith)
  have T:=A.sub B
  convert T using 1
  · funext ε;unfold logRatio freq;push_cast;congr 2 <;>ring
  · congr 1;rw [show -(w-k)=k-w by ring];push_cast;ring

theorem retarded_r0 {w k:ℝ}(kp:0<k)(p:-k<w)(q:w<k):
    Tendsto (fun ε=>R0 (freq w ε) k) (𝓝[>] (0:ℝ))
      (𝓝 ((((Real.log (w+k)-Real.log (k-w):ℝ):ℂ)-π*Complex.I)/(2*(k:ℂ)))):=by
  apply ((spacelike_log_limit p q).div_const (2*(k:ℂ))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h:0<ε)
  exact (r0_exact (freq_pos w h) kp).symm
#print axioms spacelike_log_limit
#print axioms retarded_r0
end AdS5CFT4.Gauge.HTL
