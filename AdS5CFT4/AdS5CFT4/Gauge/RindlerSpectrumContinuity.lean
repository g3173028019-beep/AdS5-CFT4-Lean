import AdS5CFT4.Gauge.RindlerFreeSpectrum
/-! Close the purely Euclidean line of the spectral identity by
actual dominated continuity, with real part of the Laplace time
fixed strictly between 0 and β. This proves the selected entire
open-strip spectral bridge, not distributional limits at its ends. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set MeasureTheory Filter
open scoped Topology
theorem thermal_time_continuous {θ:ℝ}(hp:0<θ)(hq:θ<βboost):
    Continuous (fun t:ℝ=>thermalIntegral ((θ:ℂ)+I*(t:ℂ))):=by
  let a:ℂ:=θ
  let b:ℂ:=(βboost:ℂ)-a
  have A:0<a.re:=hp
  have B:0<b.re:=by simpa [b,a] using sub_pos.mpr hq
  let μ:=volume.restrict (Ioi (0:ℝ))
  let Q:=fun p:ℝ=>‖boseLaplace a βboost p‖+‖boseLaplace b βboost p‖
  have Iq:Integrable Q μ:=(bose_integrable A βboost_pos).norm.add (bose_integrable B βboost_pos).norm
  let w:=fun t:ℝ=>a+I*(t:ℂ)
  have R(t:ℝ):(w t).re=a.re:=by simp [w,Complex.mul_re]
  have S(t:ℝ):((βboost:ℂ)-w t).re=b.re:=by simp [b,w,Complex.mul_re]
  have M:∀t:ℝ,AEStronglyMeasurable (thermalKernel (w t)) μ:=by
    intro t
    have J1:=bose_integrable (a:=w t) (by rw [R];exact A) βboost_pos
    have J2:=bose_integrable (a:=(βboost:ℂ)-w t) (by rw [S];exact B) βboost_pos
    exact (J1.add J2).aestronglyMeasurable
  have Bnd:∀t:ℝ,∀ᵐ p ∂μ,‖thermalKernel (w t) p‖≤Q p:=by
    intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
    unfold thermalKernel
    refine (norm_add_le _ _).trans ?_
    unfold Q
    rw [bose_norm βboost_pos P,bose_norm βboost_pos P,bose_norm βboost_pos P,bose_norm βboost_pos P,R,S]
  have C:∀ᵐ p ∂μ,Continuous (fun t:ℝ=>thermalKernel (w t) p):=by
    filter_upwards with p
    simp_rw [true_thermal_weights]
    have K:Continuous w:=continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact (continuous_const.mul ((K.neg.mul_const (p:ℂ)).cexp)).add
      (continuous_const.mul ((K.mul_const (p:ℂ)).cexp))
  exact continuous_of_dominated M Bnd Iq C
theorem strip_open:IsOpen strip:=show IsOpen (Complex.im ⁻¹' Ioo (-2*Real.pi) 0) from isOpen_Ioo.preimage Complex.continuous_im
theorem all_strip_spectrum {L:ℝ}(lp:0<L){z:ℂ}(Z:z∈strip):
    freeScalar L z=(1/(4*(Real.pi:ℂ)^2*(L:ℂ)^2))*thermalIntegral (I*z):=by
  rcases lt_trichotomy z.re 0 with H|H|H
  · exact negative_real_time lp Z H
  · let θ:= -z.im
    have hp:0<θ:=neg_pos.mpr Z.2
    have hq:θ<βboost:=by unfold θ βboost;linarith [Z.1]
    let X:=fun t:ℝ=>(t:ℂ)-(θ:ℂ)*I
    have X0:X 0=z:=by apply Complex.ext <;>simp [X,θ,Complex.mul_re,Complex.mul_im,H]
    have Xc:Continuous X:=Complex.continuous_ofReal.sub continuous_const
    have Xs(t:ℝ):X t∈strip:=by
      change -2*Real.pi<(X t).im∧(X t).im<0
      simp [X,Complex.mul_im,θ,Z.2]
      linarith [Z.1]
    have Xe(t:ℝ):I*X t=(θ:ℂ)+I*(t:ℂ):=by
      unfold X;ring_nf;simp [Complex.I_sq]
    have P:DifferentiableAt ℂ (primary 1 1) z:=
      (actual_primary_holomorphic 1 (by norm_num) z Z).differentiableAt (strip_open.mem_nhds Z)
    have C:ContinuousAt (freeScalar L) (X 0):=by
      rw [X0]
      unfold freeScalar
      exact (P.const_mul _).continuousAt
    have A:ContinuousAt (fun t=>freeScalar L (X t)) 0:=C.comp Xc.continuousAt
    have B:ContinuousAt (fun t:ℝ=>1/(4*(Real.pi:ℂ)^2*(L:ℂ)^2)*thermalIntegral (I*X t)) 0:=by
      simp_rw [Xe]
      exact ((thermal_time_continuous hp hq).const_mul _).continuousAt
    have V:=A.continuousWithinAt (s:=Ioi (0:ℝ))
    have W:=B.continuousWithinAt (s:=Ioi (0:ℝ))
    have E:(fun t:ℝ=>freeScalar L (X t))=ᶠ[𝓝[>] 0]
      (fun t=>1/(4*(Real.pi:ℂ)^2*(L:ℂ)^2)*thermalIntegral (I*X t)):=by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply real_time_positive lp (Xs t)
      simpa [X,Complex.mul_re] using (show 0<t from ht)
    have R:=tendsto_nhds_unique (V.tendsto.congr' E) W.tendsto
    simpa only [X0] using R
  · exact real_time_positive lp Z H
#print axioms thermal_time_continuous
#print axioms all_strip_spectrum
end AdS5CFT4.Gauge.Rindler
