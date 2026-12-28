import AdS5CFT4.Gauge.STUCriticalBulkUV
/-! Actual one-sided asymptotic falloffs for the critical zero
mode. The boundary metric source, chemical potential and BF
logarithmic scalar source vanish; scalar and charge response
coefficients do not. The scalar falloff is genuinely O(z²)
with no z² log z term, in a coordinate with unchanged leading
defining-function normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
theorem true_critical_UV_limits {T:ℝ}(tp:0<T):
    Tendsto (fun z=>z^2*XDp T (1/z) criticalX) (𝓝[>] 0) (𝓝 0)∧
    Tendsto (fun z=>CDp T (1/z) criticalX) (𝓝[>] 0) (𝓝 0)∧
    Tendsto (fun z=>z^2*FDp T (1/z) criticalX) (𝓝[>] 0) (𝓝 0)∧
    (∀i,Tendsto (fun z=>LDp T (1/z) criticalX i/z^2) (𝓝[>] 0)
      (𝓝 (chargeFactor i*qD T criticalX)))∧
    Tendsto (fun z=>ADp T (1/z) criticalX/z^2) (𝓝[>] 0) (𝓝 (-JDp T criticalX)):=by
  obtain ⟨X,C,F,L,A⟩:=continuous_UV_data T criticalX
  obtain ⟨XZ,CZ,FZ,LZ,AZ⟩:=actual_UV_readout T
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,0<z:=self_mem_nhdsWithin
  refine ⟨?_,?_,?_,?_,?_⟩
  · have H:=X.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rw [XZ] at H
    exact H.congr' (E.mono (fun z zp=>(actual_UV_tangent tp zp).1.symm))
  · have H:=C.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rw [CZ] at H
    exact H.congr' (E.mono (fun z zp=>(actual_UV_tangent tp zp).2.1.symm))
  · have H:=F.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rw [FZ] at H
    exact H.congr' (E.mono (fun z zp=>(actual_UV_tangent tp zp).2.2.1.symm))
  · intro i
    have H:=(L i).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rw [LZ i] at H
    exact H.congr' (E.mono (fun z zp=>((actual_UV_tangent tp zp).2.2.2.1 i).symm))
  · have H:=A.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rw [AZ] at H
    exact H.congr' (E.mono (fun z zp=>(actual_UV_tangent tp zp).2.2.2.2.symm))
theorem critical_actual_nonzero_coefficients {T:ℝ}(tp:0<T):
    qD T criticalX>0∧JDp T criticalX=3*π^3*T^3/4∧
    chargeFactor 0*qD T criticalX<0∧ -JDp T criticalX<0:=by
  have q:0<qD T criticalX:=by rw [actual_critical_qD];positivity [hPath_pos tp criticalX,criticalX_pos]
  have E:JDp T criticalX=3*π^3*T^3/4:=by
    unfold JDp
    have J:8*π*(densityScale 1 T*rhoShapeD criticalX)=8*π*(3*π^2*T^3/(32*1)):=by
      rw [←(actual_fixedT_rho_jet 1 T criticalX).deriv,
          (actual_critical_source_tangent (show 0<(1:ℝ) by norm_num) tp).2.2.2.deriv]
    rw [J]
    ring
  refine ⟨q,E,?_,?_⟩
  · simp [chargeFactor];linarith
  · rw [E]
    exact neg_lt_zero.mpr (by positivity)
theorem critical_linearized_original_field_jets {T R:ℝ}(tp:0<T)(Rp:0≤R):
    HasDerivAt (fun x=>xEF (oneCharge (hPath T x) x) 1 (rPath T R x)) (XDp T R criticalX) criticalX∧
    HasDerivAt (fun x=>cEF (oneCharge (hPath T x) x) (rPath T R x)) (CDp T R criticalX) criticalX∧
    HasDerivAt (fun x=>fEF (oneCharge (hPath T x) x) (MPath T x) 1 (rPath T R x)) (FDp T R criticalX) criticalX∧
    (∀i,HasDerivAt (fun x=>lX (oneCharge (hPath T x) x) i (rPath T R x)) (LDp T R criticalX i) criticalX)∧
    HasDerivAt (fun x=>A0 (oneCharge (hPath T x) x) (MPath T x) 1 (hPath T x) 0 (rPath T R x))
      (ADp T R criticalX) criticalX:=by
  have X:(fun x=>xEF (oneCharge (hPath T x) x) 1 (rPath T R x))=Xp T R:=funext
    (fun x=>(actual_single_EF (h:=hPath T x) (x:=x) (rPath_pos tp Rp x)).1)
  have C:(fun x=>cEF (oneCharge (hPath T x) x) (rPath T R x))=Cp T R:=funext
    (fun x=>(actual_single_EF (h:=hPath T x) (x:=x) (rPath_pos tp Rp x)).2.1)
  have F:(fun x=>fEF (oneCharge (hPath T x) x) (MPath T x) 1 (rPath T R x))=Fp T R:=funext
    (fun x=>(actual_single_EF (h:=hPath T x) (x:=x) (rPath_pos tp Rp x)).2.2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [X];exact actual_Xp_jet tp Rp criticalX
  · rw [C];exact actual_Cp_jet tp Rp criticalX
  · rw [F];exact actual_Fp_jet tp Rp criticalX
  · intro i
    have L:(fun x=>lX (oneCharge (hPath T x) x) i (rPath T R x))=(fun x=>Lp T R x i):=funext
      (fun x=>actual_single_scalar (h:=hPath T x) (x:=x) (rPath_pos tp Rp x) i)
    rw [L]
    exact actual_Lp_jet tp Rp criticalX i
  · refine (actual_Ap_jet tp Rp criticalX).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds criticalX_pos] with x xp
    rw [actual_Ap_is_original tp Rp xp]
    exact (actual_single_A (hPath_pos tp x) xp).1
#print axioms true_critical_UV_limits
#print axioms critical_actual_nonzero_coefficients
#print axioms critical_linearized_original_field_jets
end AdS5CFT4.Gauge.STUCritical
