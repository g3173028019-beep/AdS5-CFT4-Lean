import AdS5CFT4.Moduli.D3ShellChargeJump
/-! Radial weak F5 Bianchi equation across the *actual* source
shell. The magnetic flux of the piecewise metric is used throughout
the integral; its value at the one seam point is irrelevant.
For any differentiable compactly supported radial test function
the weak flux derivative is exactly the quantized delta source. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Set Filter MeasureTheory
open scoped Interval Topology

theorem actual_flux_test_pair {gs:ℝ}(gsp:0<gs)(h Q:ℝ){a R b:ℝ}(ap:0<a)(aR:a<R)(Rb:R<b)
    (ψ dψ:ℝ→ℝ)(d:∀r,HasDerivAt ψ (dψ r) r)(dc:Continuous dψ)(endpt:ψ b=0):
    -(∫r in Ioo a b,shellMagnetic gs h Q R r*dψ r)=
      (4*Real.pi^3*Q/gs)*ψ R:=by
  let M:=4*Real.pi^3*Q/gs
  have rp:=ap.trans aR
  have H:(fun r=>shellMagnetic gs h Q R r*dψ r)=ᵐ[volume.restrict (Ioo a b)]
      (Ioo R b).indicator (fun r=>M*dψ r):=by
    have off:∀ᵐ r:ℝ ∂volume.restrict (Ioo a b),r≠R:=
      ae_restrict_of_ae (Measure.ae_ne volume R)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,off] with r hr ne
    rcases lt_or_gt_of_ne ne with l|u
    · rw [actual_inner_flux gs h Q l,zero_mul,indicator_of_notMem (show r∉Ioo R b from fun ht=>not_lt_of_ge l.le ht.1)]
    · rw [actual_outer_flux gsp h Q rp u,indicator_of_mem (show r∈Ioo R b from ⟨u,hr.2⟩)]
  rw [integral_congr_ae H,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo R b⊆Ioo a b from fun r hr=>⟨aR.trans hr.1,hr.2⟩)]
  rw [integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le Rb.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>d r) (dc.intervalIntegrable _ _),endpt]
  change -(M*(0-ψ R))=M*ψ R
  ring

theorem quantized_radial_bianchi {gs α Q:ℝ}(gsp:0<gs)(N:ℕ)(qrel:Q=4*Real.pi*gs*N*α^2)
    (h:ℝ){a R b:ℝ}(ap:0<a)(aR:a<R)(Rb:R<b)
    (ψ dψ:ℝ→ℝ)(d:∀r,HasDerivAt ψ (dψ r) r)(dc:Continuous dψ)(endpt:ψ b=0):
    -(∫r in Ioo a b,shellMagnetic gs h Q R r*dψ r)=
      (2*Real.pi)^4*α^2*N*ψ R:=by
  rw [actual_flux_test_pair gsp h Q ap aR Rb ψ dψ d dc endpt,qrel]
  field_simp [gsp.ne'] <;>ring

#print axioms actual_flux_test_pair
#print axioms quantized_radial_bianchi
end AdS5CFT4.Moduli.UniformShell.Israel
