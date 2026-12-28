import AdS5CFT4.Gauge.STULongFullClosure
/-! Close the original metric components using the actual
physical background and actual coordinate radial constraints.
Symmetry of the true covariant Ricci/stress residual and the
linearized contracted divergence of the remaining slice are
the standard smooth geometric inputs; Maxwell/scalar Noether
conservation and the explicit Fourier divergence were separately
checked. No global radial boundary condition is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU

theorem actual_radial_residual_zero(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)
    (bg:∀(R:ℂ→ₗ[ℝ]ℝ) a b,baseRic M B a b=radStress M (projVal F R) P (projMatter F R) 0 a b)
    (C:∀R:ℂ→ₗ[ℝ]ℝ,actualCon M B P F R):
    residualC M B P F 1 0=0∧residualC M B P F 1 2=0∧traceReversed M (residualC M B P F) 1 1=0:=by
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext
    · rw [read_real_res];exact sub_eq_zero.mpr (C Complex.reLm).1
    · rw [read_imag_res];exact sub_eq_zero.mpr (C Complex.imLm).1
  · apply Complex.ext
    · rw [read_real_res];exact sub_eq_zero.mpr (C Complex.reLm).2.1
    · rw [read_imag_res];exact sub_eq_zero.mpr (C Complex.imLm).2.1
  · apply Complex.ext
    · rw [trace_reversal_rr_real _ _ _ _ (bg Complex.reLm)]
      exact sub_eq_zero.mpr (C Complex.reLm).2.2
    · rw [trace_reversal_rr_imag _ _ _ _ (bg Complex.imLm)]
      exact sub_eq_zero.mpr (C Complex.imLm).2.2

theorem actual_physical_metric_closure{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)
    (ap:0<aPoly Q M r)(mp:0≤M)(F:FourierFields)
    (hn:conDet (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) F.s (mom F)≠0)
    (C:∀R:ℂ→ₗ[ℝ]ℝ,actualCon (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r) F R)
    (sym:∀a b,residualC (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r) F a b=
      residualC (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r) F b a)
    (BI:∀a:N,residualDiv (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) F.s (mom F)
      (sliceResidual (rationalBase Q M r rp qp ap) (traceReversed (rationalBase Q M r rp qp ap)
        (residualC (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r) F))) a=0):
    ∀a b,residualC (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r) F a b=0:=by
  let G:=rationalBase Q M r rp qp ap
  let B:=physicalBGJet Q M r
  let P:=actualMatter Q M r
  have BG (R:ℂ→ₗ[ℝ]ℝ)(a b:N):baseRic G B a b=radStress G (projVal F R) P (projMatter F R) 0 a b:=
    actual_reduced_background_zero rp qp ap mp _ _ a b
  have H:=actual_radial_residual_zero G B P F BG C
  exact full_residual_closure G B F.s (mom F) (residualC G B P F) hn sym H.1 H.2.1 H.2.2 BI
#print axioms actual_radial_residual_zero
#print axioms actual_physical_metric_closure
end AdS5CFT4.Gauge.STULongDual
