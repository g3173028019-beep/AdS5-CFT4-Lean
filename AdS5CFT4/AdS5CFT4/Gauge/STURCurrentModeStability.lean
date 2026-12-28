import AdS5CFT4.Gauge.STURCurrentModeEnergy
/-! Coupled no-growth theorem using the exact nonnegative work
identity and zero endpoint work. Monotonicity requires neither
a full Hilbert-space spectral theorem nor decoupling the three
source directions into equal-charge modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate

theorem no_growth_at_work {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(hp:0<h)
    (qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(sp:0<s.re)
    (UV:Tendsto (workC m) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (workC m) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀y∈exterior,∀i:Fin 3,m.U y i=0 ∧ m.J y i=0:=by
  have R:Tendsto (fun z:ℂ=>(conj s*z).re) (𝓝 0) (𝓝 0):=by
    have C:Continuous (fun z:ℂ=>(conj s*z).re):=Complex.continuous_re.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero,Complex.zero_re] using (C.continuousAt (x:=(0:ℂ))).tendsto
  have U:Tendsto (work m) (𝓝[>] (0:ℝ)) (𝓝 0):=R.comp UV
  have I:Tendsto (work m) (𝓝[<] (1:ℝ)) (𝓝 0):=R.comp IR
  have mono:MonotoneOn (work m) exterior:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun y hy=>(actual_positive_work m hy).continuousAt.continuousWithinAt)
    · intro y hy
      rw [isOpen_Ioo.interior_eq] at hy
      exact (actual_positive_work m hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [isOpen_Ioo.interior_eq] at hy
      rw [(actual_positive_work m hy).deriv]
      exact (positive_density m hp qp temp sp hy).1
  have Z(y:ℝ)(hy:y∈exterior):work m y=0:=by
    apply le_antisymm
    · apply ge_of_tendsto I
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hy.2)] with z hz p
      exact mono hy ⟨hy.1.trans p,hz⟩ p.le
    · apply le_of_tendsto U
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hy.1)] with z hz p
      exact mono ⟨hz,p.trans hy.2⟩ hy p.le
  intro y hy
  have E:HasDerivAt (work m) 0 y:=by
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact Z z hz
  exact (positive_density m hp qp temp sp hy).2 ((actual_positive_work m hy).unique E)

#print axioms no_growth_at_work
end AdS5CFT4.Gauge.STURCurrentMode
