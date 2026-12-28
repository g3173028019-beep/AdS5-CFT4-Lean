import AdS5CFT4.Gauge.STUHelicalExteriorEnergy
/-! Positive work excludes a nonzero growing mode without
assuming simultaneous diagonalization of unequal fields.
Boundary work will be related to actual physical modes separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Filter Set
open scoped Topology ComplexConjugate
theorem no_growth_at_work{C:Coeff}{k:ℝ}{s:ℂ}(M:Canonical C k s)
    (hk:k≠0)(hs:0<s.re)(high:∀u∈ex,strictHigh (C.D u) k)
    (UV:Tendsto (workC M) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (workC M) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀u∈ex,∀i,M.U u i=0∧M.J u i=0:=by
  have R:Tendsto (fun z:ℂ=>(conj s*z).re) (𝓝 0) (𝓝 0):=by
    have C0:Continuous (fun z:ℂ=>(conj s*z).re):=Complex.continuous_re.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero,Complex.zero_re] using (C0.continuousAt (x:=(0:ℂ))).tendsto
  have U:Tendsto (work M) (𝓝[>] (0:ℝ)) (𝓝 0):=R.comp UV
  have I:Tendsto (work M) (𝓝[<] (1:ℝ)) (𝓝 0):=R.comp IR
  have mono:MonotoneOn (work M) ex:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun u hu=>(actual_energy_jet M hu).continuousAt.continuousWithinAt)
    · intro u hu
      rw [isOpen_Ioo.interior_eq] at hu
      exact (actual_energy_jet M hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [isOpen_Ioo.interior_eq] at hu
      rw [(actual_energy_jet M hu).deriv]
      exact (positive_energy M hk hs high hu).1
  have Z(u:ℝ)(hu:u∈ex):work M u=0:=by
    apply le_antisymm
    · apply ge_of_tendsto I
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hu.2)] with z hz p
      exact mono hu ⟨hu.1.trans p,hz⟩ p.le
    · apply le_of_tendsto U
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hu.1)] with z hz p
      exact mono ⟨hz,p.trans hu.2⟩ hu p.le
  intro u hu
  have E:HasDerivAt (work M) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
    exact Z z hz
  exact (positive_energy M hk hs high hu).2 ((actual_energy_jet M hu).unique E)
#print axioms no_growth_at_work
end AdS5CFT4.Gauge.STUHelicalExterior
