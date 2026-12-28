import AdS5CFT4.Perturbative.IIBCutCovariantWindow

/-! One-sided joint delta regularization: shrink a positive invariant
mass-square window (0,ε)², normalize by its actual Lebesgue measure
ε², and prove convergence to the extracted double-shell density.
This validates the measured phase-space total from the original
non-distributional Cartesian volumes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Metric Filter Real
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure sphere8_area)
open scoped ENNReal Topology

def squareWindow (e:ℝ):Set (ℝ×ℝ):=Ioo 0 e×ˢ Ioo 0 e
theorem square_meas(e:ℝ):MeasurableSet (squareWindow e):=measurableSet_Ioo.prod measurableSet_Ioo

theorem square_volume {e:ℝ}(he:0<e):(volume:Measure (ℝ×ℝ)) (squareWindow e)=ENNReal.ofReal (e^2):=by
  unfold squareWindow
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod (volume:Measure ℝ) from rfl,
    Measure.prod_prod,Real.volume_Ioo,sub_zero,←ENNReal.ofReal_mul he.le,pow_two]

theorem square_ball {e:ℝ}(he:0<e):squareWindow e⊆ball (0:ℝ×ℝ) e:=by
  rintro ⟨a,b⟩ h
  have A:a∈Ioo (0:ℝ) e:=h.1
  have B:b∈Ioo (0:ℝ) e:=h.2
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_of_pos A.1,abs_of_pos B.1,max_lt_iff]
  exact ⟨A.2,B.2⟩

theorem square_integrable (f:ℝ×ℝ→ℝ)(hf:Continuous f)(e:ℝ):
    IntegrableOn f (squareWindow e):=by
  have H:IntegrableOn f (Icc (0:ℝ) e×ˢ Icc (0:ℝ) e):=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact H.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

def squareAverage (f:ℝ×ℝ→ℝ)(e:ℝ):ℝ:=(∫c in squareWindow e,f c)/e^2

theorem squareAverage_tends (f:ℝ×ℝ→ℝ)(hf:Continuous f):
    Tendsto (squareAverage f) (𝓝[>]0) (𝓝 (f 0)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,H⟩:=Metric.continuousAt_iff.mp hf.continuousAt (ε/2) (by positivity)
  have E:∀ᶠ e:ℝ in 𝓝[>]0,e∈Ioo 0 δ:=by
    filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ) :
      ∀ᶠ e:ℝ in 𝓝[>]0,e<δ)] with e A B
    exact ⟨A,B⟩
  filter_upwards [E] with e he
  have ep:0<e:=he.1
  have vol:(volume:Measure (ℝ×ℝ)).real (squareWindow e)=e^2:=by
    rw [Measure.real,square_volume he.1,ENNReal.toReal_ofReal (by positivity)]
  have hfin:(volume:Measure (ℝ×ℝ)) (squareWindow e)<⊤:=by rw [square_volume he.1];exact ENNReal.ofReal_lt_top
  have G:∀ᵐ c:ℝ×ℝ ∂volume.restrict (squareWindow e),‖f c-f 0‖≤ε/2:=by
    apply ae_restrict_of_forall_mem (square_meas e)
    intro c hc
    have B:c∈ball (0:ℝ×ℝ) δ:=ball_subset_ball he.2.le (square_ball he.1 hc)
    exact le_of_lt (by simpa [Real.dist_eq,Real.norm_eq_abs] using H B)
  have N:=norm_setIntegral_le_of_norm_le_const_ae hfin G
  have Ic:IntegrableOn (fun _:ℝ×ℝ=>f 0) (squareWindow e):=integrableOn_const hfin.ne
  rw [integral_sub (square_integrable f hf e) Ic,setIntegral_const,vol,smul_eq_mul,Real.norm_eq_abs] at N
  rw [Real.dist_eq,squareAverage,show (∫c in squareWindow e,f c)/e^2-f 0=
    ((∫c in squareWindow e,f c)-e^2*f 0)/e^2 by field_simp [ep.ne'] <;> ring,
    abs_div,abs_of_pos (by positivity:e^2>0),div_lt_iff₀ (by positivity:e^2>0)]
  exact lt_of_le_of_lt N (by nlinarith [mul_pos hε (show e^2>0 by positivity)])
 
def normalizedWindowMass(Q e:ℝ):ℝ:=(volume:Measure P10).real (cartWindow Q (squareWindow e))/e^2

theorem actual_window_mass {Q e:ℝ}(hq:0<Q)(he:0<e)(hu:squareWindow e⊆target Q):
    normalizedWindowMass Q e=(32*π^4/105)*squareAverage (shellDensity Q) e:=by
  have H:=actual_cut_window hq (square_meas e) hu (fun _=>1) measurable_const
  simp only [mul_one,lintegral_const,Measure.restrict_apply_univ] at H
  have I:=square_integrable (shellDensity Q) (density_cont Q) e
  have P:0≤ᵐ[volume.restrict (squareWindow e)] shellDensity Q:=by
    apply ae_restrict_of_forall_mem (square_meas e)
    intro c hc
    unfold shellDensity shellInv
    dsimp
    positivity
  rw [←ofReal_integral_eq_lintegral_ofReal I P] at H
  have J:=congrArg ENNReal.toReal H
  have B:0≤∫c in squareWindow e,shellDensity Q c:=integral_nonneg_of_ae P
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_one,one_mul,ENNReal.toReal_ofReal B] at J
  change (volume:Measure P10).real (cartWindow Q (squareWindow e))=(∫c in squareWindow e,shellDensity Q c)*sphere8Measure.real univ at J
  rw [sphere8_area] at J
  unfold normalizedWindowMass squareAverage
  rw [J]
  ring

theorem measured_shell_limit {Q:ℝ}(hq:0<Q):
    Tendsto (normalizedWindowMass Q) (𝓝[>]0) (𝓝 ((phaseMeasure Q).real univ)):=by
  have L: Tendsto (fun e:ℝ=>(32*π^4/105)*squareAverage (shellDensity Q) e) (𝓝[>]0)
      (𝓝 ((32*π^4/105)*shellDensity Q 0)):=
    (squareAverage_tends _ (density_cont Q)).const_mul _
  have E:(32*π^4/105)*shellDensity Q 0=(phaseMeasure Q).real univ:=by
    rw [density_center hq,phase_mass hq];ring
  rw [E] at L
  apply L.congr'
  obtain ⟨δ,hδ,J,_⟩:=shell_near_zero hq 1 zero_lt_one
  filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ) :
      ∀ᶠ e:ℝ in 𝓝[>]0,e<δ)] with e he hsmall
  have hp:0<e:=he
  have H:squareWindow e⊆target Q:=(square_ball hp).trans ((ball_subset_ball hsmall.le).trans J)
  exact (actual_window_mass hq hp H).symm

#print axioms squareAverage_tends
#print axioms actual_window_mass
#print axioms measured_shell_limit
end AdS5CFT4.Perturbative.IIBCut
