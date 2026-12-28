import AdS5CFT4.Gauge.StrainWork
/-! Genuine induced horizon metric time shear of the geometric ramp.
The fixed-base tensor has no first-order area change, yet finite
optical shear; vacuum Raychaudhuri then forces the leading second-
gradient expansion and heating. Actual horizon identification and
smooth backreacted branch assumption are kept explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.Strain
open Real Filter Matrix AdS5CFT4.Gauge AdS5CFT4.Moduli
open scoped Topology BigOperators
def horizonG(H ε v:ℝ)(i:Sp):ℝ:=HotShear.spaceG (rampJet H ε v H) i
def horizonMixed(H ε v:ℝ)(i j:Sp):ℝ:=
    if i=j then deriv (fun t=>horizonG H ε t i) v/(2*horizonG H ε v i) else 0
theorem actual_horizonG_jet {H:ℝ}(hp:0<H)(ε v:ℝ)(i:Sp):
    HasDerivAt (fun t=>horizonG H ε t i) (σ i*ε*horizonG H ε v i) v:=by
  unfold horizonG HotShear.spaceG rampJet
  norm_num
  have D:HasDerivAt (fun t=>DilatonRamp.field H ε t H) ε v:=(DilatonRamp.actual_field_derivatives hp hp ε v).1
  convert ((D.const_mul (HotShear.σ i)).exp).const_mul (H^2) using 1 <;>simp only [σ] <;>ring
theorem actual_horizon_shear {H:ℝ}(hp:0<H)(ε v:ℝ)(i j:Sp):
    horizonMixed H ε v i j=mixedShear ε i j:=by
  unfold horizonMixed mixedShear
  by_cases E:i=j
  · subst j
    simp
    rw [(actual_horizonG_jet hp ε v i).deriv]
    have P:0<horizonG H ε v i:=by unfold horizonG HotShear.spaceG rampJet;positivity
    field_simp [P.ne'] <;>ring
  · simp [E]
theorem true_horizon_optical_norm {H:ℝ}(hp:0<H)(ε v:ℝ):
    (∑i:Sp,horizonMixed H ε v i i)=0∧
    (∑i:Sp,∑j:Sp,(horizonMixed H ε v i j)^2)=ε^2/2:=by
  simp_rw [actual_horizon_shear hp]
  exact actual_shear_expansion ε
def strainGradient:FluidHorizon.Ax→FluidHorizon.Sp→ℝ:=
    fun μ j=>if μ=j.succ then σ j/2 else 0
theorem strain_gradient_trace:FluidHorizon.expansion strainGradient=0:=by
  unfold FluidHorizon.expansion strainGradient
  norm_num [σ,HotShear.σ,Fin.sum_univ_succ]
theorem strain_sigma_normalized(i j:Sp):FluidHorizon.shear strainGradient i j=mixedShear 1 i j:=by
  rw [FluidHorizon.shear,strain_gradient_trace]
  unfold strainGradient mixedShear
  fin_cases i <;>fin_cases j <;>norm_num [σ,HotShear.σ]
theorem strain_norm:FluidHorizon.normSq strainGradient=1/2:=by
  unfold FluidHorizon.normSq
  simp_rw [strain_sigma_normalized]
  simpa using (actual_shear_expansion 1).2
theorem actual_strain_entropy {H G:ℝ}(hp:0<H)(gp:0<G)(F:ℝ→FluidHorizon.Mat)(κ transport area:ℝ→ℝ)
    (S:∀i j:Sp,Tendsto (fun e=>F e i j/e) FluidHorizon.Puncture (𝓝 (mixedShear 1 i j)))
    (K:Tendsto κ FluidHorizon.Puncture (𝓝 (2*H)))
    (slow:Tendsto (fun e=>transport e/e^2) FluidHorizon.Puncture (𝓝 0))
    (area0:Tendsto area FluidHorizon.Puncture (𝓝 (Black.horizonEntropy 1 H G)))
    (ray:∀ᶠ e in FluidHorizon.Puncture,transport e=κ e*(F e).trace-(F e*F e).trace):
    Tendsto (fun e=>area e*(F e).trace/e^2) FluidHorizon.Puncture (𝓝 (HotShear.viscosity 1 H G/Black.hawkingT 1 H)):=by
  have S':∀i j:Sp,Tendsto (fun e=>F e i j/e) FluidHorizon.Puncture (𝓝 (FluidHorizon.shear strainGradient i j)):=by simp_rw [strain_sigma_normalized]; exact S
  have R:=FluidHorizon.ray_entropy_expansion hp F strainGradient κ transport S' K slow ray
  rw [strain_norm] at R
  have T:=area0.mul R
  have E:Black.horizonEntropy 1 H G*(1/2/(2*H))=HotShear.viscosity 1 H G/Black.hawkingT 1 H:=by
    rw [Black.horizon_entropy_exact (by norm_num:0<(1:ℝ)) hp,HotShear.viscosity_value (by norm_num:0<(1:ℝ)) hp gp]
    unfold Black.hawkingT HotShear.area
    field_simp [gp.ne',hp.ne',pi_ne_zero];ring
  rw [E] at T
  exact T.congr (fun e=>by ring)
#print axioms actual_horizon_shear
#print axioms actual_strain_entropy
end AdS5CFT4.Gauge.Strain
