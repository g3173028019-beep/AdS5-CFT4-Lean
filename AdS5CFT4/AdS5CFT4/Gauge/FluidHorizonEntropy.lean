import AdS5CFT4.Gauge.FluidHorizonRiccati
import AdS5CFT4.Gauge.HotShearViscosity
/-! Genuine small-gradient entropy-production coefficient. Raychaudhuri
is supplied by the actual screen-map theorem; Einstein null Ricci
trace vanishes and the slow transport derivative of the first-order
vanishing expansion is o(ε²). These event-horizon/gradient-regularity
inputs are explicit. Do not claim existence of an arbitrary full
nonlinear fluid/gravity solution. The entropy normalization is the
independently checked Bekenstein–Hawking area and ordered Kubo η. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real Filter Matrix
open scoped Topology BigOperators
abbrev Puncture:Filter ℝ:=𝓝[≠] (0:ℝ)
theorem actual_optical_trace_limit(F:ℝ→Mat)(M:Ax→Sp→ℝ)
    (S:∀i j:Sp,Tendsto (fun e=>F e i j/e) Puncture (𝓝 (shear M i j))):
    Tendsto (fun e=>(F e).trace/e) Puncture (𝓝 0):=by
  have T:=tendsto_finsetSum Finset.univ (fun (i:Sp) _=>S i i)
  rw [actual_shear_trace] at T
  apply T.congr (fun e=>?_)
  unfold Matrix.trace Matrix.diag
  rw [Finset.sum_div]
theorem actual_optical_square_limit(F:ℝ→Mat)(M:Ax→Sp→ℝ)
    (S:∀i j:Sp,Tendsto (fun e=>F e i j/e) Puncture (𝓝 (shear M i j))):
    Tendsto (fun e=>(F e*F e).trace/e^2) Puncture (𝓝 (normSq M)):=by
  have A(i j:Sp):Tendsto (fun e=>(F e i j/e)*(F e j i/e)) Puncture (𝓝 ((shear M i j)^2)):=by
    have H:=(S i j).mul (S j i)
    have E:shear M i j*shear M j i=(shear M i j)^2:=by rw [actual_shear_sym M j i,pow_two]
    rw [E] at H
    exact H
  have T:=tendsto_finsetSum Finset.univ (fun (i:Sp) _=>tendsto_finsetSum Finset.univ (fun (j:Sp) _=>A i j))
  change Tendsto _ Puncture (𝓝 (normSq M)) at T
  apply T.congr (fun e=>?_)
  unfold Matrix.trace Matrix.diag
  simp_rw [Matrix.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem ray_entropy_expansion {H:ℝ}(hp:0<H)(F:ℝ→Mat)(M:Ax→Sp→ℝ)(κ transport:ℝ→ℝ)
    (S:∀i j:Sp,Tendsto (fun e=>F e i j/e) Puncture (𝓝 (shear M i j)))
    (K:Tendsto κ Puncture (𝓝 (2*H)))
    (slow:Tendsto (fun e=>transport e/e^2) Puncture (𝓝 0))
    (ray:∀ᶠ e in Puncture,transport e=κ e*(F e).trace-(F e*F e).trace):
    Tendsto (fun e=>(F e).trace/e^2) Puncture (𝓝 (normSq M/(2*H))):=by
  have F2:=actual_optical_square_limit F M S
  have C:2*H≠0:=by positivity
  have T:=(F2.add slow).div K C
  rw [add_zero] at T
  have NZ:∀ᶠ e in Puncture,κ e≠0:=K.eventually_ne C
  apply T.congr'
  filter_upwards [ray,NZ] with e R N
  change (((F e*F e).trace/e^2+transport e/e^2)/κ e)=(F e).trace/e^2
  rw [R]
  field_simp [N]
  <;>ring
theorem actual_fluid_entropy_production {H A G:ℝ}(hp:0<H)(ap:0<A)(gp:0<G)
    (B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(C0:Sp→Sp→ℝ)(CD:Ax→Sp→Sp→ℝ)
    (D:∀μ i j,HasDerivAt (C μ i j) (CD μ i j) 0)(E:∀i j,C 0 i j 0=C0 i j)
    (I:∀j:Ax,stressDiv H A B M j=0)(κ transport area:ℝ→ℝ)
    (K:Tendsto κ Puncture (𝓝 (2*H)))
    (slow:Tendsto (fun e=>transport e/e^2) Puncture (𝓝 0))
    (area0:Tendsto area Puncture (𝓝 (Moduli.Black.horizonEntropy 1 H G)))
    (ray:∀ᶠ e in Puncture,
      let F:Mat:=fun i j=>mixedOptical H e B M C C0 i j
      transport e=κ e*F.trace-(F*F).trace):
    let F:ℝ→Mat:=fun e i j=>mixedOptical H e B M C C0 i j
    Tendsto (fun e=>area e*(F e).trace/e^2) Puncture
      (𝓝 (2*HotShear.viscosity 1 H G*normSq M/Moduli.Black.hawkingT 1 H)):=by
  let F:ℝ→Mat:=fun e i j=>mixedOptical H e B M C C0 i j
  have S:∀i j:Sp,Tendsto (fun e=>F e i j/e) Puncture (𝓝 (shear M i j)):=
    actual_raised_shear hp ap B M C C0 CD D E I
  have R:=ray_entropy_expansion hp F M κ transport S K slow ray
  have T:=area0.mul R
  have H:Moduli.Black.horizonEntropy 1 H G*(normSq M/(2*H))=
    2*HotShear.viscosity 1 H G*normSq M/Moduli.Black.hawkingT 1 H:=by
    have V:=HotShear.shear_viscosity_entropy (by norm_num:0<(1:ℝ)) hp gp
    have P:0<Moduli.Black.horizonEntropy 1 H G:=by
      rw [Moduli.Black.horizon_entropy_exact (by norm_num:0<(1:ℝ)) hp]
      positivity
    rw [(div_eq_iff P.ne').mp V]
    unfold Moduli.Black.hawkingT
    field_simp [hp.ne',pi_ne_zero];ring
  rw [H] at T
  exact T.congr (fun e=>by ring)
theorem shear_production_nonneg(M:Ax→Sp→ℝ):0≤normSq M:=by
  unfold normSq
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
#print axioms actual_fluid_entropy_production
end AdS5CFT4.Gauge.FluidHorizon
