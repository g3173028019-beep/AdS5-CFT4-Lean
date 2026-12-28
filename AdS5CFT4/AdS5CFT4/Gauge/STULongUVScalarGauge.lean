import AdS5CFT4.Gauge.STULongUVGaugeLimit
/-! Gauge-corrected BF scalar finite parts. The exact radial
gauge shift is suppressed by t² in the weighted UV variable,
since each background scalar derivative vanishes at round
AdS. This is checked from actual unequal-charge rational
background, not a gauge condition imposed on the boundary. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def scalarGaugeCoeff(Q:Charge)(t:ℝ)(i:N):ℝ:=
  2/cUV Q t*∑j:N,(Q i-Q j)/(bUV Q t i*bUV Q t j)
theorem actual_scalar_gauge_coeff(Q:Charge)(M t:ℝ)(i:N)
    (B:∀j:N,bUV Q t j≠0)(C:cUV Q t≠0):
    (physicalUV Q M t).xp i/(physicalUV Q M t).Bp=
      (t:ℂ)^2*(scalarGaugeCoeff Q t i:ℂ):=by
  have V(j:N):1/bUV Q t j-1/bUV Q t i=t^2*((Q i-Q j)/(bUV Q t i*bUV Q t j)):=by
    field_simp [B i,B j]
    unfold bUV
    ring
  have E:cUV Q t-3/bUV Q t i=t^2*∑j:N,(Q i-Q j)/(bUV Q t i*bUV Q t j):=by
    rw [mul_sum,←Finset.sum_congr rfl (fun j _=>V j)]
    norm_num [Fin.sum_univ_three,cUV]
    ring
  change ((2*(cUV Q t/3-1/bUV Q t i):ℝ):ℂ)/(↑(cUV Q t/3):ℂ)=_
  push_cast
  unfold scalarGaugeCoeff
  push_cast
  have E2:((cUV Q t:ℝ):ℂ)-3/(bUV Q t i:ℂ)=(t:ℂ)^2*∑j:N,((Q i:ℂ)-Q j)/((bUV Q t i:ℂ)*bUV Q t j):=by
    exact_mod_cast E
  field_simp [ofReal_ne_zero.mpr C]
  linear_combination E2
theorem scalar_gauge_coeff_cont(Q:Charge)(i:N):ContinuousAt (fun t:ℝ=>scalarGaugeCoeff Q t i) 0:=by
  have B(j:N):ContinuousAt (bUV Q · j) 0:=by unfold bUV;fun_prop
  have B0(j:N):bUV Q 0 j≠0:=by simp [bUV]
  have C:ContinuousAt (cUV Q) 0:=by
    unfold cUV
    exact (((continuousAt_const (y:=1)).div (B 0) (B0 0)).add
      ((continuousAt_const (y:=1)).div (B 1) (B0 1))).add ((continuousAt_const (y:=1)).div (B 2) (B0 2))
  have C0:cUV Q 0≠0:=by norm_num [cUV,bUV]
  have H(j:N):ContinuousAt (fun t:ℝ=>(Q i-Q j)/(bUV Q t i*bUV Q t j)) 0:=
    (continuousAt_const (y:=Q i-Q j)).div ((B i).mul (B j)) (mul_ne_zero (B0 i) (B0 j))
  unfold scalarGaugeCoeff
  simp only [Fin.sum_univ_three]
  exact ((continuousAt_const (y:=2)).div C C0).mul (((H 0).add (H 1)).add (H 2))
theorem actual_scalar_gauge_shift_vanish(Q:Charge)(M:ℝ){y:ℝ→State15}
    (B:Tendsto (fun t:ℝ=>(t:ℂ)^2*y t 3) (𝓝[>] 0) (𝓝 0))(i:N):
    Tendsto (fun t:ℝ=>(physicalUV Q M t).xp i/(physicalUV Q M t).Bp*y t 3) (𝓝[>] 0) (𝓝 0):=by
  have C:=Complex.continuous_ofReal.continuousAt.comp (scalar_gauge_coeff_cont Q i)
  have T: Tendsto (fun t:ℝ=>(scalarGaugeCoeff Q t i:ℂ)) (𝓝[>] 0) (𝓝 (scalarGaugeCoeff Q 0 i:ℂ)):=
    C.continuousWithinAt.tendsto
  have V:∀ᶠ t in 𝓝 (0:ℝ),∀j:N,bUV Q t j≠0:=by
    have H(j:N):∀ᶠ t in 𝓝 (0:ℝ),bUV Q t j≠0:=by
      have S:ContinuousAt (bUV Q · j) 0:=by unfold bUV;fun_prop
      exact S.eventually_ne (by simp [bUV])
    filter_upwards [H 0,H 1,H 2] with t E0 E1 E2 j
    fin_cases j <;>assumption
  have W:∀ᶠ t in 𝓝 (0:ℝ),cUV Q t≠0:=by
    have H:=physical_uv_analytic Q M
    have C0:(physicalUV Q M 0).Bp≠0:=by simp [physical_uv_zero]
    filter_upwards [H.Bp.continuousAt.eventually_ne C0] with t H
    intro Z
    apply H
    simp [physicalUV,Z]
  have E:∀ᶠ t in 𝓝[>] (0:ℝ),(physicalUV Q M t).xp i/(physicalUV Q M t).Bp*y t 3=
      (scalarGaugeCoeff Q t i:ℂ)*((t:ℂ)^2*y t 3):=by
    filter_upwards [V.filter_mono nhdsWithin_le_nhds,W.filter_mono nhdsWithin_le_nhds] with t v w
    rw [actual_scalar_gauge_coeff Q M t i v w]
    ring
  have L:=T.mul B
  rw [mul_zero] at L
  exact L.congr' (E.mono fun _ H=>H.symm)
theorem actual_uv_scalar_finite_limit(Q:Charge)(M:ℝ){y:ℝ→State15}{src:UVSources}{resp:UVResponses}
    (B:Tendsto (fun t:ℝ=>(t:ℂ)^2*y t 3) (𝓝[>] 0) (𝓝 0))
    (R:Tendsto (uvFiniteResponse y src) (𝓝[>] (0:ℝ)) (𝓝 resp)):
    (Tendsto (fun t:ℝ=>uvScalar (physicalUV Q M t) (y t) 0-(Real.log t:ℂ)*src 3)
      (𝓝[>] 0) (𝓝 (resp 0)))∧
    (Tendsto (fun t:ℝ=>uvScalar (physicalUV Q M t) (y t) 1-(Real.log t:ℂ)*src 4)
      (𝓝[>] 0) (𝓝 (resp 1))):=by
  constructor
  · have T:=(tendsto_pi_nhds.mp R (0:Fin 5)).sub (actual_scalar_gauge_shift_vanish Q M B 0)
    rw [sub_zero] at T
    apply T.congr
    intro t
    simp [uvFiniteResponse,uvResponseRead,uvSourceTail,uvScalar,longOfState,Pi.sub_apply,Pi.smul_apply,Complex.real_smul] <;>ring
  · have T:=(tendsto_pi_nhds.mp R (1:Fin 5)).sub (actual_scalar_gauge_shift_vanish Q M B 1)
    rw [sub_zero] at T
    apply T.congr
    intro t
    simp [uvFiniteResponse,uvResponseRead,uvSourceTail,uvScalar,longOfState,Pi.sub_apply,Pi.smul_apply,Complex.real_smul] <;>ring
#print axioms actual_scalar_gauge_coeff
#print axioms actual_uv_scalar_finite_limit
end AdS5CFT4.Gauge.STULongDual
