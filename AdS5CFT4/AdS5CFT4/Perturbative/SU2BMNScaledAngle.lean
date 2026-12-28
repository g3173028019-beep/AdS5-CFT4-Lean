import AdS5CFT4.Perturbative.SU2BMNRootLimits
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! True leading scaled SU2 scattering angle at moving opposite roots.
The finite-g bare phase and *entire* BES leading term both contribute.
The sign and J+2 trace length distinguish this from SL2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_moving_bare_BMN{g P:ℕ→ℝ}{p:ℝ}(G:Tendsto g atTop atTop)
    (P0:Tendsto P atTop (𝓝 p))(p0:0<p):
    Tendsto (fun J=>g J*bareAngle (g J) (P J/g J)) atTop
      (𝓝 (p/bmnEnergy p)):=by
  let r:=fun J:ℕ=>cotRecip (g J) (P J/g J)
  have E0:0<bmnEnergy p:=by unfold bmnEnergy;positivity
  have P1:Tendsto (fun J=>P J/g J) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using P0.mul ((tendsto_inv_atTop_zero).comp G)
  have C:Tendsto (fun J=>cos (P J/g J/2)) atTop (𝓝 1):=by
    simpa only [zero_div,cos_zero,Function.comp_def] using continuous_cos.continuousAt.tendsto.comp (P1.div_const 2)
  have D:= (moving_bmn_energy G P0).mul C
  rw [mul_one] at D
  have A:=moving_gsin G (P0.div_const 2)
  have Y:Tendsto (fun J=>g J*r J) atTop (𝓝 (p/2/bmnEnergy p)):=by
    have V:=A.div D E0.ne'
    apply V.congr
    intro J
    unfold r cotRecip
    change (g J*sin (P J/2/g J))/(energy (g J) (P J/g J)*cos (P J/g J/2))=g J*(sin (P J/g J/2)/(energy (g J) (P J/g J)*cos (P J/g J/2)))
    rw [show P J/2/g J=P J/g J/2 by ring]
    ring
  have R0:Tendsto r atTop (𝓝 0):=by
    have T:=Y.mul ((tendsto_inv_atTop_zero).comp G)
    rw [mul_zero] at T
    apply T.congr'
    filter_upwards [G (eventually_gt_atTop (0:ℝ))] with J H
    change 0<g J at H
    change g J*r J*(g J)⁻¹=r J
    field_simp [H.ne']
  have R:Tendsto r atTop (𝓝[≠] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨R0,?_⟩
    have U:∀ᶠ J in atTop,0<P J:=P0 (Ioi_mem_nhds p0)
    have V:∀ᶠ J in atTop,P J/g J<1:=P1 (Iio_mem_nhds zero_lt_one)
    filter_upwards [U,V,G (eventually_gt_atTop (0:ℝ))] with J U1 V1 H
    change 0<g J at H
    have A:0<P J/g J:=div_pos U1 H
    have B:0<sin (P J/g J/2):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
    have D1:0<cos (P J/g J/2):=by
      linarith [cos_small (show |P J/g J|≤1 by rw [abs_of_pos A];exact V1.le)]
    exact (div_pos B (mul_pos (energy_pos _ _) D1)).ne'
  have L:HasDerivAt arctan 1 0:=by simpa using Real.hasDerivAt_arctan 0
  have S:Tendsto (fun x:ℝ=>arctan x/x) (𝓝[≠] 0) (𝓝 1):=by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using L.tendsto_slope_zero
  have T:=(Y.mul (S.comp R)).const_mul 2
  rw [mul_one,show 2*(p/2/bmnEnergy p)=p/bmnEnergy p by ring] at T
  apply T.congr'
  filter_upwards [R self_mem_nhdsWithin] with J H
  have N:r J≠0:=H
  unfold bareAngle
  change 2*(g J*r J*(arctan (r J)/r J))=g J*(2*arctan (r J))
  field_simp [N]

theorem bmnAmp_neg_actual(p:ℝ):bmnAmp (-p)= -bmnAmp p:=by
  unfold bmnAmp bmnEnergy
  rw [neg_sq]
  ring

theorem sphere_scaled_phase_identity(p:ℝ):
    p/bmnEnergy p-4*p^2*bmnAmp p^3/(1+bmnAmp p^2)=p*(2-bmnEnergy p):=by
  let e:=bmnEnergy p
  let a:=bmnAmp p
  have E0:0<e:=by unfold e bmnEnergy;positivity
  have V:e^2=1+4*p^2:=by unfold e bmnEnergy;rw [sq_sqrt (by positivity)]
  have J:0<1+e:=by positivity
  have B:2*p*a=e-1:=by
    unfold a bmnAmp
    change 2*p*(2*p/(1+e))=e-1
    field_simp [J.ne']
    nlinarith [V]
  have C:a^2=(e-1)/(1+e):=by
    unfold a bmnAmp
    change (2*p/(1+e))^2=(e-1)/(1+e)
    field_simp [J.ne']
    nlinarith [V]
  have F:a^2/(1+a^2)=(e-1)/(2*e):=by
    rw [C,show 1+(e-1)/(1+e)=2*e/(1+e) by field_simp [J.ne'] <;>ring]
    field_simp [J.ne',E0.ne'] <;>ring
  change p/e-4*p^2*a^3/(1+a^2)=p*(2-e)
  have T:4*p^2*a^3/(1+a^2)=p*(e-1)^2/e:=by
    calc
      _=2*p*(2*p*a)*(a^2/(1+a^2)):=by ring
      _=_:=by rw [B,F];field_simp [E0.ne'] <;>ring
  rw [T]
  field_simp [E0.ne']
  ring

theorem actual_moving_SU2_BMN_phase{g P:ℕ→ℝ}{p:ℝ}
    (G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p))(p0:0<p):
    Tendsto (fun J=>g J*scatteringAngle (g J) (P J/g J)) atTop (𝓝 (p*(2-bmnEnergy p))):=by
  have T:=actual_moving_BES_BMN G P0 P0.neg
  rw [bmnAmp_neg_actual] at T
  have W:p* -p*bmnAmp p* -bmnAmp p*(-bmnAmp p-bmnAmp p)/(1-bmnAmp p* -bmnAmp p)=
      -2*p^2*bmnAmp p^3/(1+bmnAmp p^2):=by
    rw [show 1-bmnAmp p* -bmnAmp p=1+bmnAmp p^2 by ring]
    ring
  rw [W] at T
  have U:= (actual_moving_bare_BMN G P0 p0).add (T.const_mul 2)
  rw [show p/bmnEnergy p+2*(-2*p^2*bmnAmp p^3/(1+bmnAmp p^2))=
      p/bmnEnergy p-4*p^2*bmnAmp p^3/(1+bmnAmp p^2) by ring,sphere_scaled_phase_identity] at U
  apply U.congr
  intro J
  unfold scatteringAngle
  rw [neg_div]
  ring

#print axioms actual_moving_SU2_BMN_phase
end AdS5CFT4.Perturbative.BetheFiniteG
