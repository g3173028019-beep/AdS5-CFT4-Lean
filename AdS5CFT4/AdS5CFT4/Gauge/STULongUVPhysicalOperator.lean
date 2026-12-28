import AdS5CFT4.Gauge.STULongUVHatBind
import AdS5CFT4.Gauge.STULongUVHatResidue
import AdS5CFT4.Gauge.STULongFuchsOperator
/-! Actual UV coefficient function and its agreement with
the original unequal-charge radial state for t=1/r>0.
The boundary residue below is only the true t→0 endpoint;
the physical exterior includes all original finite-charge terms. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def physicalUVRHS(Q:Charge)(h:ℝ)(s k:ℂ)(t:ℝ)(a:State15):State15:=
  uvHatRHS (physicalUV Q (horizonM Q h) t) (aHatUV Q (horizonM Q h) t:ℂ) (gHatUV Q t:ℂ) (t:ℂ) s k a
theorem physical_uv_rhs_actual{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15)(i:Fin 15):
    let t:ℂ:=((1/r:ℝ):ℂ)
    physicalUVRHS Q h s (k:ℂ) (1/r) a i=
      -t^(-uvHatWeight i-1)*physSlope Q h qp s (k:ℂ) (r,uvHatToStatic t a) i-(uvHatWeight i:ℂ)*a i:=by
  dsimp only
  have rp:=hp.trans hr
  let M:=horizonM Q h
  let t:ℂ:=((1/r:ℝ):ℂ)
  have tn:t≠0:=ofReal_ne_zero.mpr (one_div_ne_zero rp.ne')
  have ap:=physical_ap hp hr qp temp
  have A:aUV Q M (1/r)≠0:=by
    intro E;rw [actual_aUV Q M rp,E,mul_zero] at ap;exact lt_irrefl 0 ap
  have P:pUV Q (1/r)≠0:=by
    have E:=Ppos rp qp
    intro H;rw [show Moduli.STU.P Q r=pPoly Q r by rfl,actual_pUV Q rp,H,mul_zero] at E;exact lt_irrefl 0 E
  have B:=actual_physical_uv_coeffs rp qp ap
  have α: (physicalUV Q M (1/r)).α=6+t^2*(aHatUV Q M (1/r):ℂ):=by
    change (αUV Q M (1/r):ℂ)=6+((1/r:ℝ):ℂ)^2*(aHatUV Q M (1/r):ℂ)
    exact_mod_cast uv_alpha_hat Q M (1/r) A
  have γ: (physicalUV Q M (1/r)).γ=6+t^2*(gHatUV Q (1/r):ℂ):=by
    change (γUV Q (1/r):ℂ)=6+((1/r:ℝ):ℂ)^2*(gHatUV Q (1/r):ℂ)
    exact_mod_cast uv_gamma_hat Q (1/r) P
  have H:=uv_hat_rhs_actual (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r)
    (matterLogD Q M r) (fun j=>axionLogD Q M j r) t s (k:ℂ) (aHatUV Q M (1/r):ℂ) (gHatUV Q (1/r):ℂ)
    tn (physical_complex_det hp hr qp temp s k hk hs.ne') a
    (by rw [B];exact α) (by rw [B];exact γ) i
  rw [B] at H
  unfold physicalUVRHS physSlope stateSlope
  rw [actual_safe_base Q M r qp rp ap]
  exact H
theorem physical_uv_rhs_zero(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    physicalUVRHS Q h s (k:ℂ) 0 a=uvLimitRHS s (Complex.I*(k:ℂ)) a:=by
  unfold physicalUVRHS
  simp only [ofReal_zero]
  exact actual_uv_hat_residue Q _ hs hk a
#print axioms physical_uv_rhs_actual
#print axioms physical_uv_rhs_zero
end AdS5CFT4.Gauge.STULongDual
