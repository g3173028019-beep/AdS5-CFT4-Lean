import AdS5CFT4.Moduli.SphereSTUOneBY
/-! Finite cutoff cancellation proved before removing the cutoff.
The remaining function B(s) vanishes at s=0; its actual derivative
gives the finite Casimir plus charged energy, independently from
the ADM formula used earlier. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology
theorem w_zero(L m q:ℝ):w L m q 0=1:=by simp [w,warg]
theorem rr_zero(q:ℝ):rr q 0=1:=by simp [rr]
theorem warg_jet(L m q:ℝ):HasDerivAt (warg L m q) (L^2) 0:=by
  have S:=((hasDerivAt_id' (0:ℝ)).const_mul (L^2))
  have A:=((hasDerivAt_id' (0:ℝ)).const_mul m).const_sub 1
  have D:=((hasDerivAt_id' (0:ℝ)).const_mul q).const_add 1
  apply (((S.fun_mul A).fun_div D (by simp)).const_add 1).congr_deriv
  simp
theorem w_jet(L m q:ℝ):HasDerivAt (w L m q) (L^2/2) 0:=by
  convert (warg_jet L m q).sqrt (by simp [warg]) using 1
  all_goals first | rfl | simp [warg]
theorem rr_jet(q:ℝ):HasDerivAt (rr q) (q/3) 0:=by
  convert (((((hasDerivAt_id' (0:ℝ)).const_mul q).const_add 1).log (by simp)).div_const 3).exp using 1
  all_goals first | rfl | simp

theorem B_zero(L m q:ℝ):B L m q 0=0:=by simp [B,rr_zero,w_zero];ring
theorem B_jet(L m q:ℝ):HasDerivAt (B L m q) (q+3*m/2+3*L^2/8) 0:=by
  have A:=(((hasDerivAt_id' (0:ℝ)).const_mul (2*q)).const_add 3)
  have C:=(((hasDerivAt_id' (0:ℝ)).const_mul q).const_add 1)
  have D:=(((hasDerivAt_id' (0:ℝ)).const_mul m).const_sub 1)
  have W:HasDerivAt (fun s=>1+w L m q s) (L^2/2) 0:=(w_jet L m q).const_add 1
  apply (((rr_jet q).const_mul (3/2)).sub (((A.fun_div C (by simp)).fun_mul D).fun_div W (by simp [w_zero]))).congr_deriv
  simp [w_zero];ring

theorem genuine_B_slope(L m q:ℝ):
    Tendsto (fun s=>B L m q s/s) (𝓝[>] (0:ℝ)) (𝓝 (q+3*m/2+3*L^2/8)):=by
  have D:=(B_jet L m q).tendsto_slope_zero_right
  simpa [B_zero,div_eq_mul_inv,mul_comm] using D
theorem reciprocal_cutoff_tendsto:
    Tendsto (fun r:ℝ=>1/r^2) atTop (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow 2
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    exact div_pos one_pos (pow_pos rp 2)

theorem genuine_BY_energy {L h q G:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    Tendsto (byCut G L (mAt L q h) q) atTop
      (𝓝 (excitation G L h q+3*Real.pi*L^2/(32*G))):=by
  let m:=mAt L q h
  have A:=((w_jet L m q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp reciprocal_cutoff_tendsto
  rw [w_zero] at A
  have C:=(genuine_B_slope L m q).comp reciprocal_cutoff_tendsto
  have J:=(A.mul C).const_mul (normK G)
  have E:normK G*(1*(q+3*m/2+3*L^2/8))=
      excitation G L h q+3*Real.pi*L^2/(32*G):=by
    unfold excitation normK m
    ring
  rw [E] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  rw [by_rationalized Lp qp (hp.trans hr) (exterior_positive Lp hp hr qp) G]
  dsimp [m];ring

#print axioms B_jet
#print axioms genuine_BY_energy
end AdS5CFT4.Moduli.SphereSTUOne
