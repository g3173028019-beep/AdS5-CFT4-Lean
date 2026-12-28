import AdS5CFT4.Gauge.GLTTTrialIntegral
/-! Actual weighted radial Laplacian boundary work of the
normalizable smooth TT tensor. The two-endpoint work is zero
in the Einstein-shifted operator's Dirichlet quadratic form.
The outward-normal sign at the inner endpoint does not affect
this result. Standard Levi-Civita Green identity is the
mathematical bridge from this contraction to the operator form. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real Filter MeasureTheory Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
open scoped Topology
def boundaryWork(L H u:ℝ):ℝ:=
  u^3*F L (mass L H) u*sum5 (fun a=>mixedH H u a a*
    nabla (F L (mass L H)) H u r a a)

theorem actual_radial_work {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    boundaryWork L H u= -(50/3)*u^2*F L (mass L H) u*(psi H u)^2:=by
  have up:=hp.trans hu
  unfold boundaryWork
  simp_rw [actual_nabla up (exterior_lapse_pos lp hp hu) (dF L (mass L H) up)]
  norm_num [sum5,Fin.sum_univ_three,nablaAlg,mixedH,eig,jet]
  field_simp [up.ne'];ring

theorem boundary_horizon {L H:ℝ}(lp:0<L)(hp:0<H):
    Tendsto (boundaryWork L H) (𝓝[>] H) (𝓝 0):=by
  let w:ℝ→ℝ:=fun u=> -(50/3)*u^2*F L (mass L H) u*(psi H u)^2
  have C:ContinuousAt w H:=by
    have F0:ContinuousAt (F L (mass L H)) H:=(dF L (mass L H) hp).continuousAt
    have P:ContinuousAt (psi H) H:=(psi_jet H hp).continuousAt
    exact ((continuousAt_const.mul (continuous_id.continuousAt.pow 2)).mul F0).mul (P.pow 2)
  have Z:w H=0:=by simp [w,zeroF lp hp]
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  rw [Z] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (actual_radial_work lp hp hu).symm

theorem boundary_UV {L H:ℝ}(lp:0<L)(hp:0<H):
    Tendsto (boundaryWork L H) atTop (𝓝 0):=by
  let w:ℝ→ℝ:=fun u=>-(50/3)*H^10*(1/u^8+L⁻¹^2/u^6-mass L H/u^10)
  have Z(k:ℕ)(K:0<k):Tendsto (fun u:ℝ=>1/u^k) atTop (𝓝 0):=by
    have D:=tendsto_rpow_neg_atTop (show 0<(k:ℝ) by exact_mod_cast K)
    apply D.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
    rw [Real.rpow_neg up.le,Real.rpow_natCast,one_div]
  have A:=Z 8 (by norm_num)
  have B:=Z 6 (by norm_num)
  have C:=Z 10 (by norm_num)
  have K:Tendsto w atTop (𝓝 0):=by
    have J:=((A.add (B.const_mul (L⁻¹^2))).sub (C.const_mul (mass L H))).const_mul (-(50/3)*H^10)
    have E:(fun u:ℝ=>-(50/3)*H^10*((1/u^8)+L⁻¹^2*(1/u^6)-mass L H*(1/u^10)))=w:=by
      funext u;unfold w;ring
    change Tendsto (fun u:ℝ=>-(50/3)*H^10*((1/u^8)+L⁻¹^2*(1/u^6)-mass L H*(1/u^10))) atTop _ at J
    rw [E] at J
    simpa using J
  apply K.congr'
  filter_upwards [eventually_gt_atTop H] with u hu
  rw [actual_radial_work lp hp hu]
  unfold w F psi
  field_simp [lp.ne',(hp.trans hu).ne'] <;>ring

#print axioms actual_radial_work
#print axioms boundary_horizon
#print axioms boundary_UV
end AdS5CFT4.Gauge.GLTT
