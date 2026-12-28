import AdS5CFT4.Moduli.D3ThermalInfallELData
/-! Both un-gauge-fixed DBI Euler–Lagrange equations along the actual
explicit ingoing trajectory. The energy-level solution is promoted to
literal dynamics with actual partial derivatives, not a presumed first
integral. Open proper-time interval avoids imposing differentiability
conditions outside the released-from-rest trajectory. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology

def slopeRoot(T L H R0:ℝ):ℝ:=2*L^3*gapSlope T L H R0/T

theorem droot_jet(T L H R0 τ:ℝ):HasDerivAt (fallDroot T L H R0) (slopeRoot T L H R0) τ:=by
  unfold fallDroot slopeRoot
  apply (((hasDerivAt_id τ).const_mul (2*L^3*gapSlope T L H R0)).div_const T).congr_deriv
  ring

theorem genuine_radial_force_balance {T L H R0 R:ℝ}(tp:0<T)(lp:0<L)(rp:0<R):
    areaMassD T L R*Black.lapse L H R+areaMass T L R*Black.lapseD L H R/2-
      offsetD T L R*(releaseE T L H R0+potentialOffset T L H R)/areaMass T L R=slopeRoot T L H R0:=by
  unfold areaMassD areaMass Black.lapse Black.lapseD offsetD potentialOffset C4 slopeRoot gapSlope cost
  field_simp [tp.ne',lp.ne',rp.ne'];ring

theorem simplePR_jet {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    let R:=fallRadius T L H R0 τ
    let B:=areaMass T L R
    let P:=releaseE T L H R0+potentialOffset T L H R
    let d:=fallDroot T L H R0 τ
    let b:= -d/B
    HasDerivAt (simplePR T L H R0)
      (2*B*areaMassD T L R*b/(P+d)-B^2*(offsetD T L R*b+slopeRoot T L H R0)/(P+d)^2) τ:=by
  dsimp only
  have x:HasDerivAt (fallRadius T L H R0) (-fallDroot T L H R0 τ/areaMass T L (fallRadius T L H R0 τ)) τ:=by
    rw [←actual_discriminant_root tp lp hp rr τn τh]
    exact actual_proper_radial_branch tp lp hp rr τn τh
  have B:HasDerivAt (fun t=>areaMass T L (fallRadius T L H R0 t))
      (areaMassD T L (fallRadius T L H R0 τ)*(-fallDroot T L H R0 τ/areaMass T L (fallRadius T L H R0 τ))) τ:=
    (areaMass_jet T L _).comp τ x
  have C:HasDerivAt (fun t=>potentialOffset T L H (fallRadius T L H R0 t))
      (offsetD T L (fallRadius T L H R0 τ)*(-fallDroot T L H R0 τ/areaMass T L (fallRadius T L H R0 τ))) τ:=
    (offset_jet T L H _).comp τ x
  have pp:=EF_denom_pos tp lp hp rr τn τh
  apply (((B.pow 2).div ((C.const_add (releaseE T L H R0)).add (droot_jet T L H R0 τ)) pp.ne').congr_deriv)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.add_apply,Pi.pow_apply]
  field_simp [pp.ne']
  <;>ring

theorem radial_EL_algebra {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    deriv (simplePR T L H R0) τ=efRadPartial T L H (fallRadius T L H R0 τ)
      (pathV T L H R0 τ) (pathR T L H R0 τ):=by
  let R:=fallRadius T L H R0 τ
  let B:=areaMass T L R
  let P:=releaseE T L H R0+potentialOffset T L H R
  let d:=fallDroot T L H R0 τ
  have rp:0<R:=hp.trans_le (fallRadius_fourth tp lp hp rr τn τh).1
  have bp:0<B:=by unfold B areaMass;positivity [rp]
  have pp:0<P+d:=EF_denom_pos tp lp hp rr τn τh
  have eq:B^2*Black.lapse L H R=P^2-d^2:=EF_discriminant_identity tp lp hp rr τn τh
  have fr:areaMassD T L R*Black.lapse L H R+B*Black.lapseD L H R/2-offsetD T L R*P/B=slopeRoot T L H R0:=
    genuine_radial_force_balance tp lp rp
  have fr': B^2*slopeRoot T L H R0=areaMassD T L R*(P^2-d^2)+B^3*Black.lapseD L H R/2-B*offsetD T L R*P:=by
    rw [←eq,←fr]
    field_simp [bp.ne']
    <;>ring
  obtain ⟨a,b,c⟩:=EF_path_values tp lp hp rr τn τh
  have jet:=simplePR_jet tp lp hp rr τn τh
  rw [jet.deriv,efRadPartial,c,sqrt_one,a]
  change 2*B*areaMassD T L R*(-d/B)/(P+d)-B^2*(offsetD T L R*(-d/B)+slopeRoot T L H R0)/(P+d)^2=
    -areaMassD T L R*1-B*Black.lapseD L H R*(B/(P+d))^2/(2*1)+offsetD T L R*(B/(P+d))
  field_simp [bp.ne',pp.ne']
  linear_combination -2*fr'

/-- Actual time and radial Euler–Lagrange equations of the original
independent-velocity action for the explicit homogeneous D3 embedding. -/
theorem actual_original_Euler_Lagrange {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τp:0<τ)(τh:τ<fallTime T L H R0):
    let R:=fallRadius T L H R0 τ
    let a:=pathV T L H R0 τ
    let b:=pathR T L H R0 τ
    (deriv (pathPV T L H R0) τ=0)∧
    (deriv (pathPR T L H R0) τ=deriv (fun R=>originalEFAction T L H R a b) R):=by
  dsimp only
  have evV:pathPV T L H R0=ᶠ[𝓝 τ](fun _=> -releaseE T L H R0):=by
    filter_upwards [eventually_gt_nhds τp,eventually_lt_nhds τh] with t ht hth
    exact (actual_path_momenta tp lp hp rr ht.le hth.le).1
  have evR:pathPR T L H R0=ᶠ[𝓝 τ]simplePR T L H R0:=by
    filter_upwards [eventually_gt_nhds τp,eventually_lt_nhds τh] with t ht hth
    exact (actual_path_momenta tp lp hp rr ht.le hth.le).2
  have rp:=hp.trans_le (fallRadius_fourth tp lp hp rr τp.le τh.le).1
  have np:0<efNorm L H (fallRadius T L H R0 τ) (pathV T L H R0 τ) (pathR T L H R0 τ):=by
    rw [(EF_path_values tp lp hp rr τp.le τh.le).2.2];norm_num
  refine ⟨((hasDerivAt_const τ (-releaseE T L H R0)).congr_of_eventuallyEq evV).deriv,?_⟩
  rw [evR.deriv_eq,(actual_EF_R_partial lp rp np T).deriv]
  exact radial_EL_algebra tp lp hp rr τp.le τh.le
#print axioms genuine_radial_force_balance
#print axioms actual_original_Euler_Lagrange
end AdS5CFT4.Moduli.ThermalProbe
