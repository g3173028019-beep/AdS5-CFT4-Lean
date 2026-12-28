import AdS5CFT4.Moduli.D3BlackDecouplingBreathing
/-! The actual Fefferman–Graham radial chart of the independently
checked AdS5 planar black geometry, used only after the α′
first variation. The full finite-α′ geometry is asymptotically
flat, so this is an ordered limit, not an assertion that its
UV boundary is AdS. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter Set VolumeWarp
open scoped Topology
def fgA(lam z:ℝ):ℝ:=lam/z^2
def fgB(lam uH z:ℝ):ℝ:=uH^4*z^2/(4*lam)
def fgR(lam uH z:ℝ):ℝ:=sqrt (fgA lam z+fgB lam uH z)
theorem fgA_pos {lam z:ℝ}(lp:0<lam)(zp:0<z):0<fgA lam z:=by unfold fgA;positivity
theorem fgB_nonneg {lam:ℝ}(lp:0<lam)(uH z:ℝ):0≤fgB lam uH z:=by unfold fgB;positivity
theorem fgR_pos {lam z:ℝ}(lp:0<lam)(zp:0<z)(uH:ℝ):0<fgR lam uH z:=by unfold fgR;positivity [fgA_pos lp zp,fgB_nonneg lp uH z]
theorem fgR_square {lam z:ℝ}(lp:0<lam)(zp:0<z)(uH:ℝ):
    (fgR lam uH z)^2=fgA lam z+fgB lam uH z:=by
  unfold fgR
  exact sq_sqrt (by positivity [fgA_pos lp zp,fgB_nonneg lp uH z])
theorem rad_fg_products {lam z:ℝ}(lp:0<lam)(zp:0<z)(uH:ℝ):
    4*fgA lam z*fgB lam uH z=uH^4:=by
  unfold fgA fgB
  field_simp [lp.ne',zp.ne'] <;>ring
theorem true_fg_horizon_gap {lam z:ℝ}(lp:0<lam)(zp:0<z)(uH:ℝ):
    (fgR lam uH z)^4-uH^4=(fgA lam z-fgB lam uH z)^2:=by
  rw [show (fgR lam uH z)^4=((fgR lam uH z)^2)^2 by ring,fgR_square lp zp]
  linear_combination rad_fg_products lp zp uH
theorem actual_fgR_jet {lam z:ℝ}(lp:0<lam)(zp:0<z)(uH:ℝ):
    HasDerivAt (fgR lam uH) (-(fgA lam z-fgB lam uH z)/(z*fgR lam uH z)) z:=by
  have A:=((hasDerivAt_const z lam).div (hasDerivAt_pow 2 z) (pow_ne_zero 2 zp.ne'))
  have B:=(((hasDerivAt_pow 2 z).const_mul (uH^4)).div_const (4*lam))
  have p:0<fgA lam z+fgB lam uH z:=by positivity [fgA_pos lp zp,fgB_nonneg lp uH z]
  have d:HasDerivAt (fun t=>fgA lam t+fgB lam uH t) _ z:=A.add B
  unfold fgR
  apply (d.sqrt p.ne').congr_deriv
  unfold fgA fgB
  field_simp [lp.ne',zp.ne',(sqrt_pos.mpr p).ne'] <;>ring
theorem true_fg_radial_metric {lam uH z:ℝ}(lp:0<lam)(hp:0<uH)(zp:0<z)
    (ext:fgB lam uH z<fgA lam z):
    sqrt lam/(fgR lam uH z)^2*((deriv (fgR lam uH) z)^2/blackf (uH^4) (fgR lam uH z))=
      sqrt lam/z^2:=by
  have Rp:=fgR_pos lp zp uH
  have gap:0<fgA lam z-fgB lam uH z:=sub_pos.mpr ext
  rw [(actual_fgR_jet lp zp uH).deriv]
  have f:blackf (uH^4) (fgR lam uH z)=(fgA lam z-fgB lam uH z)^2/(fgR lam uH z)^4:=by
    unfold blackf
    rw [←true_fg_horizon_gap lp zp]
    field_simp [Rp.ne']
  rw [f]
  field_simp [Rp.ne',zp.ne',gap.ne'] <;>ring
theorem actual_fg_exterior {lam uH z:ℝ}(lp:0<lam)(hp:0<uH)(zp:0<z)
    (ext:fgB lam uH z<fgA lam z):uH<fgR lam uH z:=by
  have E:=true_fg_horizon_gap lp zp uH
  have P:0<(fgA lam z-fgB lam uH z)^2:=pow_pos (sub_pos.mpr ext) 2
  have F:uH^4<(fgR lam uH z)^4:=by linarith
  by_contra Q
  have q:fgR lam uH z≤uH:=le_of_not_gt Q
  have bad:=pow_le_pow_left₀ (fgR_pos lp zp uH).le q 4
  linarith
theorem leading_in_true_FG {lam z:ℝ}(lp:0<lam)(zp:0<z)(uH:ℝ):
    leadingU lam uH (fgR lam uH z)=lam/(4*z^4)+uH^8*z^4/(64*lam^3):=by
  unfold leadingU
  rw [show (fgR lam uH z)^4=((fgR lam uH z)^2)^2 by ring,fgR_square lp zp]
  unfold fgA fgB
  field_simp [lp.ne',zp.ne'] <;>ring
theorem first_variation_in_true_FG {lam uH z:ℝ}(lp:0<lam)(zp:0<z):
    Tendsto (fun a=>U (physicalL lam a) (physicalC lam uH a) (a*fgR lam uH z)/a^2)
      (𝓝[>] 0) (𝓝 (lam/(4*z^4)+uH^8*z^4/(64*lam^3))):=by
  rw [←leading_in_true_FG lp zp]
  exact actual_deformU_limit lp uH (fgR lam uH z)
theorem ordered_FG_source {lam:ℝ}(lp:0<lam)(uH:ℝ):
    Tendsto (fun z=>z^4*(canonicalScale*leadingU lam uH (fgR lam uH z))) (𝓝[>] 0)
      (𝓝 (canonicalScale*(lam/4))):=by
  have c:Continuous (fun z:ℝ=>canonicalScale*(lam/4+uH^8*z^8/(64*lam^3))):=by fun_prop
  have h:=c.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
  change Tendsto _ _ (𝓝 (canonicalScale*(lam/4+uH^8*(0:ℝ)^8/(64*lam^3)))) at h
  rw [show canonicalScale*(lam/4+uH^8*(0:ℝ)^8/(64*lam^3))=canonicalScale*(lam/4) by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  change 0<z at zp
  rw [leading_in_true_FG lp zp]
  field_simp [lp.ne',zp.ne'] <;>ring
theorem canonical_breathing_dimension {lam:ℝ}(lp:0<lam):
    HasDerivAt (deriv (phiPotential (throatL lam))) (32/(throatL lam)^2) 0∧
      (∀d:ℝ,0<d→(d*(d-4)=32↔d=8)):=⟨canonical_mass _,fun _ h=>heavy_Delta h⟩
#print axioms actual_fgR_jet
#print axioms true_fg_radial_metric
#print axioms first_variation_in_true_FG
#print axioms ordered_FG_source
#print axioms canonical_breathing_dimension
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
