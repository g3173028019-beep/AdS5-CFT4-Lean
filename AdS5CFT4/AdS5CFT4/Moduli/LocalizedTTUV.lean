import AdS5CFT4.Moduli.LocalizedTTBoltBoundary
/-! UV coefficients of the actual polynomialized l=1 scalar row.
Compactify z=1/r; the rescaled principal and first radial coefficients
and the unscaled zero-order coefficient have continuous extensions.
The corresponding indicial roots then follow by an actual limit.
Neither convergence of Frobenius series nor global solution existence
is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Filter Real
open scoped Topology

def Fbar(L m z:ℝ):ℝ:=1/L^2+z^2-m*z^4
def Pbar(L m z:ℝ):ℝ:=2/L^2+2*m*z^4
def Dbar(m z:ℝ):ℝ:= -2+4*m*z^2
def timeBar(L m z:ℝ):ℝ:=
  -Dbar m z*(Pbar L m z+2*Fbar L m z)/(2*Fbar L m z)-8*m*z^2
def radialBar(L m z M:ℝ):ℝ:=
  (Pbar L m z)^2/(2*Fbar L m z)+8*Fbar L m z-Pbar L m z+M

def principalBar(L m z:ℝ):ℝ:= -Fbar L m z*Dbar m z
def firstBar(L m z:ℝ):ℝ:=
  -(Pbar L m z+3*Fbar L m z)*Dbar m z+timeBar L m z*2*Fbar L m z
def zeroBar(L m z M:ℝ):ℝ:=
  radialBar L m z M*Dbar m z+timeBar L m z*(Pbar L m z+8*Fbar L m z)

theorem compactified_background {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    let g:=physicalBg L H u
    let m:=Global.mass L H
    g.f/u^2=Fbar L m u⁻¹∧g.fp/u=Pbar L m u⁻¹∧masterD g=Dbar m u⁻¹:=by
  have up:=hp.trans hu
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold physicalBg sampledBackground Fbar Global.F
    dsimp only
    field_simp [up.ne'];ring
  · unfold physicalBg sampledBackground Pbar Global.FD
    dsimp only
    field_simp [up.ne']
  · change eliminationDenom (Global.F L (Global.mass L H) u) (Global.FD L (Global.mass L H) u) u=_
    rw [uniform_denom lp up]
    unfold Dbar;ring

theorem compactified_time_radial {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(M:ℝ):
    let g:=physicalBg L H u
    let m:=Global.mass L H
    u^2*timeCoeff g=timeBar L m u⁻¹∧radialCoeff g M=radialBar L m u⁻¹ M:=by
  let g:=physicalBg L H u
  have up:=hp.trans hu
  have fp:0<g.f:=exterior_lapse_pos lp hp hu
  obtain ⟨f,p,d⟩:=compactified_background lp hp hu
  dsimp only at f p d ⊢
  constructor
  · unfold timeBar
    rw [←f,←p,←d]
    change u^2*timeCoeff g= -masterD g*(g.fp/u+2*(g.f/u^2))/(2*(g.f/u^2))-8*Global.mass L H*(u⁻¹)^2
    have e:g.fpp-g.fp/u= -8*Global.mass L H/u^4:=by
      unfold g physicalBg sampledBackground
      dsimp only
      unfold Global.FDD Global.FD
      field_simp [up.ne'];ring
    unfold timeCoeff masterD eliminationDenom
    rw [show g.u=u from rfl]
    field_simp [up.ne',fp.ne']
    field_simp [up.ne'] at e
    linear_combination 2*g.f*e
  · unfold radialBar
    rw [←f,←p]
    unfold radialCoeff
    rw [show (physicalBg L H u).u=u from rfl]
    field_simp [up.ne',fp.ne']

theorem actual_scaled_master {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(M:ℝ):
    let g:=physicalBg L H u
    let m:=Global.mass L H
    masterPrincipal g/u^2=principalBar L m u⁻¹∧
    masterFirst g/u=firstBar L m u⁻¹∧masterZero g M=zeroBar L m u⁻¹ M:=by
  let g:=physicalBg L H u
  have up:=hp.trans hu
  obtain ⟨f,p,d⟩:=compactified_background lp hp hu
  obtain ⟨a,b⟩:=compactified_time_radial lp hp hu M
  dsimp only at f p d a b ⊢
  constructor
  · unfold principalBar
    rw [←f,←d]
    unfold masterPrincipal;ring
  constructor
  · unfold firstBar
    rw [←f,←p,←d,←a]
    unfold masterFirst
    rw [show (physicalBg L H u).u=u from rfl]
    field_simp [up.ne']
  · unfold zeroBar
    rw [←f,←p,←d,←a,←b]
    unfold masterZero
    rw [show (physicalBg L H u).u=u from rfl]
    field_simp [up.ne']

theorem compactified_values {L:ℝ}(lp:0<L)(m M:ℝ):
    principalBar L m 0=2/L^2∧firstBar L m 0=18/L^2∧zeroBar L m 0 M=24/L^2-2*M:=by
  unfold principalBar firstBar zeroBar timeBar radialBar Fbar Pbar Dbar
  norm_num
  refine ⟨by ring,?_,?_⟩
  all_goals field_simp [lp.ne'] <;>ring

theorem actual_UV_limits {L H:ℝ}(lp:0<L)(hp:0<H)(M:ℝ):
    Tendsto (fun u=>masterPrincipal (physicalBg L H u)/u^2) atTop (𝓝 (2/L^2))∧
    Tendsto (fun u=>masterFirst (physicalBg L H u)/u) atTop (𝓝 (18/L^2))∧
    Tendsto (fun u=>masterZero (physicalBg L H u) M) atTop (𝓝 (24/L^2-2*M)):=by
  let m:=Global.mass L H
  have fv:0<Fbar L m 0:=by simp [Fbar];positivity
  have cf:Continuous (Fbar L m):=by unfold Fbar;fun_prop
  have cp:Continuous (Pbar L m):=by unfold Pbar;fun_prop
  have cd:Continuous (Dbar m):=by unfold Dbar;fun_prop
  have ca:ContinuousAt (timeBar L m) 0:=by
    unfold timeBar
    exact (((cd.continuousAt.neg.mul (cp.continuousAt.add (cf.continuousAt.const_mul 2))).div
      (cf.continuousAt.const_mul 2) (by positivity)).sub (by fun_prop))
  have cb:ContinuousAt (fun z=>radialBar L m z M) 0:=by
    unfold radialBar
    apply (((((cp.continuousAt.pow 2).div (cf.continuousAt.const_mul 2) (by positivity)).add
      (cf.continuousAt.const_mul 8)).sub cp.continuousAt).add continuousAt_const)
  have c1:ContinuousAt (principalBar L m) 0:=cf.continuousAt.neg.mul cd.continuousAt
  have c2:ContinuousAt (firstBar L m) 0:=
    ((cp.continuousAt.add (cf.continuousAt.const_mul 3)).neg.mul cd.continuousAt).add
      ((ca.mul continuousAt_const).mul cf.continuousAt)
  have c3:ContinuousAt (fun z=>zeroBar L m z M) 0:=
    (cb.mul cd.continuousAt).add (ca.mul (cp.continuousAt.add (cf.continuousAt.const_mul 8)))
  obtain ⟨v1,v2,v3⟩:=compactified_values lp m M
  have h1:=c1.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h2:=c2.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h3:=c3.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [v1] at h1
  rw [v2] at h2
  rw [v3] at h3
  refine ⟨?_,?_,?_⟩
  · apply h1.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    exact (actual_scaled_master lp hp hu M).1.symm
  · apply h2.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    exact (actual_scaled_master lp hp hu M).2.1.symm
  · apply h3.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    exact (actual_scaled_master lp hp hu M).2.2.symm
#print axioms actual_UV_limits
end AdS5CFT4.Moduli.Localized.GL
