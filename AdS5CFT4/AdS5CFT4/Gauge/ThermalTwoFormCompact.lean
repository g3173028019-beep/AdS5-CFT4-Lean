import AdS5CFT4.Gauge.ThermalTwoFormStatic
/-! Genuine compact radial coordinate x=(H/r)^4 and selected static
topological B2/C2 equation. Actual ordinary chain derivatives of
both profiles imply the exact compact equation, not a guessed
hypergeometric or scalar-wave analogy. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalTwoForm
open Real Filter Set
open scoped Topology
def xD(H r:ℝ):ℝ:= -4*xUV H r/r
def xDD(H r:ℝ):ℝ:=20*xUV H r/r^2

theorem x_jet(H:ℝ){r:ℝ}(hr:0<r):HasDerivAt (xUV H) (xD H r) r:=by
  unfold xD xUV
  apply ((hasDerivAt_const r (H^4)).fun_div ((hasDerivAt_id' r).pow 4) (pow_ne_zero _ hr.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hr.ne'] <;>ring
theorem xd_jet(H:ℝ){r:ℝ}(hr:0<r):HasDerivAt (xD H) (xDD H r) r:=by
  unfold xD
  apply (((x_jet H hr).const_mul (-4)).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv
  unfold xD xDD
  field_simp [hr.ne'] <;>ring
theorem actual_range {H r:ℝ}(hH:0<H)(hr:H<r):xUV H r∈Ioo 0 1:=by
  have rp:=hH.trans hr
  unfold xUV
  exact ⟨by positivity,(div_lt_one (by positivity :0<r^4)).mpr
    (pow_lt_pow_left₀ hr hH.le (by decide :4≠0))⟩
theorem A_jet(H:ℝ){r:ℝ}(hr:0<r):HasDerivAt (A H) (1+3*xUV H r) r:=by
  unfold A xUV
  apply ((hasDerivAt_id' r).sub ((hasDerivAt_const r (H^4)).fun_div ((hasDerivAt_id' r).pow 3) (pow_ne_zero _ hr.ne'))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hr.ne'] <;>ring
def compactOp(x p dp ddp:ℝ):ℝ:=x^2*(1-x)*ddp+x*(1-2*x)*dp-p

theorem actual_compact_pullback {H r:ℝ}(hH:0<H)(hr:H<r)(U:ℝ→ℝ)
    (h1:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ U x)
    (h2:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (deriv U) x):
    deriv (fun s=>A H s*deriv (fun t=>U (xUV H t)) s) r-16*U (xUV H r)/r=
      16/r*compactOp (xUV H r) (U (xUV H r)) (deriv U (xUV H r)) (deriv (deriv U) (xUV H r)):=by
  have rp:=hH.trans hr
  have ex:(fun s=>A H s*deriv (fun t=>U (xUV H t)) s)=ᶠ[𝓝 r]
      (fun s=>A H s*(deriv U (xUV H s)*xD H s)):=by
    filter_upwards [eventually_gt_nhds hr] with s hs
    have D:HasDerivAt (fun t=>U (xUV H t)) (deriv U (xUV H s)*xD H s) s:=
      (h1 _ (actual_range hH hs)).hasDerivAt.comp s (x_jet H (hH.trans hs))
    rw [D.deriv]
  rw [ex.deriv_eq]
  have D:HasDerivAt (fun s=>deriv U (xUV H s)) (deriv (deriv U) (xUV H r)*xD H r) r:=
    (h2 _ (actual_range hH hr)).hasDerivAt.comp r (x_jet H rp)
  rw [((A_jet H rp).fun_mul (D.fun_mul (xd_jet H rp))).deriv]
  unfold compactOp A xD xDD xUV
  field_simp [rp.ne'] <;>ring

theorem physical_compact_equiv {H r:ℝ}(hH:0<H)(hr:H<r)(U:ℝ→ℝ)
    (h1:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ U x)
    (h2:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (deriv U) x):
    (deriv (fun s=>A H s*deriv (fun t=>U (xUV H t)) s) r=16*U (xUV H r)/r) ↔
      compactOp (xUV H r) (U (xUV H r)) (deriv U (xUV H r)) (deriv (deriv U) (xUV H r))=0:=by
  have E:=actual_compact_pullback hH hr U h1 h2
  constructor
  · intro H0;rw [H0,sub_self] at E
    exact (mul_eq_zero.mp E.symm).resolve_left (div_ne_zero (by norm_num) (hH.trans hr).ne')
  · intro C;rw [C,mul_zero] at E;linarith

#print axioms x_jet
#print axioms actual_compact_pullback
#print axioms physical_compact_equiv
end AdS5CFT4.Gauge.ThermalTwoForm
