import Mathlib
/-! Actual separated massless AdS₂ Neumann scalar Green profile
for the ordinary non-supersymmetric Wilson line, as in
Beccaria–Giombi–Tseytlin 1903.04365 Eq.(3.11–14), App.D.
The flat conformal Green and the covariant zero-mode-subtracted
Green are different representatives: the latter contains the
additive log(zz') term. Check the actual local jets first. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryLine

def r2(x y:ℝ):ℝ:=x^2+y^2
def logR(x y:ℝ):ℝ:=log (r2 x y)
def jet(x y:ℝ):ℝ:=2*x/r2 x y
def hess(x y:ℝ):ℝ:=2*(y^2-x^2)/(r2 x y)^2

theorem r2_symm(x y:ℝ):r2 x y=r2 y x:=by unfold r2;ring
theorem logR_symm(x y:ℝ):logR x y=logR y x:=by rw [logR,logR,r2_symm]

theorem logR_D{x y:ℝ}(R:0<r2 x y):HasDerivAt (fun u:ℝ=>logR u y) (jet x y) x:=by
  unfold logR jet r2 at *
  have D:=((hasDerivAt_id' x).pow 2).add_const (y^2)
  convert D.log R.ne' using 1 <;> simp only [Pi.pow_apply] <;> ring

theorem jet_D{x y:ℝ}(R:0<r2 x y):HasDerivAt (fun u:ℝ=>jet u y) (hess x y) x:=by
  unfold jet hess r2 at *
  have D:=((hasDerivAt_id' x).pow 2).add_const (y^2)
  convert ((hasDerivAt_id' x).const_mul 2).div D R.ne' using 1
  simp only [Pi.pow_apply]
  field_simp [R.ne']
  <;> ring

theorem logR_D2{x y:ℝ}(R:0<r2 x y):
    HasDerivAt (fun u:ℝ=>deriv (fun v:ℝ=>logR v y) u) (hess x y) x:=by
  have H:Continuous (fun u:ℝ=>r2 u y):=by unfold r2;fun_prop
  have P:∀ᶠ u in 𝓝 x,0<r2 u y:=H.continuousAt.eventually (Ioi_mem_nhds R)
  apply (jet_D R).congr_of_eventuallyEq
  filter_upwards [P] with u U
  exact (logR_D U).deriv

theorem transverse_D{x y:ℝ}(R:0<r2 x y):
    HasDerivAt (fun v:ℝ=>logR x v) (jet y x) y:=by
  simpa only [logR_symm x] using logR_D (show 0<r2 y x by rwa [r2_symm])
theorem transverse_D2{x y:ℝ}(R:0<r2 x y):
    HasDerivAt (fun v:ℝ=>deriv (fun w:ℝ=>logR x w) v) (hess y x) y:=by
  simpa only [logR_symm x] using logR_D2 (show 0<r2 y x by rwa [r2_symm])

theorem harmonic_log{x y:ℝ}(R:0<r2 x y):
    deriv (fun u:ℝ=>deriv (fun v:ℝ=>logR v y) u) x +
    deriv (fun u:ℝ=>deriv (fun v:ℝ=>logR x v) u) y=0:=by
  rw [(logR_D2 R).deriv,(transverse_D2 R).deriv]
  unfold hess
  rw [r2_symm y x]
  ring

/-- Direct logarithmic pole with its real normal derivative and
the actual angular flux of this direct singular term. -/
def singular(r:ℝ):ℝ:=-log (r^2)/(4*π)
theorem singular_D{r:ℝ}(R:0<r):HasDerivAt singular (-(1/(2*π*r))) r:=by
  unfold singular
  convert (((hasDerivAt_id' r).pow 2).log (pow_ne_zero 2 R.ne')).neg.div_const (4*π) using 1
  simp only [Pi.pow_apply]
  field_simp [R.ne',pi_ne_zero]
  <;>ring
theorem direct_flux{r:ℝ}(R:0<r):-(2*π*r)*deriv singular r=1:=by
  rw [(singular_D R).deriv];field_simp [pi_ne_zero,R.ne']

#print axioms harmonic_log
#print axioms direct_flux
end AdS5CFT4.Localization.OrdinaryLine
