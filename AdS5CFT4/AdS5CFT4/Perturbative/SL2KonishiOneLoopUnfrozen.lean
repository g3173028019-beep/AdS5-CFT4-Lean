import AdS5CFT4.Perturbative.SL2KonishiOneLoopWeight

/-! Actual un-frozen A(x),m(x) in the selected first-order source
model preserve the rational Z and measure jets. This avoids treating
cos p as constant beyond its justified first-order use. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real

def wc(x:ℝ):ℝ:=1+aPath x*Real.cos (pPath x)
def ws(x:ℝ):ℝ:=aPath x*Real.sin (pPath x)
def zn(x:ℝ):ℝ:=(1+aPath x)^2
def movingZR(x:ℝ):ℝ:=(wc x^2-ws x^2)/zn x
def movingZI(x:ℝ):ℝ:=2*wc x*ws x/zn x

theorem wc_zero:wc 0=1:=by simp [wc,aPath_zero]
theorem ws_zero:ws 0=0:=by simp [ws,aPath_zero]
theorem zn_zero:zn 0=1:=by simp [zn,aPath_zero]

theorem wc_deriv:HasDerivAt wc (-3/2) 0:=by
  convert (aPath_deriv.mul cPath_deriv).const_add 1 using 1
  · rfl
  · rw [aPath_zero,p0cos];ring
theorem ws_deriv:HasDerivAt ws (3*Real.sqrt 3/2) 0:=by
  convert aPath_deriv.mul sPath_deriv using 1
  · rfl
  · rw [aPath_zero,p0sin];ring
theorem zn_deriv:HasDerivAt zn 6 0:=by
  convert (aPath_deriv.const_add 1).pow 2 using 1
  · rfl
  · norm_num [aPath_zero]

theorem movingZR_deriv:HasDerivAt movingZR (-9) 0:=by
  convert ((wc_deriv.pow 2).sub (ws_deriv.pow 2)).div zn_deriv (by rw [zn_zero];norm_num) using 1
  · rfl
  · simp [wc_zero,ws_zero,zn_zero,Pi.pow_apply]
    norm_num
theorem movingZI_deriv:HasDerivAt movingZI (3*Real.sqrt 3) 0:=by
  convert ((wc_deriv.mul ws_deriv).const_mul 2).div zn_deriv (by rw [zn_zero];norm_num) using 1
  · funext x;change 2*wc x*ws x/zn x=2*(wc x*ws x)/zn x;ring
  · simp [wc_zero,ws_zero,zn_zero,Pi.mul_apply]
    ring

def measureDen(x:ℝ):ℝ:=1-2*aPath x*Real.cos (pPath x)+aPath x^2
def measureNum(x:ℝ):ℝ:=(1-aPath x)^2

theorem measureDen_zero:measureDen 0=1:=by simp [measureDen,aPath_zero]
theorem measureNum_zero:measureNum 0=1:=by simp [measureNum,aPath_zero]
theorem measureDen_deriv:HasDerivAt measureDen 3 0:=by
  have A:=(aPath_deriv.mul cPath_deriv).const_mul 2
  have B:=((hasDerivAt_const (0:ℝ) (1:ℝ)).sub A).add (aPath_deriv.pow 2)
  convert B using 1
  · funext x;change 1-2*aPath x*Real.cos (pPath x)+aPath x^2=1-2*(aPath x*Real.cos (pPath x))+aPath x^2;ring
  · simp [aPath_zero,p0cos]
    norm_num
theorem measureNum_deriv:HasDerivAt measureNum (-6) 0:=by
  convert ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub aPath_deriv).pow 2 using 1
  · rfl
  · simp [aPath_zero]
    norm_num

theorem moving_measure_jet:HasDerivAt (fun x=>measureNum x/measureDen x) (-9) 0:=by
  convert measureNum_deriv.div measureDen_deriv (by rw [measureDen_zero];norm_num) using 1
  rw [measureNum_zero,measureDen_zero];norm_num

theorem moving_binding:
    movingZR 0=zR 0∧movingZI 0=zI 0∧
    deriv movingZR 0=deriv zR 0∧deriv movingZI 0=deriv zI 0∧
    measureNum 0/measureDen 0=muPath 0∧deriv (fun x=>measureNum x/measureDen x) 0=deriv muPath 0:=by
  simp [movingZR,movingZI,wc_zero,ws_zero,zn_zero,zR_zero,zI_zero,
    movingZR_deriv.deriv,movingZI_deriv.deriv,zR_deriv.deriv,zI_deriv.deriv,
    measureNum_zero,measureDen_zero,mu_zero,moving_measure_jet.deriv,mu_deriv.deriv]

#print axioms moving_binding
end AdS5CFT4.Perturbative.SL2TreeHexagon
