import AdS5CFT4.Moduli.LLMPeriodicYoung
import AdS5CFT4.Moduli.LLMSuperstarMetric
import AdS5CFT4.Moduli.LLMSuperstarFlux
/-! The actual periodic Young scalar and vector bulk kernels
both converge to the same superstar gray fields. At positive
height the nonlinear metric readout is continuous there,
yielding the selected superstar metric as a genuine pointwise
limit on arbitrary tangent pairs. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Periodic
open Real Filter Set MeasureTheory Superstar
open scoped Topology

def zBulk(k N:ℕ)(ρ y:ℝ):ℝ:=1/2-∫p:ℂ,K y ((ρ:ℂ)-p)*soft k N p
def vBulk(k N:ℕ)(ρ y:ℝ):ℝ:=∫p:ℂ,(ρ*VY (ρ-p.re) (-p.im) y)*soft k N p

def physicalMetric(q r θ z a:ℝ)(v w:Vel):ℝ:=
  let ρ:=planeR q r θ
  let y:=yCoord r θ
  (-hInv y z)*(v.dt+a*dphi v)*(w.dt+a*dphi w)+
    (dPlaneR q r θ v.dr v.dθ*dPlaneR q r θ w.dr w.dθ+
       dY r θ v.dr v.dθ*dY r θ w.dr w.dθ+ρ^2*dphi v*dphi w)/hInv y z+
    spherePlus y z*dot4 v.dn w.dn+sphereMinus y z*dot4 v.dk w.dk
def quantumMetric(k N:ℕ)(r θ:ℝ)(v w:Vel):ℝ:=
  let q:ℝ:=(k:ℝ)-1
  physicalMetric q r θ (zBulk k N (planeR q r θ) (yCoord r θ))
    (vBulk k N (planeR q r θ) (yCoord r θ)) v w

theorem physical_continuity{q r θ z a:ℝ}(Y:0<yCoord r θ)(Z1: -(1/2)<z)(Z2:z<1/2)(v w:Vel):
    ContinuousAt (fun x:ℝ×ℝ=>physicalMetric q r θ x.1 x.2 v w) (z,a):=by
  have Zp:0<1+2*z:=by linarith
  have Zm:0<1-2*z:=by linarith
  have D:0<1-4*z^2:=by nlinarith [mul_pos Zp Zm]
  have H:0<hInv (yCoord r θ) z:=by unfold hInv;positivity
  unfold physicalMetric hInv spherePlus sphereMinus
  dsimp only
  fun_prop (disch:=first | positivity | assumption | exact Zp.ne' | exact Zm.ne' | exact H.ne')

theorem periodic_superstar_metric{k:ℕ}(Kp:0<k){r θ:ℝ}(P:0<r)(θ0:0<θ)(θ1:θ<Real.pi/2)
    (v w:Vel):
    Tendsto (fun N=>quantumMetric k N r θ v w) atTop
      (𝓝 (original ((k:ℝ)-1) r θ v w)):=by
  let q:ℝ:=(k:ℝ)-1
  have Q:0≤q:=by unfold q;exact sub_nonneg.mpr (by exact_mod_cast Kp)
  let ρ:=planeR q r θ
  let y:=yCoord r θ
  let z:=greyZ q ρ y
  let a:=greyV q ρ y
  obtain ⟨Y,R⟩:=actual_coordinates Q P θ0 θ1
  have Z:=superstar_bulk_scalar Kp ρ Y R.le
  have A:=superstar_bulk_connection Kp ρ Y R.le
  have L:=Z.prodMk_nhds A
  have ⟨lo,hi⟩:=grey_range Q Y (r:=ρ)
  have C:=physical_continuity (q:=q) Y lo hi v w (a:=a)
  have T:=C.tendsto.comp L
  rw [←superstar_metric Q P θ0 θ1 v w]
  exact T

#print axioms physical_continuity
#print axioms periodic_superstar_metric
end AdS5CFT4.Moduli.LLM.Periodic
