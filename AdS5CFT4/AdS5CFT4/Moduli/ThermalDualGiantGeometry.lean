import AdS5CFT4.Moduli.ThermalGiantGeometry
/-! Thermal dual giant: the D3 wraps the external S³ instead
of the internal S³. Its RR pullback is consequently the
electric horizon-regular C4 rather than the magnetic angle
term of the sphere giant. The independent classical flux and
orientation are inherited from the global product background. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalDualGiant
open Real Matrix Finset
open scoped BigOperators
open GlobalBlackNull
open AdS5CFT4.Protected.D3

def liftDual(y dy ν:ℝ)(x:Four):Tangent:=
  ⟨x 0,dy/(2*sqrt y)*x 0,0,ν*x 0,fun i=>x i.succ,0⟩
def clock(μ y dy:ℝ):ℝ:=lapse μ y-dy^2/(4*y*lapse μ y)
def q(μ y dy ν:ℝ):ℝ:=clock μ y dy-ν^2
def rr(y yh:ℝ):ℝ:=y^2-yh^2
def WZ(y yh dy ν a b:ℝ):ℝ:=rr y yh*density a b*wedge adsCoframe (liftDual y dy ν)
def lag(μ y yh dy ν:ℝ):ℝ:=genericL (volume y) (clock μ y dy) 1 0 (rr y yh) ν

theorem actual_induced{μ y:ℝ}(yp:0 < y)(Fp:0 < lapse μ y)(dy ν a b:ℝ)(x v:Four):
    ThermalGiant.background μ y 0 a b (liftDual y dy ν x) (liftDual y dy ν v)=
      ∑ i,induced (q μ y dy ν) y a b i i*x i*v i:=by
  simp [ThermalGiant.background,liftDual,unit3,induced,Fin.sum_univ_succ,q,clock]
  field_simp [yp.ne',Fp.ne',(sqrt_pos.mpr yp).ne']
  ring_nf
  rw [sq_sqrt yp.le]
  ring

theorem actual_WZ(y yh dy ν a b:ℝ):WZ y yh dy ν a b=rr y yh*density a b:=by
  have E:Matrix.of (fun i j:Fin 4=>adsCoframe (liftDual y dy ν (frameBasis j)) i)=1:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [adsCoframe,liftDual,frameBasis,one_apply]
  unfold WZ wedge
  rw [E,det_one,mul_one]

theorem actual_internalWZ_zero(y dy ν:ℝ):wedge sphereCoframe (liftDual y dy ν)=0:=by
  unfold wedge
  apply Matrix.det_eq_zero_of_row_eq_zero 2
  intro j
  simp [sphereCoframe,liftDual,frameBasis]

theorem rr_derivative(y yh:ℝ):HasDerivAt (fun t=>rr t yh) (2*y) y:=by
  unfold rr
  simpa using ((hasDerivAt_id' y).pow 2).sub_const (yh^2)

/-- Dimensionless y=r²/L²: the electric four-form potential
is zero at the regular horizon and its derivative 2y is the
original 4r³dr/L⁴ volume factor in this coordinate. -/
theorem rr_horizon_and_flux{r L yh:ℝ}(rp:0 < r)(Lp:0 < L):
    rr yh yh=0 ∧ HasDerivAt (fun t=>rr (t^2/L^2) yh) (4*r^3/L^4) r:=by
  constructor
  · simp [rr]
  · have R:HasDerivAt (fun t:ℝ=>t^2/L^2) (2*r/L^2) r:=by
      convert (hasDerivAt_pow 2 r).div_const (L^2) using 1 <;>norm_num
    have D:=(rr_derivative (r^2/L^2) yh).comp r R
    apply D.congr_deriv
    field_simp [Lp.ne'] <;>ring

theorem actual_lagrangian{μ y yh dy ν a b:ℝ}(yp:0 < y)(hq:0≤ q μ y dy ν)(hb:0≤sin b):
    -sqrt (-(induced (q μ y dy ν) y a b).det)+WZ y yh dy ν a b=density a b*lag μ y yh dy ν:=by
  rw [DBI_density hq yp.le hb,actual_WZ]
  unfold lag genericL q
  ring

#print axioms actual_induced
#print axioms actual_lagrangian
#print axioms rr_horizon_and_flux
end AdS5CFT4.Moduli.ThermalDualGiant
