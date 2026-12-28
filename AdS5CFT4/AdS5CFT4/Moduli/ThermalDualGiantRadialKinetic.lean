import AdS5CFT4.Moduli.ThermalDualGiantLocalBranch
/-! True local radial inertia of the same fixed-charge dual
giant. The positive static Hessian is paired with the original
DBI time kinetic term, so only the selected radial quadratic
oscillator is stable; no assertion of full D3 perturbation
stability or thermodynamic dominance. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalDualGiant
open Real Filter Set
open scoped Topology
open GlobalBlackNull

def reducedLag(μ y yh w p:ℝ):ℝ:= -fixedR μ y yh w p
def radialMomentum(μ y w p:ℝ):ℝ:=
    internalMass y p*w/(4*y*lapse μ y*sqrt (clock μ y w))
def inertia(μ y p:ℝ):ℝ:=internalMass y p/(4*y*lapse μ y*sqrt (lapse μ y))

theorem actual_radial_momentum{μ y yh w p:ℝ}(A:0<clock μ y w):
    HasDerivAt (fun v=>reducedLag μ y yh v p) (radialMomentum μ y w p) w:=by
  have H:=(((hasDerivAt_id' w).pow 2).div_const (4*y*lapse μ y)).const_sub (lapse μ y)
  have D:=((H.sqrt A.ne').const_mul (-internalMass y p)).add_const (rr y yh)
  unfold reducedLag fixedR clock radialMomentum
  convert D using 1
  · funext v;simp only [Pi.pow_apply,clock]
    ring
  · simp only [Pi.pow_apply,clock]
    ring

theorem actual_inertia{μ y yh p:ℝ}(yp:0<y)(Fp:0<lapse μ y):
    HasDerivAt (fun w=>deriv (fun v=>reducedLag μ y yh v p) w) (inertia μ y p) 0:=by
  have A:0<clock μ y 0:=by simpa [clock] using Fp
  have C:ContinuousAt (clock μ y) 0:=by unfold clock;fun_prop
  have F:∀ᶠ w:ℝ in 𝓝 0,0<clock μ y w:=C (Ioi_mem_nhds A)
  have D:DifferentiableAt ℝ (fun w=>4*y*lapse μ y*sqrt (clock μ y w)) 0:=by
    unfold clock
    fun_prop (disch:=first | positivity | simpa [clock] using A.ne')
  have E:0<4*y*lapse μ y*sqrt (clock μ y 0):=by positivity
  have J:=(((hasDerivAt_id' (0:ℝ)).const_mul (internalMass y p)).div D.hasDerivAt E.ne')
  have K:HasDerivAt (fun w=>radialMomentum μ y w p) (inertia μ y p) 0:=by
    unfold radialMomentum inertia
    apply J.congr_deriv
    simp [clock]
    field_simp [yp.ne',Fp.ne',(sqrt_pos.mpr Fp).ne'] <;>ring
  apply K.congr_of_eventuallyEq
  filter_upwards [F] with w hw
  exact (actual_radial_momentum (yh:=yh) (p:=p) hw).deriv

theorem inertia_positive{μ y p:ℝ}(yp:0<y)(Fp:0<lapse μ y):0 < inertia μ y p:=by
  unfold inertia internalMass
  positivity

theorem actual_radial_oscillator_positive{μ y yh p:ℝ}(yp:0<y)(Fp:0<lapse μ y)
    (C:0<deriv (deriv (fun u=>energyStatic μ u yh p)) y):
    0<deriv (deriv (fun u=>energyStatic μ u yh p)) y/
      deriv (fun w=>deriv (fun v=>reducedLag μ y yh v p) w) 0:=by
  rw [(actual_inertia yp Fp (yh:=yh) (p:=p)).deriv]
  exact div_pos C (inertia_positive yp Fp)

#print axioms actual_radial_momentum
#print axioms actual_inertia
#print axioms actual_radial_oscillator_positive
end AdS5CFT4.Moduli.ThermalDualGiant
