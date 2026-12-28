import AdS5CFT4.Gauge.STURCurrentIRReadout
import AdS5CFT4.Gauge.STURCurrentIRScaling
/-! Lift each exact normalized AdS2 eigenwave back into the
original three physical vector components of the limiting STU
radial wave equation. Kinetic normalization sqrt(p2_i), physical
timeScale and rank-one cross-coupling all come from the independently
measured limiting coefficients, not a guessed IR scalar mass. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Complex Filter Set Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUIncoherent (Vec)
open scoped BigOperators ComplexConjugate Topology

def ell (b:Bool):ℝ:=if b then 2 else 0
def shape (b:Bool)(s:ℂ)(x:ℝ):ℂ:=if b then F2 s x else F0 s x
def dshape (b:Bool)(s:ℂ)(x:ℝ):ℂ:=if b then D2 s x else D0 s x

theorem actual_shape_jet (b:Bool)(s:ℂ){x:ℝ}(xp:0<x):
    HasDerivAt (shape b s) (dshape b s x) x:=by
  cases b <;> simp [shape,dshape,F0_jet,F2_jet s xp]

theorem actual_shape_equation (b:Bool)(s:ℂ){x:ℝ}(xp:0<x):
    HasDerivAt (dshape b s) ((s^2+(ell b:ℂ)/(x:ℂ)^2)*shape b s x) x:=by
  have D:HasDerivAt (deriv (shape b s)) ((s^2+(ell b:ℂ)/(x:ℂ)^2)*shape b s x) x:=by
    cases b
    · simpa [shape,ell] using F0_equation s x
    · simpa [shape,ell] using F2_equation s xp
  apply D.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds xp] with z hz
  exact (actual_shape_jet b s hz).deriv.symm

def field (b:Bool)(Q:Charge)(h:ℝ)(s:ℂ)(a:Vec)(r:ℝ)(i:Fin 3):ℂ:=
  (a i/sqrt (p2 Q h i):ℝ)*shape b s r⁻¹
def fieldD (b:Bool)(Q:Charge)(h:ℝ)(s:ℂ)(a:Vec)(r:ℝ)(i:Fin 3):ℂ:=
  -(a i/sqrt (p2 Q h i):ℝ)/(r:ℂ)^2*dshape b s r⁻¹

theorem actual_field_jet (b:Bool)(Q:Charge)(h:ℝ)(s:ℂ)(a:Vec){r:ℝ}(rp:0<r)(i:Fin 3):
    HasDerivAt (fun t=>field b Q h s a t i) (fieldD b Q h s a r i) r:=by
  have D:=((actual_shape_jet b s (inv_pos.mpr rp)).scomp r (hasDerivAt_inv rp.ne')).const_mul
    ((a i/sqrt (p2 Q h i):ℝ):ℂ)
  apply D.congr_deriv
  unfold fieldD
  simp [Complex.real_smul]
  ring

theorem momentum_identity {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (b:Bool)(s:ℂ)(a:Vec){r:ℝ}(rp:0<r)(i:Fin 3):
    (p2 Q h i:ℂ)*(r:ℂ)^2*fieldD b Q h s a r i=
      -((sqrt (p2 Q h i)*a i:ℝ):ℂ)*dshape b s r⁻¹:=by
  have N:0<sqrt (p2 Q h i):=sqrt_pos.mpr (p2_positive hp qp i)
  have E:((sqrt (p2 Q h i):ℝ):ℂ)^2=(p2 Q h i:ℂ):=by exact_mod_cast sq_sqrt (p2_positive hp qp i).le
  unfold fieldD
  push_cast
  rw [←E]
  field_simp [Complex.ofReal_ne_zero.mpr N.ne',Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring

def originalMass (Q:Charge)(h:ℝ)(U:Fin 3→ℂ)(i:Fin 3):ℂ:=
  (m0 Q h:ℂ)*(sqrt (Q i):ℂ)*(∑j:Fin 3,(sqrt (Q j):ℂ)*U j)

theorem eigen_mass_action {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (b:Bool)(a:Vec)(E:action Q h a=ell b • a)(s:ℂ)(r:ℝ)(i:Fin 3):
    originalMass Q h (field b Q h s a r) i=
       ((sqrt (p2 Q h i)*ell b*a i:ℝ):ℂ)*shape b s r⁻¹:=by
  have H:=congrArg (fun x:Vec=>x i) E
  change m0 Q h*v Q h i*dotV Q h a=ell b*a i at H
  have N:0<sqrt (p2 Q h i):=sqrt_pos.mpr (p2_positive hp qp i)
  have J:(∑j:Fin 3,(sqrt (Q j):ℂ)*field b Q h s a r j)=
      (dotV Q h a:ℂ)*shape b s r⁻¹:=by
    unfold field dotV v
    norm_num [Fin.sum_univ_three]
    push_cast;ring
  unfold originalMass
  rw [J]
  have C:((m0 Q h*v Q h i*dotV Q h a:ℝ):ℂ)=((ell b*a i:ℝ):ℂ):=congrArg Complex.ofReal H
  unfold v at C
  push_cast at C ⊢
  linear_combination (norm := field_simp [Complex.ofReal_ne_zero.mpr N.ne'] <;>ring)
    ((sqrt (p2 Q h i):ℂ)*shape b s r⁻¹)*C

/-- Actual original near-throat radial Maxwell equation with all
three independent source directions mixed by the metric constraint.
The outer response need not equal this selected local IR solution. -/
theorem actual_original_throat_wave {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (b:Bool)(a:Vec)(E:action Q h a=ell b • a)(s:ℂ){r:ℝ}(rp:0<r)(i:Fin 3):
    HasDerivAt (fun ρ=>(p2 Q h i:ℂ)*(ρ:ℂ)^2*fieldD b Q h s a ρ i)
      ((p2 Q h i:ℂ)*s^2/(r:ℂ)^2*field b Q h s a r i+
        originalMass Q h (field b Q h s a r) i) r:=by
  have H:=((actual_shape_equation b s (inv_pos.mpr rp)).scomp r (hasDerivAt_inv rp.ne')).const_mul
    (-((sqrt (p2 Q h i)*a i:ℝ):ℂ))
  have J:=H.congr_of_eventuallyEq (show
    (fun ρ=>(p2 Q h i:ℂ)*(ρ:ℂ)^2*fieldD b Q h s a ρ i)=ᶠ[𝓝 r]
      fun ρ=> -((sqrt (p2 Q h i)*a i:ℝ):ℂ)*dshape b s ρ⁻¹ from by
    filter_upwards [eventually_gt_nhds rp] with t ht
    exact momentum_identity hp qp b s a ht i)
  apply J.congr_deriv
  rw [eigen_mass_action hp qp b a E]
  unfold field
  simp [Complex.real_smul]
  push_cast
  have N:0<sqrt (p2 Q h i):=sqrt_pos.mpr (p2_positive hp qp i)
  have E2:((sqrt (p2 Q h i):ℝ):ℂ)^2=(p2 Q h i:ℂ):=by exact_mod_cast sq_sqrt (p2_positive hp qp i).le
  rw [←E2]
  field_simp [Complex.ofReal_ne_zero.mpr N.ne',Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring

#print axioms actual_field_jet
#print axioms eigen_mass_action
#print axioms actual_original_throat_wave
end AdS5CFT4.Gauge.STURCurrentIR
