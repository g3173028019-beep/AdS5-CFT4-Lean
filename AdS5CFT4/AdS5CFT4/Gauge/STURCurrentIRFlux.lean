import AdS5CFT4.Gauge.STURCurrentIRField
/-! Actual inward conserved flux for an arbitrary unit-normalized
canonical eigenvector in either extremal IR branch. It is the
physical summed original vector momentum, with orientation r
increasing outwards. Full finite-density UV-to-throat transfer
matrices remain a separate matching problem. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Complex Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUIncoherent (Vec)
open scoped BigOperators ComplexConjugate

def lipFlux (b:Bool)(Q:Charge)(h ω:ℝ)(a:Vec)(r:ℝ)(i:Fin 3):ℝ:=
  let s:ℂ:= -I*(ω:ℂ)
  (conj (field b Q h s a r i)*((p2 Q h i:ℂ)*(r:ℂ)^2*fieldD b Q h s a r i)).im

theorem actual_leg_flux {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (b:Bool)(ω:ℝ)(a:Vec){r:ℝ}(rp:0<r)(i:Fin 3):
    lipFlux b Q h ω a r i= -(a i)^2*(if b then ω^3 else ω):=by
  let s:ℂ:= -I*(ω:ℂ)
  unfold lipFlux
  dsimp only
  change (conj (field b Q h s a r i)*((p2 Q h i:ℂ)*(r:ℂ)^2*fieldD b Q h s a r i)).im=_
  rw [momentum_identity hp qp b s a rp i]
  unfold field
  have N:0<sqrt (p2 Q h i):=sqrt_pos.mpr (p2_positive hp qp i)
  have E:conj (((a i/sqrt (p2 Q h i):ℝ):ℂ)*shape b s r⁻¹)*
      (-((sqrt (p2 Q h i)*a i:ℝ):ℂ)*dshape b s r⁻¹)=
        -((a i)^2:ℝ)*(conj (shape b s r⁻¹)*dshape b s r⁻¹):=by
    rw [map_mul,Complex.conj_ofReal]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr N.ne'] <;>ring
  rw [E]
  simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]
  cases b
  · simpa [shape,dshape,s] using congrArg (fun z:ℝ=> -(a i)^2*z) (actual_massless_flux ω r⁻¹)
  · simpa [shape,dshape,s] using congrArg (fun z:ℝ=> -(a i)^2*z) (actual_massive_flux ω r⁻¹)

theorem unit_source_flux {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (b:Bool)(ω:ℝ)(a:Vec)(unit:∑i:Fin 3,(a i)^2=1){r:ℝ}(rp:0<r):
    (∑i:Fin 3,lipFlux b Q h ω a r i)= -(if b then ω^3 else ω):=by
  simp_rw [actual_leg_flux hp qp b ω a rp]
  rw [←Finset.sum_mul,Finset.sum_neg_distrib,unit,neg_one_mul]

/-- Physical IR Kubo frequency weights of the unit throat source:
actual inward flux /ω, before additional outer matching factors. -/
theorem actual_IR_conductivity_weight {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (b:Bool){ω:ℝ}(wp:0<ω)(a:Vec)(unit:∑i:Fin 3,(a i)^2=1){r:ℝ}(rp:0<r):
    -(∑i:Fin 3,lipFlux b Q h ω a r i)/ω=if b then ω^2 else 1:=by
  rw [unit_source_flux hp qp b ω a unit rp,neg_neg]
  cases b <;>simp <;>field_simp [wp.ne'] <;>ring

#print axioms unit_source_flux
#print axioms actual_IR_conductivity_weight
end AdS5CFT4.Gauge.STURCurrentIR
