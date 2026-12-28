import AdS5CFT4.Gauge.STURCurrentModeBoundary
/-! Literal original areal-radius complexified Maxwell/Einstein
momentum constraint rows, and actual radial change y=h/r.
This connects the positivity theorem to the physical three-source
linearized equations rather than treating the auxiliary oscillator
as a definition of the perturbations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUIncoherent
open scoped BigOperators ComplexConjugate Topology

def inducedMass (Q:Charge)(M r:ℝ)(v:CVec)(i:Fin 3):ℂ:=
  (STUIncoherent.density Q M r i:ℂ)*(∑j:Fin 3,(coefficient Q M r j:ℂ)*v j)

theorem actual_induced_mass {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)
    (v:CVec)(i:Fin 3):
    inducedMass Q M r v i=(4*M*r/P Q r:ℂ)*(sqrt (Q i):ℂ)*overlapC Q v:=by
  unfold inducedMass
  rw [(physical_coefficients mp rp qp i).1]
  have E(j:Fin 3): (coefficient Q M r j:ℂ)=(2*r*sqrt M/P Q r:ℂ)*(sqrt (Q j):ℂ):=by
    rw [(physical_coefficients mp rp qp j).2.1]
    push_cast;ring
  simp_rw [E]
  rw [show (∑j:Fin 3,(2*r*sqrt M/P Q r:ℂ)*(sqrt (Q j):ℂ)*v j)=
      (2*r*sqrt M/P Q r:ℂ)*overlapC Q v by unfold overlapC;norm_num [Fin.sum_univ_three];ring]
  have H:((sqrt M:ℝ):ℂ)^2=(M:ℂ):=by exact_mod_cast sq_sqrt mp.le
  push_cast
  calc
    _=4*((sqrt M:ℝ):ℂ)^2*(r:ℂ)/(P Q r:ℂ)*(sqrt (Q i):ℂ)*overlapC Q v:=by ring
    _=_:=by rw [H]

def arealMomentum (Q:Charge)(h:ℝ)(s:ℂ)(A DA:ℝ→CVec)(r:ℝ)(i:Fin 3):ℂ:=
  (kinetic Q (horizonM Q h) r i:ℂ)*DA r i+s*(STUIncoherent.alpha Q r i:ℂ)*A r i

structure ArealEF(Q:Charge)(h:ℝ)(s:ℂ) where
  A:ℝ→CVec
  DA:ℝ→CVec
  aJet:∀r>h,∀i,HasDerivAt (fun z=>A z i) (DA r i) r
  pJet:∀r>h,∀i,HasDerivAt (fun z=>arealMomentum Q h s A DA z i)
    (inducedMass Q (horizonM Q h) r (A r) i-s*(STUIncoherent.alpha Q r i:ℂ)*DA r i) r

theorem radial_jet (h:ℝ){y:ℝ}(yn:y≠0):
    HasDerivAt (fun z=>h/z) (-h/y^2) y:=by
  apply ((hasDerivAt_const y h).div (hasDerivAt_id' y) yn).congr_deriv
  simp

theorem exterior_areal {h y:ℝ}(hp:0<h)(hy:y∈exterior):h<h/y:=
  (lt_div_iff₀ hy.1).mpr (by nlinarith [mul_lt_mul_of_pos_left hy.2 hp])

def compactField {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)(y:ℝ)(i:Fin 3):ℂ:=m.A (h/y) i
def compactDeriv {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)(y:ℝ)(i:Fin 3):ℂ:=
  (-h/y^2:ℝ)*m.DA (h/y) i

theorem compact_field_jet {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)
    (hp:0<h){y:ℝ}(hy:y∈exterior)(i:Fin 3):
    HasDerivAt (fun z=>compactField m z i) (compactDeriv m y i) y:=by
  have A:=m.aJet (h/y) (exterior_areal hp hy) i
  unfold compactField compactDeriv
  simpa [Function.comp_def,Complex.real_smul] using A.scomp y (radial_jet h hy.1.ne')

theorem actual_compact_momentum {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)
    (hp:0<h)(qp:∀i,0≤Q i){y:ℝ}(hy:y∈exterior)(i:Fin 3):
    efMomentum Q h s (compactField m) (compactDeriv m) y i=
      -arealMomentum Q h s m.A m.DA (h/y) i:=by
  unfold efMomentum compactField compactDeriv arealMomentum
  rw [←actual_alpha hp hy.1 qp i,←actual_kinetic hp hy.1 qp i]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr hy.1.ne'] <;>ring

theorem compact_mass {Q:Charge}{h:ℝ}{y:ℝ}(hp:0<h)(yp:0<y)(qp:∀i,0≤Q i)
    (u:CVec)(i:Fin 3):
    ((h/y^2:ℝ):ℂ)*inducedMass Q (horizonM Q h) (h/y) u i=
      (mass Q h y:ℂ)*(sqrt (Q i):ℂ)*overlapC Q u:=by
  rw [actual_induced_mass (horizonM_pos hp qp) (div_pos hp yp) qp]
  have E:P Q (h/y)=(h/y)^6*STUTensor.g Q h y:=by
    unfold P B STUTensor.g STUTensor.a
    field_simp [hp.ne',yp.ne'] <;>ring
  rw [E]
  unfold mass
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr yp.ne',
    Complex.ofReal_ne_zero.mpr (STUTensor.g_pos qp h y).ne'] <;>ring

def compactEF {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)
    (hp:0<h)(qp:∀i,0≤Q i):EFMode Q h s where
  a:=compactField m
  da:=compactDeriv m
  aj:=fun y hy i=>compact_field_jet m hp hy i
  pj:=by
    intro y hy i
    have J:=((m.pJet (h/y) (exterior_areal hp hy) i).scomp y (radial_jet h hy.1.ne')).neg
    have R:HasDerivAt (fun z=>-arealMomentum Q h s m.A m.DA (h/z) i)
        (((h/y^2:ℝ):ℂ)*(inducedMass Q (horizonM Q h) (h/y) (m.A (h/y)) i-
          s*(STUIncoherent.alpha Q (h/y) i:ℂ)*m.DA (h/y) i)) y:=by
      apply J.congr_deriv
      simp [Complex.real_smul]
      push_cast;ring
    rw [mul_sub,compact_mass hp hy.1 qp] at R
    have E:=R.congr_of_eventuallyEq (show (fun z=>efMomentum Q h s (compactField m) (compactDeriv m) z i)=ᶠ[𝓝 y]
          fun z=>-arealMomentum Q h s m.A m.DA (h/z) i from by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        exact actual_compact_momentum m hp qp hz i)
    apply E.congr_deriv
    unfold compactField compactDeriv
    rw [←actual_alpha hp hy.1 qp i]
    push_cast
    ring

#print axioms actual_induced_mass
#print axioms actual_compact_momentum
#print axioms compactEF
end AdS5CFT4.Gauge.STURCurrentMode
