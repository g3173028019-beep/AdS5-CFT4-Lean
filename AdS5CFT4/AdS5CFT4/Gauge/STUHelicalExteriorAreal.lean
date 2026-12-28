import AdS5CFT4.Gauge.STUHelicalExteriorMode
/-! Actual original areal static-time radial canonical equations
of the dualized four-field action. The change u=h/r reverses
radial momentum and multiplies potential density by |dr/du|.
No assertion of a mode based solely on the compact ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
structure ArealMode(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(k:ℝ)(s:ℂ) where
  a : ℝ→Four
  J : ℝ→Four
  aj : ∀u∈ex,∀i,HasDerivAt (fun r=>a r i)
    ((arealK (profile Q h hp qp temp u) i:ℂ)⁻¹*J (h/u) i) (h/u)
  jj : ∀u∈ex,∀i,HasDerivAt (fun r=>J r i)
    ((arealW (profile Q h hp qp temp u) i:ℝ)*s^2*a (h/u) i+
      force (profile Q h hp qp temp u) k (a (h/u)) i) (h/u)
theorem areal_coord_jet(h:ℝ){u:ℝ}(hu:0<u):
    HasDerivAt (fun v:ℝ=>h/v) (-jac h u) u:=by
  apply ((hasDerivAt_const u h).div (hasDerivAt_id' u) hu.ne').congr_deriv
  simp [jac,neg_div]
def arealCanonical(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){k:ℝ}{s:ℂ}
    (M:ArealMode Q h hp qp temp k s):Canonical (physicalCoeff Q h hp qp temp) k s where
  U:=fun u i=>M.a (h/u) i
  J:=fun u i=> -M.J (h/u) i
  uj:=by
    intro u hu i
    have A:=(compact_actual Q h hp qp temp hu i).1
    rw [←profile_actual Q h hp qp temp hu] at A
    have J:HasDerivAt (fun t=>M.a (h/t) i) ((-jac h u:ℝ)*((arealK (profile Q h hp qp temp u) i:ℂ)⁻¹*M.J (h/u) i)) u:=by
      simpa [Function.comp_def,Complex.real_smul] using (M.aj u hu i).scomp u (areal_coord_jet h hu.1)
    apply J.congr_deriv
    change _=((compactK Q h u i:ℝ):ℂ)⁻¹*(-M.J (h/u) i)
    rw [A]
    have N:(jac h u:ℂ)≠0:=ofReal_ne_zero.mpr (div_pos hp (sq_pos_of_pos hu.1)).ne'
    push_cast
    have PA:0<arealK (profile Q h hp qp temp u) i:=by
      have J:0<jac h u:=div_pos hp (sq_pos_of_pos hu.1)
      have K:0<compactK Q h u i:=(physicalCoeff Q h hp qp temp).Kpos u hu i
      change 0<compactK Q h u i at K
      rw [A] at K
      exact (div_pos_iff_of_pos_right J).mp K
    field_simp [N,ofReal_ne_zero.mpr PA.ne'] <;>ring
  jj:=by
    intro u hu i
    have A:=(compact_actual Q h hp qp temp hu i).2
    rw [←profile_actual Q h hp qp temp hu] at A
    have J:HasDerivAt (fun t=> -M.J (h/t) i) ((jac h u:ℝ)*((arealW (profile Q h hp qp temp u) i:ℝ)*s^2*M.a (h/u) i+force (profile Q h hp qp temp u) k (M.a (h/u)) i)) u:=by
      have E:=((M.jj u hu i).scomp u (areal_coord_jet h hu.1)).neg
      apply E.congr_deriv
      simp only [Complex.real_smul,ofReal_neg]
      ring
    apply J.congr_deriv
    change _=(compactW Q h u i:ℝ)*s^2*M.a (h/u) i+(jac h u:ℝ)*force (profile Q h hp qp temp u) k (M.a (h/u)) i
    rw [A];push_cast;ring
def reversePhase(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ):ℂ:=
  STURCurrentMode.multiplier Q h (-s) u
theorem phases(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ):
    STURCurrentMode.multiplier Q h s u*reversePhase Q h s u=1:=by
  unfold reversePhase STURCurrentMode.multiplier
  rw [←Complex.exp_add,show -s*(STURCurrentMode.T Q h u:ℂ)+ -(-s)*(STURCurrentMode.T Q h u:ℂ)=0 by ring,
    Complex.exp_zero]
theorem reverse_jet(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ){u:ℝ}(hu:u∈ex):
    HasDerivAt (reversePhase Q h s) (s/(black Q h u:ℂ)*reversePhase Q h s u) u:=by
  unfold reversePhase black
  simpa only [neg_neg] using STURCurrentMode.multiplier_jet hp qp temp (-s) hu
def reverseEF(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){k:ℝ}{s:ℂ}
    (M:Canonical (physicalCoeff Q h hp qp temp) k s):EFMode Q h hp qp temp k s where
  a:=fun u i=>reversePhase Q h s u*M.U u i
  da:=fun u i=>reversePhase Q h s u*((compactK Q h u i:ℂ)⁻¹*M.J u i+s/(black Q h u:ℂ)*M.U u i)
  aj:=by
    intro u hu i
    apply ((reverse_jet Q h hp qp temp s hu).fun_mul (M.uj u hu i)).congr_deriv
    change _=reversePhase Q h s u*((compactK Q h u i:ℂ)⁻¹*M.J u i+s/(black Q h u:ℂ)*M.U u i)
    change s/(black Q h u:ℂ)*reversePhase Q h s u*M.U u i+reversePhase Q h s u*((compactK Q h u i:ℂ)⁻¹*M.J u i)=_
    ring
  pj:=by
    intro u hu i
    have N:(black Q h u:ℂ)≠0:=ofReal_ne_zero.mpr
      (STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩).ne'
    have A:(alpha Q h u i:ℂ)≠0:=ofReal_ne_zero.mpr (alpha_pos Q h hp qp hu i).ne'
    have X:∀v∈ex,efMom Q h s (fun u i=>reversePhase Q h s u*M.U u i)
          (fun u i=>reversePhase Q h s u*((compactK Q h u i:ℂ)⁻¹*M.J u i+s/(black Q h u:ℂ)*M.U u i)) v i
        = reversePhase Q h s v*M.J v i:=by
      intro v hv
      have H:(black Q h v:ℂ)≠0:=ofReal_ne_zero.mpr
        (STURCurrentMode.black_positive hp qp temp ⟨hv.1.le,hv.2⟩).ne'
      have L:(alpha Q h v i:ℂ)≠0:=ofReal_ne_zero.mpr (alpha_pos Q h hp qp hv i).ne'
      unfold efMom compactK
      push_cast
      field_simp [H,L];ring
    apply (((reverse_jet Q h hp qp temp s hu).fun_mul (M.jj u hu i)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact X v hv
    · change _=s*(alpha Q h u i:ℝ)*(reversePhase Q h s u*
        ((compactK Q h u i:ℂ)⁻¹*M.J u i+s/(black Q h u:ℂ)*M.U u i))+
        (jac h u:ℝ)*force (profile Q h hp qp temp u) k (fun j=>reversePhase Q h s u*M.U u j) i
      rw [force_phase]
      change s/(black Q h u:ℂ)*reversePhase Q h s u*M.J u i+
        reversePhase Q h s u*((compactW Q h u i:ℝ)*s^2*M.U u i+
        (jac h u:ℝ)*force (profile Q h hp qp temp u) k (M.U u) i)=_
      unfold compactW compactK
      push_cast
      field_simp [N,A];ring
theorem no_growth_areal{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}
    (M:ArealMode Q h hp qp temp k s)(hk:k≠0)(high:PhysicalHigh Q h k)(hs:0<s.re)
    (U:UV (reverseEF Q h hp qp temp (arealCanonical Q h hp qp temp M)))
    (I:IR (reverseEF Q h hp qp temp (arealCanonical Q h hp qp temp M))):
    ∀u∈ex,∀i,M.a (h/u) i=0:=by
  have E:=no_growth_physical (reverseEF Q h hp qp temp (arealCanonical Q h hp qp temp M)) hk high hs U I
  intro u hu i
  have F:reversePhase Q h s u*M.a (h/u) i=0:=E u hu i
  exact (mul_eq_zero.mp F).resolve_left (STURCurrentMode.multiplier_nonzero Q h (-s) u)
#print axioms arealCanonical
#print axioms reverseEF
#print axioms no_growth_areal
end AdS5CFT4.Gauge.STUHelicalExterior
