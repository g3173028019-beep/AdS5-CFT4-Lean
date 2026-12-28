import AdS5CFT4.Gauge.StripTomographyTiltResponse
import AdS5CFT4.Gauge.StripTomographyLocal
/-! Equal-time area slope identifies Z and width reconstructs H.
The first time-tilt derivative, with fixed turning label, supplies
the second Abel transform for H/F. The cyclic P is even and
stationary at zero tilt, which is the same first-order momentum
label. Boundary HJ input identifies P and E with (4G/L³)
times ∂_width S and −∂_time S. No full covariant HRT inversion,
general shift, extremal-branch existence or global minima claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real MeasureTheory Set Filter
open scoped Topology

theorem actual_time_separation {H F:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)(fp:0<F Z)(e:ℝ):
    2*(∫z in Ioo 0 Z,radialT z (H z) (F z) (turnP F Z e) e)=timeSep H F Z e:=by
  unfold timeSep
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  unfold radialT tiltKernel
  dsimp only
  rw [turn_branch_denom Zp fp]
  ring

theorem actual_time_tilt_abel {H F:ℝ→ℝ}{Z M B:ℝ}(Zp:0<Z)(Mp:0≤M)(Bp:0≤B)
    (HM:Measurable H)(FM:Measurable F)
    (HP:∀z∈Ioo 0 Z,0≤H z)(FP:∀z∈Ioo 0 Z,0<F z)
    (bounded:∀z∈Ioo 0 Z,H z/F z≤B)
    (recip:∀z∈Ioo 0 Z,|1/F z-1/F Z|≤M*(Z-z)):
    HasDerivAt (timeSep H F Z) (Z^3*length (fun z=>H z/F z) Z) 0:=by
  rw [←actual_tilt_width_relation H F Zp]
  exact actual_tilt_derivative Zp Mp Bp HM FM HP FP bounded recip

theorem actual_lapse_unique {H F K J:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)
    (HC:Continuous H)(HP:∀z,0<H z)(KC:Continuous K)(KP:∀z,0<K z)
    (FC:Continuous F)(FP:∀z,0<F z)(JC:Continuous J)(JP:∀z,0<J z)
    (equalTime:∀z∈Ioo 0 Z,length H z=length K z)
    (tilt:∀z∈Ioo 0 Z,∃s:ℝ,HasDerivAt (timeSep H F z) s 0 ∧
      HasDerivAt (timeSep K J z) s 0 ∧
      HasDerivAt (timeSep H F z) (z^3*length (fun u=>H u/F u) z) 0 ∧
      HasDerivAt (timeSep K J z) (z^3*length (fun u=>K u/J u) z) 0):
    ∀z∈Ioo 0 Z,H z=K z ∧ F z=J z:=by
  have A:=actual_local_unique_geometry Zp HC (fun x=>(HP x).le) KC (fun x=>(KP x).le) equalTime
  have B:∀z∈Ioo 0 Z,length (fun u=>H u/F u) z=length (fun u=>K u/J u) z:=by
    intro z hz
    obtain ⟨s,S,T,U,V⟩:=tilt z hz
    have E: z^3*length (fun u=>H u/F u) z=z^3*length (fun u=>K u/J u) z:=
      (U.unique S).trans (T.unique V)
    exact mul_left_cancel₀ (pow_ne_zero 3 hz.1.ne') E
  have C:=actual_local_unique_geometry Zp (HC.div FC (fun x=>(FP x).ne'))
    (fun x=>div_nonneg (HP x).le (FP x).le) (KC.div JC (fun x=>(JP x).ne'))
    (fun x=>div_nonneg (KP x).le (JP x).le) B
  intro z hz
  refine ⟨A z hz,?_⟩
  have E:=C z hz
  change H z/F z=K z/J z at E
  rw [A z hz] at E
  field_simp [(FP z).ne',(JP z).ne'] at E
  have V:K z*(F z-J z)=0:=by linear_combination -E
  have W:= (mul_eq_zero.mp V).resolve_left (KP z).ne'
  exact sub_eq_zero.mp W

theorem actual_continuous_tilt_abel {H F:ℝ→ℝ}{Z M:ℝ}(Zp:0<Z)(Mp:0≤M)
    (HC:Continuous H)(HP:∀z,0<H z)(FC:Continuous F)(FP:∀z,0<F z)
    (recip:∀z∈Ioo 0 Z,|1/F z-1/F Z|≤M*(Z-z)):
    HasDerivAt (timeSep H F Z) (Z^3*length (fun z=>H z/F z) Z) 0:=by
  obtain ⟨B,HB⟩:=isCompact_Icc.bddAbove_image
    (f:=fun z=>H z/F z) (K:=Icc 0 Z)
    (HC.div FC (fun x=>(FP x).ne')).continuousOn
  exact actual_time_tilt_abel Zp Mp (le_max_right B 0) HC.measurable FC.measurable
    (fun z _=>(HP z).le) (fun z _=>FP z)
    (fun z hz=>(HB ⟨z,⟨hz.1.le,hz.2.le⟩,rfl⟩).trans (le_max_left B 0)) recip

theorem lapse_unique_from_measured_tilt {H F K J:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)
    (HC:Continuous H)(HP:∀z,0<H z)(KC:Continuous K)(KP:∀z,0<K z)
    (FC:Continuous F)(FP:∀z,0<F z)(JC:Continuous J)(JP:∀z,0<J z)
    (equalTime:∀z∈Ioo 0 Z,length H z=length K z)
    (recipF:∀r∈Ioo 0 Z,∃M:ℝ,0≤M∧∀z∈Ioo 0 r,|1/F z-1/F r|≤M*(r-z))
    (recipJ:∀r∈Ioo 0 Z,∃M:ℝ,0≤M∧∀z∈Ioo 0 r,|1/J z-1/J r|≤M*(r-z))
    (tilt:∀z∈Ioo 0 Z,∃s:ℝ,HasDerivAt (timeSep H F z) s 0∧
      HasDerivAt (timeSep K J z) s 0):
    ∀z∈Ioo 0 Z,H z=K z∧F z=J z:=by
  apply actual_lapse_unique Zp HC HP KC KP FC FP JC JP equalTime
  intro z hz
  obtain ⟨s,S,T⟩:=tilt z hz
  obtain ⟨M,Mp,MF⟩:=recipF z hz
  obtain ⟨U,Up,UJ⟩:=recipJ z hz
  exact ⟨s,S,T,actual_continuous_tilt_abel hz.1 Mp HC HP FC FP MF,
    actual_continuous_tilt_abel hz.1 Up KC KP JC JP UJ⟩

theorem physical_turn_label {L G FZ Z:ℝ}(lp:0<L)(gp:0<G)(Zp:0<Z)(fp:0<FZ):
    L^3/(4*G)*turnP (fun _=>FZ) Z 0=L^3/(4*G*Z^3):=by
  unfold turnP
  simp only [zero_pow (by norm_num:2≠0),zero_div,add_zero]
  rw [sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,
    show sqrt (Z^6)=Z^3 by rw [show Z^6=(Z^3)^2 by ring,sqrt_sq (by positivity)]]
  ring

theorem physical_boundary_hj_momenta {L G P E sx st:ℝ}(lp:0<L)(gp:0<G)
    (sp:sx=L^3/(4*G)*P)(se:st=-(L^3/(4*G)*E)):
    P=4*G/L^3*sx ∧ E=-(4*G/L^3*st):=by
  rw [sp,se]
  constructor <;> field_simp [lp.ne',gp.ne']

#print axioms actual_time_separation
#print axioms actual_time_tilt_abel
#print axioms actual_lapse_unique
#print axioms lapse_unique_from_measured_tilt
#print axioms physical_turn_label
#print axioms physical_boundary_hj_momenta
end AdS5CFT4.Gauge.StripTomography
