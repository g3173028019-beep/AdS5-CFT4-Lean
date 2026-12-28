import AdS5CFT4.Gauge.STURCurrentModeStability
import AdS5CFT4.Gauge.STURCurrentModeClock
/-! Literal EF ingoing to Killing-time canonical change of the
coupled system. The same physical tortoise multiplies all three
current fields. Its derivative is fixed by the original compact
metric, so induced mass mixing survives unchanged. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set Finset AdS5CFT4.Moduli.STU
open scoped BigOperators ComplexConjugate Topology

def multiplier (Q:Charge)(h:ℝ)(s:ℂ)(y:ℝ):ℂ:=Complex.exp (-s*(T Q h y:ℂ))

theorem multiplier_jet {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(hy:y∈exterior):
    HasDerivAt (multiplier Q h s) (-s/(black Q h y:ℂ)*multiplier Q h s y) y:=by
  unfold multiplier
  apply (((T_jet hp qp temp ⟨hy.1.le,hy.2⟩).ofReal_comp.const_mul (-s)).cexp).congr_deriv
  push_cast
  ring

theorem multiplier_nonzero (Q:Charge)(h:ℝ)(s:ℂ)(y:ℝ):multiplier Q h s y≠0:=
  Complex.exp_ne_zero _

theorem multiplier_decay {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(sp:0<s.re):
    Tendsto (multiplier Q h s) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have K0:=Real.tendsto_exp_atBot.comp ((T_horizon hp qp temp).const_mul_atTop_of_neg (neg_lt_zero.mpr sp))
  apply K0.congr
  intro y
  simp [multiplier,Complex.norm_exp,Complex.mul_re]

theorem multiplier_uv {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):
    Tendsto (multiplier Q h s) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have D:ContinuousAt (T Q h) 0:=(T_jet hp qp temp (y:=0) ⟨le_rfl,zero_lt_one⟩).continuousAt
  have F:ContinuousAt (multiplier Q h s) 0:=by unfold multiplier;fun_prop
  simpa [multiplier,T0] using F.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

def efMomentum (Q:Charge)(h:ℝ)(s:ℂ)(a da:ℝ→CVec)(y:ℝ)(i:Fin 3):ℂ:=
  (K Q h y i:ℂ)*da y i-s*(α Q h y i:ℂ)*a y i

structure EFMode(Q:Charge)(h:ℝ)(s:ℂ) where
  a:ℝ→CVec
  da:ℝ→CVec
  aj:∀y∈exterior,∀i,HasDerivAt (fun z=>a z i) (da y i) y
  pj:∀y∈exterior,∀i,HasDerivAt (fun z=>efMomentum Q h s a da z i)
    (s*(α Q h y i:ℂ)*da y i+(mass Q h y:ℂ)*(sqrt (Q i):ℂ)*overlapC Q (a y)) y

theorem overlap_phase (Q:Charge)(z:ℂ)(a:CVec):
    overlapC Q (fun i=>z*a i)=z*overlapC Q a:=by
  unfold overlapC;norm_num [Fin.sum_univ_three];ring

def canonical {Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    Canonical Q h s where
  U:=fun y i=>multiplier Q h s y*m.a y i
  J:=fun y i=>multiplier Q h s y*efMomentum Q h s m.a m.da y i
  uJet:=by
    intro y hy i
    have p:=physical_positive hp qp temp hy i
    have b:=black_positive hp qp temp ⟨hy.1.le,hy.2⟩
    have A:α Q h y i≠0:=fun hA=>p.1.ne' (by unfold K;rw [hA,zero_mul])
    apply ((multiplier_jet hp qp temp s hy).mul (m.aj y hy i)).congr_deriv
    unfold efMomentum K
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr A,Complex.ofReal_ne_zero.mpr b.ne'] <;>ring
  jJet:=by
    intro y hy i
    have b:=black_positive hp qp temp ⟨hy.1.le,hy.2⟩
    apply ((multiplier_jet hp qp temp s hy).mul (m.pj y hy i)).congr_deriv
    rw [overlap_phase]
    unfold efMomentum K W
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr b.ne'] <;>ring

#print axioms multiplier_decay
#print axioms canonical
end AdS5CFT4.Gauge.STURCurrentMode
