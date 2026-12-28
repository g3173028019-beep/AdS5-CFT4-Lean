import AdS5CFT4.Gauge.DilatinoPoleLocal
/-! From local ordinary radial solutions to actual original complex
Fourier spinors. The readout uses the independently reduced
IIB light mL=3/2 and the standard temperature from the true
black-D3 horizon. No UV source/response pole lines are asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoPole
open Complex Matrix Set AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Moduli.Black (lapse lapseD)
def phase(ω k:ℂ)(v x:ℝ):ℂ:=Complex.exp (-I*ω*(v:ℂ)+I*k*(x:ℂ))
def field(L:ℝ)(ω k e:ℂ)(p q:ℝ→ℂ)(r v x:ℝ):Spin→ℂ:=
    (phase ω k v x) • ((amp L r:ℂ) • polar e (p r) (q r))
theorem actual_phase_jets(ω k:ℂ)(v x:ℝ):
    HasDerivAt (fun v=>phase ω k v x) ((-I*ω)*phase ω k v x) v ∧
    HasDerivAt (phase ω k v) (I*k*phase ω k v x) x:=by
  constructor
  · unfold phase
    apply ((((hasDerivAt_id' v).ofReal_comp.const_mul (-I*ω)).add_const (I*k*(x:ℂ))).cexp).congr_deriv
    simp;ring
  · unfold phase
    apply ((((hasDerivAt_id' x).ofReal_comp.const_mul (I*k)).const_add (-I*ω*(v:ℂ))).cexp).congr_deriv
    simp;ring
theorem actual_radial_jet {L r:ℝ}(hl:0<L)(hr:0<r)(ω k e:ℂ)(p q:ℝ→ℂ)
    {dp dq:ℂ}(hp:HasDerivAt p dp r)(hq:HasDerivAt q dq r)(v x:ℝ)(j:Spin):
    HasDerivAt (fun r=>field L ω k e p q r v x j)
      ((phase ω k v x) * (((-3/(2*r)*amp L r:ℝ):ℂ)*polar e (p r) (q r) j+
       (amp L r:ℂ)*polar e dp dq j)) r:=by
  unfold field polar
  change HasDerivAt (fun r=>phase ω k v x*((amp L r:ℂ)*(p r*seedP e j+q r*seedM e j))) _ r
  exact (((actual_rescale_jet hl hr).ofReal_comp.mul ((hp.mul_const (seedP e j)).add
    (hq.mul_const (seedM e j)))).const_mul (phase ω k v x))
def temp(L H:ℝ):ℝ:=H/(Real.pi*L^2)
theorem actual_IIB_locations {L H:ℝ}(hl:0<L)(hh:0<H){e:ℂ}(he:e^2=1):
    specialFreq L H= -I*(Real.pi:ℂ)*(temp L H:ℂ) ∧
    specialMomentum L H (ThermalDilatino.mass L) e= I*e*(3/2:ℂ)*(Real.pi:ℂ)*(temp L H:ℂ):=by
  have l0:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have pi0:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold specialFreq specialMomentum temp
  rw [ThermalDilatino.physical_mass]
  push_cast
  constructor <;>field_simp [l0,pi0] <;>ring
theorem genuine_local_original {L H:ℝ}(hl:0<L)(hh:0<H)(m:ℝ)
    {e:ℂ}(he:e^2=1)(P Q:ℂ):
    ∃p q:ℝ→ℂ,p H=P ∧ q H=Q ∧ ContinuousAt p H ∧ ContinuousAt q H ∧ ∃ε>0,ε<H ∧
      ∀r∈Ioo H (H+ε),
        raw L (lapse L H r) r (lapseD L H r) m (specialFreq L H)
          (specialMomentum L H m e)
          ((amp L r:ℂ) • polar e (p r) (q r))
          (fun j=>deriv (fun t=>((amp L t:ℂ) • polar e (p t) (q t)) j) r)=0:=by
  obtain ⟨p,q,P0,Q0,ε,hε,hεH,J⟩:=actual_local_pair hl hh m P Q
  have Hmem:H∈Ioo (H-ε) (H+ε):=⟨by linarith,by linarith⟩
  refine ⟨p,q,P0,Q0,(J H Hmem).1.continuousAt,(J H Hmem).2.continuousAt,ε,hε,hεH,?_⟩
  intro r hr
  have rp:0<r:=hh.trans hr.1
  have M:r∈Ioo (H-ε) (H+ε):=⟨by linarith [hr.1],hr.2⟩
  obtain ⟨A,B⟩:=J r M
  let dp:=pRHS L H r m (p r) (q r)
  let dq:=qRHS H r m (p r)
  have E:(fun j=>deriv (fun t=>((amp L t:ℂ) • polar e (p t) (q t)) j) r)=
      (((-3/(2*r)*amp L r:ℝ):ℂ) • polar e (p r) (q r)+(amp L r:ℂ) • polar e dp dq):=by
    funext j
    exact (((actual_rescale_jet hl rp).ofReal_comp).mul
      ((A.mul_const (seedP e j)).add (B.mul_const (seedM e j)))).deriv
  rw [E,actual_reduced hl rp]
  -- factorization identifies the actual physical exterior equations
  have W:rowP L r m (specialMomentum L H m e) e (p r) dq=0 ∧
    rowM L (lapse L H r) r (lapseD L H r) m (specialFreq L H)
      (specialMomentum L H m e) e (p r) (q r) dp=0:=
      (actual_regular_iff hl hh rp hr.1.ne' m he (p r) (q r) dp dq).mpr ⟨rfl,rfl⟩
  rw [(actual_equations_iff L (lapse L H r) r (lapseD L H r) m (specialFreq L H)
      (specialMomentum L H m e) (p r) (q r) dp dq he).mpr W,smul_zero]
#print axioms actual_phase_jets
#print axioms actual_radial_jet
#print axioms actual_IIB_locations
#print axioms genuine_local_original
end AdS5CFT4.Gauge.DilatinoPole
