import AdS5CFT4.Perturbative.NearBMNQuarticAction
/-! # Actual tree vertex tensor channels of the quartic worldsheet action.
The complete distinction between AdS and sphere blocks and the
gauge-dependent SO(8) Lorentz-invariant vertex follows by computing the
actual coefficient, not assigning the T-matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open MvPolynomial

def EE (f : BForm) (e : Mom) : BForm := weighted f e e
def PP (f : BForm) (p : Mom) : BForm := weighted f p p
def EX (f : BForm) (e p : Mom) : BForm := weighted f e p

def independentCh (Y Z : BForm) (e p : Mom) (i j k l : Fin 4) : ℂ :=
  -1/2*channel Y (PP Y p) i j k l+
  1/2*channel Z (PP Z p) i j k l-
  1/4*(channel Y (EE Z e) i j k l+channel Y (PP Z p) i j k l)+
  1/4*(channel Z (EE Y e) i j k l+channel Z (PP Y p) i j k l)

theorem independent_channels (Y Z : BForm) (e p : Mom) :
    readout (independentPart Y Z e p)=
      independentCh Y Z e p 0 1 2 3+independentCh Y Z e p 0 2 1 3+
      independentCh Y Z e p 0 3 1 2 := by
  unfold independentPart independentCh E2 P2 EE PP
  simp only [mul_assoc,mul_add,readout_add,readout_sub,readout_scale,three_channels]
  ring

theorem gauge_expanded (a : ℂ) (f : BForm) (e p : Mom) :
    gaugePart a f e p=C ((1-2*a)/8)*
      (-(bi f*bi f)+E2 f e*E2 f e+P2 f p*P2 f p+
       C 2*(E2 f e*P2 f p)-C 4*(EP f e p*EP f e p)) := by
  have H:(C ((1-2*a)/4):Poly)=C 2*C ((1-2*a)/8) := by
    rw [←map_mul];congr 1;ring
  have N:(C (-(1-2*a)/8):Poly)= -C ((1-2*a)/8) := by
    rw [show -(1-2*a)/8= -((1-2*a)/8) by ring,map_neg]
  have C2:(C (2:ℂ):Poly)=2:=map_natCast C 2
  have C4:(C (4:ℂ):Poly)=4:=map_natCast C 4
  unfold gaugePart
  rw [H,N,C2,C4]
  ring

def gaugeCh (a : ℂ) (f : BForm) (e p : Mom) (i j k l : Fin 4) :=
  (1-2*a)/8*(-channel f f i j k l+
    channel (EE f e) (EE f e) i j k l+
    channel (PP f p) (PP f p) i j k l+
    2*channel (EE f e) (PP f p) i j k l-
    4*channel (EX f e p) (EX f e p) i j k l)

theorem readout_neg (P : Poly) : readout (-P)= -readout P := by unfold readout;simp
theorem gauge_channels (a : ℂ) (f : BForm) (e p : Mom) :
    readout (gaugePart a f e p)=
      gaugeCh a f e p 0 1 2 3+gaugeCh a f e p 0 2 1 3+gaugeCh a f e p 0 3 1 2 := by
  rw [gauge_expanded]
  unfold gaugeCh E2 P2 EP EE PP EX
  simp only [readout_scale,readout_add,readout_sub,readout_neg,three_channels]
  ring

def metric (e p : Mom) (i j : Fin 4) := e i*e j-p i*p j

theorem gauge_channel_value (a : ℂ) (f : BForm) (e p : Mom) (H : ∀i j,f i j=f j i)
    (i j k l : Fin 4) :
    gaugeCh a f e p i j k l=(1-2*a)*f i j*f k l*
      (-1+metric e p i k*metric e p j l+metric e p i l*metric e p j k-
      metric e p i j*metric e p k l) := by
  unfold gaugeCh channel EE PP EX weighted metric
  simp only [H j i,H l k]
  ring

theorem actual_full_channels (a : ℂ) (Y Z : BForm) (e p : Mom) :
    readout (sourceAction a Y Z e p)=
      independentCh Y Z e p 0 1 2 3+independentCh Y Z e p 0 2 1 3+
      independentCh Y Z e p 0 3 1 2+
      gaugeCh a (total Y Z) e p 0 1 2 3+
      gaugeCh a (total Y Z) e p 0 2 1 3+
      gaugeCh a (total Y Z) e p 0 3 1 2 := by
  rw [actual_action_split,readout_add,independent_channels,gauge_channels]
  ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.actual_full_channels
#print axioms AdS5CFT4.Perturbative.NearBMN.gauge_channel_value
