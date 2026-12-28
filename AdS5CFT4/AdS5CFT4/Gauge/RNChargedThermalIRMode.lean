import AdS5CFT4.Gauge.RNChargedThermalIRGauss
import AdS5CFT4.Gauge.RNScalar20PrimeMass
/-! Actual finite-temperature horizon-regular charged inner mode.
It solves the original local covariant KG PDE for every y>b,
with real time harmonic frequency s=−iω, and is analytic across
the EF horizon in a neighborhood of y=b>0. Its physical 20′
index is the independently measured imaginary BF index, not
a fit to a supposed zero mode. No outer RN matching or retarded
boundary Green function continuation asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Complex Real Filter Set
open AdS5CFT4.Gauge.RNVector.IR (radius2)
open AdS5CFT4.SUSY.Blocks (Regular)
open scoped Topology

def radialQ(b:ℝ)(h:ℂ)(e:ℝ)(σ:ℂ)(y:ℝ):ℂ:=Qcompact h e σ (xc b y)
def radialQ1(b:ℝ)(h:ℂ)(e:ℝ)(σ:ℂ)(y:ℝ):ℂ:=(xc1 b y:ℝ)*Qcompact1 h e σ (xc b y)
def radialQ2(b:ℝ)(h:ℂ)(e:ℝ)(σ:ℂ)(y:ℝ):ℂ:=
  (xc2 b y:ℝ)*Qcompact1 h e σ (xc b y)+(xc1 b y^2:ℝ)*Qcompact2 h e σ (xc b y)

theorem inner_chart {b y:ℝ}(hb:0<b)(hy:0<y):-1<xc b y ∧ xc b y<1:=by
  have D:0<y+b:=by positivity
  unfold xc
  exact ⟨(lt_div_iff₀ D).mpr (by linarith),(div_lt_one D).mpr (by linarith)⟩

theorem radial_jets {b y m e:ℝ}(hb:0<b)(hy:0<y){h σ:ℂ}
    (reg:Regular (1+σ))(hh:indicial m e h=0):
    HasDerivAt (radialQ b h e σ) (radialQ1 b h e σ y) y ∧
    HasDerivAt (radialQ1 b h e σ) (radialQ2 b h e σ y) y:=by
  obtain ⟨hx1,hx2⟩:=inner_chart hb hy
  have D:0<y+b:=by positivity
  have A:=chart_jets D
  have G:=actual_Qcompact reg hh hx1 hx2
  constructor
  · unfold radialQ
    apply (G.1.scomp y A.1).congr_deriv
    unfold radialQ1
    simp [Complex.real_smul]
  · unfold radialQ1
    have J:=G.2.1.scomp y A.1
    apply ((A.2.ofReal_comp).fun_mul J).congr_deriv
    unfold radialQ2
    simp only [Function.comp_apply,Complex.real_smul]
    push_cast
    ring

theorem actual_radial_solution {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)
    (E q m2:ℝ)(s h:ℂ)
    (reg:Regular (1+sigma L b s))(hh:indicial (radius2 L*m2) (q*E*radius2 L) h=0):
    radialOp L b E q m2 y s (radialQ b h (q*E*radius2 L) (sigma L b s) y)
       (radialQ1 b h (q*E*radius2 L) (sigma L b s) y)
       (radialQ2 b h (q*E*radius2 L) (sigma L b s) y)=0:=by
  have ⟨a,d⟩:=inner_chart hb (hb.trans hy)
  have G:=actual_Qcompact reg hh a d
  have H:=actual_compact hl hb hy E q m2 s
    (Qcompact h (q*E*radius2 L) (sigma L b s) (xc b y))
    (Qcompact1 h (q*E*radius2 L) (sigma L b s) (xc b y))
    (Qcompact2 h (q*E*radius2 L) (sigma L b s) (xc b y))
  rw [G.2.2,mul_zero] at H
  have R:(radius2 L:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold radius2;positivity)
  unfold radialQ radialQ1 radialQ2
  exact (mul_eq_zero.mp H).resolve_left R

theorem actual_KG_mode {L b:ℝ}(hl:0<L)(hb:0<b){x:X}(hy:b<x 1)(E q m2:ℝ)(s h:ℂ)
    (reg:Regular (1+sigma L b s))(hh:indicial (radius2 L*m2) (q*E*radius2 L) h=0):
    originalKG L b E q m2 (wave s (radialQ b h (q*E*radius2 L) (sigma L b s))) x=0:=by
  have G:∀ᶠ y in 𝓝 (x 1),HasDerivAt (radialQ b h (q*E*radius2 L) (sigma L b s))
      (radialQ1 b h (q*E*radius2 L) (sigma L b s) y) y:=
    (eventually_gt_nhds (hb.trans hy)).mono fun y yy=>(radial_jets hb yy reg hh).1
  have J:=(radial_jets hb (hb.trans hy) reg hh).2
  rw [actual_radial L b E q m2 s G J,actual_radial_solution hl hb hy E q m2 s h reg hh,mul_zero]

theorem horizon_amplitude(b:ℝ)(h:ℂ)(e:ℝ)(σ:ℂ):radialQ b h e σ b=1:=by
  simp [radialQ,xc,actual_Qhorizon]

def flux(L b E q:ℝ)(s:ℂ)(Q:ℝ→ℂ)(x:X):ℝ:=
  2*(star (wave s Q x)*raised L b E q (wave s Q) x 1).im

theorem true_horizon_flux {L b m e:ℝ}(hb:0<b){h σ:ℂ}(reg:Regular (1+σ))(hh:indicial m e h=0)
    (E q ω:ℝ):
    flux L b E q (-I*(ω:ℝ)) (radialQ b h e σ) ![0,b]= -2*ω:=by
  have d:HasDerivAt (radialQ b h e σ) (radialQ1 b h e σ b) (![(0:ℝ),b] (1:Fin 2)):=by
    simpa using (radial_jets hb hb reg hh).1
  unfold flux
  rw [actual_raised L b E q (-I*(ω:ℝ)) d 1]
  norm_num [wave,phase,covFreq,fIR,horizon_amplitude] <;>simp [mul_im]

def delta20:ℂ:=1/2+I*(Real.sqrt 11/6:ℝ)
def h20(L H a:ℝ):ℂ:=delta20-I*(cIR L H a RNScalar.diagonalCharge:ℝ)
theorem actual20_index {L H a:ℝ}(hl:0<L)(hH:0<H)(ha:a^2*L^2=6*H^6):
    indicial (radius2 L*RNScalar.massSquared L) (cIR L H a RNScalar.diagonalCharge) (h20 L H a)=0:=by
  unfold h20
  rw [indicial_BF]
  have M:radius2 L*RNScalar.massSquared L= -1/3:=by
    unfold radius2 RNScalar.massSquared;field_simp [hl.ne'] <;>ring
  rw [M,actual_charge_parameter hl hH ha]
  unfold delta20
  have R:(Real.sqrt (11:ℝ))^2=11:=by norm_num
  have C:((Real.sqrt (11:ℝ):ℂ))^2=11:=by exact_mod_cast R
  push_cast
  ring_nf
  rw [I_sq,C]
  ring

#print axioms radial_jets
#print axioms actual_KG_mode
#print axioms horizon_amplitude
#print axioms true_horizon_flux
#print axioms actual20_index
end AdS5CFT4.Gauge.RNChargedThermalIR
