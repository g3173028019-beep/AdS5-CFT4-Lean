import AdS5CFT4.Gauge.RNChargedThermalIRMode
/-! Genuine conserved complex-scalar U(1) flux of the actual inner
mode at real frequency. It includes the covariant frequency term
and is not the neutral Wronskian alone; finite-temperature horizon
normalization fixes the sign and radial constant. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Complex Real Filter Set
open AdS5CFT4.Gauge.RNVector.IR (radius2)
open AdS5CFT4.SUSY.Blocks (Regular)
open scoped Topology

def μ(E q b ω y:ℝ):ℝ:=ω+q*E*(y-b)
def K(L b E q ω:ℝ)(Q P:ℝ→ℂ)(y:ℝ):ℂ:=
  -I*(μ E q b ω y:ℝ)*Q y+(fIR L b y:ℝ)*P y
def power(L b E q ω:ℝ)(Q P:ℝ→ℂ)(y:ℝ):ℝ:=2*(star (Q y)*K L b E q ω Q P y).im

theorem μ_jet(E q b ω y:ℝ):HasDerivAt (μ E q b ω) (q*E) y:=by
  unfold μ
  simpa using (((hasDerivAt_id' y).sub_const b).const_mul (q*E)).const_add ω

theorem K_jet(L b E q ω:ℝ){Q P:ℝ→ℂ}{y:ℝ}{PP:ℂ}
    (d:HasDerivAt Q (P y) y)(d1:HasDerivAt P PP y):
    HasDerivAt (K L b E q ω Q P)
      (-I*(q*E:ℝ)*Q y-I*(μ E q b ω y:ℝ)*P y+
        (2*y/radius2 L:ℝ)*P y+(fIR L b y:ℝ)*PP) y:=by
  have fD:HasDerivAt (fun t=>((fIR L b t:ℝ):ℂ)) (2*y/radius2 L:ℝ) y:=by
    unfold fIR
    apply ((((hasDerivAt_id' y).pow 2).sub_const (b^2)).div_const (radius2 L)).ofReal_comp.congr_deriv
    norm_num
  unfold K
  apply ((((μ_jet E q b ω y).ofReal_comp.const_mul (-I)).fun_mul d).fun_add
    (fD.fun_mul d1)).congr_deriv
  ring

theorem real_freq(E b q ω y:ℝ):covFreq E b q (-I*(ω:ℝ)) y= -I*(μ E q b ω y:ℝ):=by
  unfold covFreq μ;push_cast;ring

theorem on_shell_K(L b E q m2 ω:ℝ){Q P:ℝ→ℂ}{y:ℝ}{PP:ℂ}
    (d:HasDerivAt Q (P y) y)(d1:HasDerivAt P PP y)
    (eq:radialOp L b E q m2 y (-I*(ω:ℝ)) (Q y) (P y) PP=0):
    HasDerivAt (K L b E q ω Q P) ((m2:ℝ)*Q y+I*(μ E q b ω y:ℝ)*P y) y:=by
  unfold radialOp at eq
  rw [real_freq] at eq
  apply (K_jet L b E q ω d d1).congr_deriv
  linear_combination eq

theorem physical_power_deriv(L b E q m2 ω:ℝ){Q P:ℝ→ℂ}{y:ℝ}{PP:ℂ}
    (d:HasDerivAt Q (P y) y)(d1:HasDerivAt P PP y)
    (eq:radialOp L b E q m2 y (-I*(ω:ℝ)) (Q y) (P y) PP=0):
    HasDerivAt (power L b E q ω Q P) 0 y:=by
  have D:=d.star.fun_mul (on_shell_K L b E q m2 ω d d1 eq)
  unfold power
  apply ((imCLM.hasFDerivAt.comp_hasDerivAt y D).const_mul 2).congr_deriv
  unfold K
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem true_power_is_flux(L b E q ω:ℝ){Q P:ℝ→ℂ}{y:ℝ}(d:HasDerivAt Q (P y) y):
    power L b E q ω Q P y=flux L b E q (-I*(ω:ℝ)) Q ![0,y]:=by
  have d':HasDerivAt Q (P y) (![(0:ℝ),y] (1:Fin 2)):=by simpa using d
  unfold flux
  rw [actual_raised L b E q (-I*(ω:ℝ)) d' 1,real_freq]
  simp [wave,phase,power,K]

theorem power_constant {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(E q m2 ω:ℝ)(h:ℂ)
    (hh:indicial (radius2 L*m2) (q*E*radius2 L) h=0):
    power L b E q ω (radialQ b h (q*E*radius2 L) (sigma L b (-I*(ω:ℝ))))
      (radialQ1 b h (q*E*radius2 L) (sigma L b (-I*(ω:ℝ)))) y= -2*ω:=by
  let σ:=sigma L b (-I*(ω:ℝ))
  let e:=q*E*radius2 L
  let Q:=radialQ b h e σ
  let P:=radialQ1 b h e σ
  have reg:=regular_sigma hl hb (s:= -I*(ω:ℝ)) (by simp [Complex.mul_re])
  have D(t:ℝ)(ht:b<t):HasDerivAt (power L b E q ω Q P) 0 t:=by
    have G:=(radial_jets hb (hb.trans ht) reg hh)
    have O:=actual_radial_solution hl hb ht E q m2 (-I*(ω:ℝ)) h reg hh
    exact physical_power_deriv L b E q m2 ω G.1 G.2 O
  have eq:EqOn (power L b E q ω Q P) (fun _=>power L b E q ω Q P y) (Ioi b):=by
    apply isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      (fun t ht=>(D t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const (c:=power L b E q ω Q P y))
    · intro t ht;rw [(D t ht).deriv,deriv_const]
    · exact hy
    · rfl
  have G:=radial_jets hb hb reg hh
  have Kd:=K_jet L b E q ω G.1 G.2
  have C:ContinuousAt (power L b E q ω Q P) b:=by
    unfold power
    apply continuousAt_const.mul
    exact continuous_im.continuousAt.comp (G.1.continuousAt.star.mul Kd.continuousAt)
  have T:Tendsto (power L b E q ω Q P) (𝓝[>] b) (𝓝 (power L b E q ω Q P y)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (eq ht).symm
  have J:=tendsto_nhds_unique T (C.tendsto.mono_left nhdsWithin_le_nhds)
  rw [J,true_power_is_flux L b E q ω G.1]
  exact true_horizon_flux hb reg hh E q ω

#print axioms on_shell_K
#print axioms physical_power_deriv
#print axioms true_power_is_flux
#print axioms power_constant
end AdS5CFT4.Gauge.RNChargedThermalIR

namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Complex
open AdS5CFT4.Gauge.RNVector.IR (radius2)

/-- Original top-down selected charged 20′ mode after independent
mass and electric readout. All expressions are in the actual
finite-T inner EF chart; source normalization here is horizon-one. -/
theorem physical_20prime_inner {L H a b y:ℝ}(hl:0<L)(hH:0<H)(ha:a^2*L^2=6*H^6)
    (hb:0<b)(hy:b<y)(ω:ℝ):
    let E:=electric L H a
    let q:=RNScalar.diagonalCharge
    let m2:=RNScalar.massSquared L
    let s:ℂ:= -I*(ω:ℝ)
    let σ:=sigma L b s
    let e:=cIR L H a q
    let h:=h20 L H a
    let Q:=radialQ b h e σ
    let P:=radialQ1 b h e σ
    Q b=1 ∧ originalKG L b E q m2 (wave s Q) ![0,y]=0 ∧
      power L b E q ω Q P y= -2*ω:=by
  dsimp only
  have hh:=actual20_index hl hH ha
  have reg:=regular_sigma hl hb (s:= -I*(ω:ℝ)) (by simp [Complex.mul_re])
  refine ⟨horizon_amplitude _ _ _ _,?_,?_⟩
  · exact actual_KG_mode hl hb hy _ _ _ _ _ reg hh
  · exact power_constant hl hb hy _ _ _ _ _ hh
#print axioms physical_20prime_inner
end AdS5CFT4.Gauge.RNChargedThermalIR
