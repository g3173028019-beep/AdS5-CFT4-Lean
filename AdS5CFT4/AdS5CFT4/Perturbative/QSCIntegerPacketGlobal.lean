import AdS5CFT4.Perturbative.QSCIntegerPacketTune
import AdS5CFT4.Perturbative.QSCResonantSixGlobal

/-! Once a true Laurent source packet has passed its
last integer resonance, the same verified adaptive
order and actual upper mixed transfer can be
constructed without further adjustment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

theorem integer_packet_global(g d:ℝ)(G:0<g)(D:4<d)(k:ℕ)(K:0<k)
    (f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)(L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a)
    (S:IntegerPacket (reducedLaurentP g f) (kinInputA d) d k)
    (NR:∀m:ℕ,k≤m→∀i j,kinH d i-2*(m:ℂ)≠kinH d j):
    Nonempty (AnalyticPhysicalTrial g d f):=by
  obtain ⟨q0,Q0⟩:=chargeCap_exists d
  let q:=max q0 k
  have Q:ChargeCap d q:=⟨Q0.1.trans (le_max_left _ _),Q0.2.trans (by exact_mod_cast (le_max_left q0 k))⟩
  have K0:k≤adaptiveOrder q:=by
    have H:k≤q:=le_max_right _ _
    unfold adaptiveOrder
    omega
  let n:=adaptiveOrder q-k
  have N0:k+n=adaptiveOrder q:=by unfold n;omega
  have P:=reducedLaurentP_even_analytic g G f F
  have P0:=integer_laurent_leading g (kinInputA d) f L
  obtain ⟨T⟩:=integer_packet_extend S K D P P0 (kinInputA_products d) n (fun m M _=>NR m M)
  obtain ⟨U⟩:=integer_packet_matrix T P0
  obtain ⟨H,J⟩:=laurentP_eventual_chart g G f
  let X:=literalUpperData g d G f F L H J
  have W:Nonempty (KinMatrixSeed X.reducedP X.reducedR d (adaptiveOrder q)):=by
    rw [←N0]
    exact ⟨U⟩
  obtain ⟨V⟩:=W
  obtain ⟨M⟩:=adaptive_mixed_from_seed d D q Q X V
  exact ⟨⟨X,rfl,rfl,M.solution⟩⟩

#print axioms integer_packet_global
end AdS5CFT4.Perturbative.QSC.MixedQ
