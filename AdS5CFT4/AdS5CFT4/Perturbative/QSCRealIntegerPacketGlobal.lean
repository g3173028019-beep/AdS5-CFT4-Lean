import AdS5CFT4.Perturbative.QSCRealIntegerPacketTune
import AdS5CFT4.Perturbative.QSCAdaptiveRealSeedGlobal
import AdS5CFT4.Perturbative.QSCResonantSixGlobal

/-! Subsequent nonresonant seed extension preserves
physical row reality. The final adaptive mixed-Q
solution from that same packet has the literal
original upper reflection on the true physical
Laurent source. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open scoped ComplexConjugate

theorem real_integer_packet_global(g d:ℝ)(G:0<g)(D:4<d)(k:ℕ)(K:0<k)
    (f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)(L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a)
    (FR:LaurentReality kinRealitySign f)(S:RealIntegerPacket (reducedLaurentP g f) d k)
    (NR:∀m:ℕ,k≤m→∀i j,kinH d i-2*(m:ℂ)≠kinH d j):
    ∃T:AnalyticPhysicalTrial g d f,∀z,0<z.im→T.mixed.Q (upperFlip z)=matrixReflection kinRealitySign d (T.mixed.Q z):=by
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
  have PG:=reduced_laurent_reality_germ kinRealitySign f FR g
  have E:Nonempty (RealIntegerPacket (reducedLaurentP g f) d (adaptiveOrder q)):=by
    rw [←N0]
    exact real_integer_packet_extend S K D P P0 PG n (fun m M _=>NR m M)
  obtain ⟨T⟩:=E
  obtain ⟨H,J⟩:=laurentP_eventual_chart g G f
  let X:=literalUpperData g d G f F L H J
  let V:KinMatrixSeed X.reducedP X.reducedR d (adaptiveOrder q):=
    ⟨fun i=>(T.val i).retarget (by change (kinLeading (kinInputA d) d).col i=(kinLeading (reducedLaurentP g f 0) d).col i;rw [P0])⟩
  have V0:∀i,Reality (-kinRealitySign) (V.colSeeds i).B:=T.property
  obtain ⟨PR,RR⟩:=actual_laurent_upper_reflect kinRealitySign f FR kinRealitySigns g G
  obtain ⟨M,M0⟩:=adaptive_real_global_from_seed d D q Q X V kinRealitySign kinRealitySigns.1 PR RR V0
  exact ⟨⟨X,rfl,rfl,M⟩,M0⟩

#print axioms real_integer_packet_global
end AdS5CFT4.Perturbative.QSC.MixedQ
