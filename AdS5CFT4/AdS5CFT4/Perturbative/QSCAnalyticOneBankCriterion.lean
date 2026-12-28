import AdS5CFT4.Perturbative.QSCAnalyticSameBank
import AdS5CFT4.Perturbative.QSCAnalyticGluePacket

/-! The exact selected physical gluing closure criterion
can use just the upper numerator equation. The lower
equation including endpoints follows from actual root
analyticity and the actual continuous cut profiles.
Finite sampled objectives do not have this redundancy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set
open AdS5CFT4.Perturbative.QSC.Gluing
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem analytic_one_bank_exact {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(x:E):
    let A:=S.packet x
    A.loss A.alpha=0↔∃a:ℂ,∀t∈cutInterval (T.g x),A.f1 t=a*A.b1 t:=by
  let A:=S.packet x
  change A.loss A.alpha=0↔_
  constructor
  · intro Z
    obtain ⟨a,_,H⟩:=(A.exact_loss_zero (T.gPos x)).mp Z
    exact ⟨a,fun t T0=>(H t T0).1⟩
  · rintro ⟨a,H⟩
    have N:a≠0:=by
      intro Z
      obtain ⟨t,T0,F⟩:=A.f1_nonzero
      exact F (by rw [H t T0,Z,zero_mul])
    have U(t:ℝ)(T0:|t|<2*T.g x):
        analyticCutQRaw (T.g x) (T.f x) (S.trial x).mixed.Q false t 0=
          a*analyticCutQRaw (T.g x) (T.f x) (S.trial x).mixed.Q false (-t) 2:=by
      have I0:t∈cutInterval (T.g x):=⟨by linarith [(abs_lt.mp T0).1],(abs_lt.mp T0).2.le⟩
      have I1:-t∈cutInterval (T.g x):=⟨by linarith [I0.2],by linarith [I0.1]⟩
      have J:=H t I0
      change S.cutQ false x t 0=a*S.cutQ false x (-t) 2 at J
      rw [S.cutQ_eq false x t I0,S.cutQ_eq false x (-t) I1] at J
      exact J
    have L:=exact_upper_implies_lower (T.g x) T.radius (T.gPos x) T.radiusOne (T.f x)
      (S.trial x).mixed.Q (T.fAnalytic x) (S.trial x).mixed.upperHolomorphic a U
    have V:EqOn A.f2 (fun t=>a*A.b2 t) (Ioo (-2*T.g x) (2*T.g x)):=by
      intro t T0
      have I0:t∈cutInterval (T.g x):=⟨T0.1.le,T0.2.le⟩
      have I1:-t∈cutInterval (T.g x):=⟨by linarith [I0.2],by linarith [I0.1]⟩
      have J:=L (-t) (by rw [abs_neg];exact abs_lt.mpr ⟨by linarith [T0.1],T0.2⟩)
      rw [neg_neg] at J
      change S.cutQ true x (-t) 0=a*S.cutQ true x t 2
      rw [S.cutQ_eq true x (-t) I1,S.cutQ_eq true x t I0]
      exact J
    have W:=V.closure A.f2_cont (continuous_const.mul A.b2_cont)
    rw [closure_Ioo (by linarith [T.gPos x] : -2*T.g x≠2*T.g x)] at W
    apply (A.exact_loss_zero (T.gPos x)).mpr
    refine ⟨a,N,fun t T0=>⟨H t T0,?_⟩⟩
    have J:=W T0
    change A.f2 t=a*A.b2 t at J
    rw [J,←mul_assoc,inv_mul_cancel₀ N,one_mul]

#print axioms analytic_one_bank_exact
end AdS5CFT4.Perturbative.QSC.MixedQ
