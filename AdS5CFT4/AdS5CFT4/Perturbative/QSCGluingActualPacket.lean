import AdS5CFT4.Perturbative.QSCGluingExactMinimizer
import AdS5CFT4.Perturbative.QSCKonishiCutNonzero

/-! Actual continuum nonlinear gluing objective for
the two source notebook short-cut-bank ratios of 1504.06640v3.
Both compare the SAME bank under t↦−t (Qilist respectively Qitlist).
The functions come from the actual original Laurent
trials and their constructed mixed Q, not arbitrary fit
data. No division by sampled Q is needed. The two
selected gluing equations are exactly equivalent to
vanishing of the nonnegative minimized true integral.
The complete QSC state selection remains separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set
open AdS5CFT4.Perturbative.QSC.Gluing
set_option backward.isDefEq.respectTransparency false

structure CutGluePacket(g:ℝ) where
  f1:ℝ→ℂ
  b1:ℝ→ℂ
  f2:ℝ→ℂ
  b2:ℝ→ℂ
  f1_cont:Continuous f1
  b1_cont:Continuous b1
  f2_cont:Continuous f2
  b2_cont:Continuous b2
  b1_nonzero:∃t∈cutInterval g,b1 t≠0
  f1_nonzero:∃t∈cutInterval g,f1 t≠0

theorem energy_pos_actual(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:Continuous f)(N:∃t∈cutInterval g,f t≠0):
    0<energy g f:=by
  obtain ⟨t,T,N0⟩:=N
  by_contra! H
  have E:energy g f=0:=le_antisymm H (energy_nonneg g f)
  exact N0 ((energy_zero_iff g G f F).mp E t T)

def CutGluePacket.loss {g:ℝ}(A:CutGluePacket g):ℂ→ℝ:=gluingLoss g A.f1 A.b1 A.f2 A.b2
def CutGluePacket.alpha {g:ℝ}(A:CutGluePacket g):ℂ:=optimalAlpha g A.f1 A.b1 A.f2 A.b2

theorem CutGluePacket.Cpositive {g:ℝ}(A:CutGluePacket g)(G:0<g):
    0<gluingC g A.b1 A.b2:=add_pos_of_pos_of_nonneg
  (energy_pos_actual g G A.b1 A.b1_cont A.b1_nonzero) (energy_nonneg _ _)

theorem CutGluePacket.loss_nonneg {g:ℝ}(A:CutGluePacket g)(a:ℂ):0≤A.loss a:=
  add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)

theorem CutGluePacket.exact_loss_zero {g:ℝ}(A:CutGluePacket g)(G:0<g):
    A.loss A.alpha=0↔∃a:ℂ,a≠0 ∧ ∀t∈cutInterval g,A.f1 t=a*A.b1 t ∧ A.b2 t=a⁻¹*A.f2 t:=by
  let α:=A.alpha
  have H:=gluing_zero_iff g G A.f1 A.b1 A.f2 A.b2 A.f1_cont A.b1_cont A.f2_cont A.b2_cont
  constructor
  · intro L
    have Z:= (H α).mp L
    have N:α≠0:=by
      intro N
      obtain ⟨t,T,W⟩:=A.f1_nonzero
      have J: A.f1 t=α*A.b1 t:=(Z t T).1
      rw [N,zero_mul] at J
      exact W J
    refine ⟨α,N,fun t T=>⟨(Z t T).1,?_⟩⟩
    rw [(Z t T).2,←mul_assoc,inv_mul_cancel₀ N,one_mul]
  · rintro ⟨a,N,Z⟩
    have L:A.loss a=0:=(H a).mpr (fun t T=>⟨(Z t T).1,by rw [(Z t T).2,←mul_assoc,mul_inv_cancel₀ N,one_mul]⟩)
    have E:=gluing_exact_minimum g A.f1 A.b1 A.f2 A.b2
      A.f1_cont A.b1_cont A.f2_cont A.b2_cont (A.Cpositive G) a
    change A.loss a=A.loss α+gluingC g A.b1 A.b2*normSq (a-α) at E
    rw [L] at E
    have N0:=A.loss_nonneg α
    have N1:=mul_nonneg (A.Cpositive G).le (normSq_nonneg (a-α))
    linarith

theorem raw_cut_component_continuous(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)
    (D:∀u,0<u.im→MatrixDiffAt q u)(G:0<g)(b:Bool)(i:Fin 4):
    Continuous (fun t:ℝ=>cutQRaw g d c q b t i):=
  (continuous_apply i).comp (raw_cutQ_continuous g d c q D G b)

def physical_trial_glue_packet {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)
    (G:0<g)(D:4<d)(E:d<5):CutGluePacket g where
  f1:=fun t=>trialCutQ T false t 0
  b1:=fun t=>trialCutQ T false (-t) 2
  f2:=fun t=>trialCutQ T true (-t) 0
  b2:=fun t=>trialCutQ T true t 2
  f1_cont:=raw_cut_component_continuous g d c T.mixed.Q T.mixed.upperHolomorphic G false 0
  b1_cont:=(raw_cut_component_continuous g d c T.mixed.Q T.mixed.upperHolomorphic G false 2).comp continuous_neg
  f2_cont:=(raw_cut_component_continuous g d c T.mixed.Q T.mixed.upperHolomorphic G true 0).comp continuous_neg
  b2_cont:=raw_cut_component_continuous g d c T.mixed.Q T.mixed.upperHolomorphic G true 2
  b1_nonzero:=by
    obtain ⟨t,H,N⟩:=trial_cut_nonzero T G D E 2
    refine ⟨-t,?_,?_⟩
    · exact ⟨by linarith [(abs_lt.mp H).2],by linarith [(abs_lt.mp H).1]⟩
    · simpa only [neg_neg] using N
  f1_nonzero:=by
    obtain ⟨t,H,N⟩:=trial_cut_nonzero T G D E 0
    exact ⟨t,⟨by linarith [(abs_lt.mp H).1],by linarith [(abs_lt.mp H).2]⟩,N⟩

theorem actual_physical_glue_zero {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)
    (G:0<g)(D:4<d)(E:d<5):
    let A:=physical_trial_glue_packet T G D E
    A.loss A.alpha=0↔∃a:ℂ,a≠0 ∧ ∀t∈cutInterval g,
      trialCutQ T false t 0=a*trialCutQ T false (-t) 2 ∧
      trialCutQ T true t 2=a⁻¹*trialCutQ T true (-t) 0:=
  (physical_trial_glue_packet T G D E).exact_loss_zero G

#print axioms CutGluePacket.exact_loss_zero
#print axioms actual_physical_glue_zero
end AdS5CFT4.Perturbative.QSC.MixedQ
