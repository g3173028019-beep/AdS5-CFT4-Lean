import AdS5CFT4.Perturbative.QSCParameterCutBank
import AdS5CFT4.Perturbative.QSCParameterCutIntegral

/-! The actual minimized nonlinear gluing loss is a
continuous function of physical coupling, dimension,
and common Laurent trial parameters. Measured moving
cut integrals and the true nonzero denominator are
both independently justified. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped ComplexConjugate

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def ContinuousPhysicalTrials.packet {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)(x:E):CutGluePacket (T.g x):=
  physical_trial_glue_packet (S.trial x) (T.gPos x) (T.dLow x) (T.dHigh x)

theorem ContinuousPhysicalTrials.f1_scaled_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun q:E × ℝ  =>  (S.packet q.1).f1 (2*T.g q.1*q.2)):=
  S.fixedCut_entry_cont false 0

theorem scaled_reflection_cont (g:E  →  ℝ)(f:E  →  ℝ  →  ℂ)
    (H:Continuous (fun q:E × ℝ => f q.1 (2*g q.1*q.2))):
    Continuous (fun q:E × ℝ => f q.1 (-(2*g q.1*q.2))):=by
  let F:E × ℝ  →  ℂ:=fun q => f q.1 (2*g q.1*q.2)
  let v:E × ℝ  →  E × ℝ:=fun q => (q.1,-q.2)
  have V:Continuous v:=continuous_fst.prodMk continuous_snd.neg
  have A:Continuous (F ∘ v):=H.comp V
  have J:(F ∘ v)=(fun q:E × ℝ => f q.1 (-(2*g q.1*q.2))):=by funext q;simp [F,v]
  rw [J] at A
  exact A

theorem ContinuousPhysicalTrials.b1_scaled_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun q:E × ℝ => (S.packet q.1).b1 (2*T.g q.1*q.2)):=
  scaled_reflection_cont T.g (fun x t => trialCutQ (S.trial x) false t 2) (S.fixedCut_entry_cont false 2)

theorem ContinuousPhysicalTrials.f2_scaled_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun q:E × ℝ => (S.packet q.1).f2 (2*T.g q.1*q.2)):=
  scaled_reflection_cont T.g (fun x t => trialCutQ (S.trial x) true t 0) (S.fixedCut_entry_cont true 0)

theorem ContinuousPhysicalTrials.b2_scaled_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun q:E × ℝ  =>  (S.packet q.1).b2 (2*T.g q.1*q.2)):=
  S.fixedCut_entry_cont true 2

theorem ContinuousPhysicalTrials.Acont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun x => gluingA (T.g x) (S.packet x).f1 (S.packet x).f2):=by
  let f1:E  →  ℝ  →  ℂ:=fun x => (S.packet x).f1
  let f2:E  →  ℝ  →  ℂ:=fun x => (S.packet x).f2
  have A:Continuous (fun x => energy (T.g x) (f1 x)):=cut_energy_param T.g T.gCont T.gPos f1 S.f1_scaled_cont
  have B:Continuous (fun x => energy (T.g x) (f2 x)):=cut_energy_param T.g T.gCont T.gPos f2 S.f2_scaled_cont
  exact A.add B

theorem ContinuousPhysicalTrials.Ccont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun x => gluingC (T.g x) (S.packet x).b1 (S.packet x).b2):=by
  let b1:E  →  ℝ  →  ℂ:=fun x => (S.packet x).b1
  let b2:E  →  ℝ  →  ℂ:=fun x => (S.packet x).b2
  have A:Continuous (fun x => energy (T.g x) (b1 x)):=cut_energy_param T.g T.gCont T.gPos b1 S.b1_scaled_cont
  have B:Continuous (fun x => energy (T.g x) (b2 x)):=cut_energy_param T.g T.gCont T.gPos b2 S.b2_scaled_cont
  exact A.add B

theorem ContinuousPhysicalTrials.Bcont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun x => gluingB (T.g x) (S.packet x).f1 (S.packet x).b1 (S.packet x).f2 (S.packet x).b2):=by
  let f1:E  →  ℝ  →  ℂ:=fun x => (S.packet x).f1
  let f2:E  →  ℝ  →  ℂ:=fun x => (S.packet x).f2
  let b1:E  →  ℝ  →  ℂ:=fun x => (S.packet x).b1
  let b2:E  →  ℝ  →  ℂ:=fun x => (S.packet x).b2
  have A:Continuous (fun x => overlap (T.g x) (b1 x) (f1 x)):=
    cut_overlap_param T.g T.gCont T.gPos b1 f1 S.b1_scaled_cont S.f1_scaled_cont
  have B:Continuous (fun x => overlap (T.g x) (b2 x) (f2 x)):=
    cut_overlap_param T.g T.gCont T.gPos b2 f2 S.b2_scaled_cont S.f2_scaled_cont
  exact A.add B

theorem ContinuousPhysicalTrials.alphaCont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun x  =>  (S.packet x).alpha):=by
  let B:E   →   ℂ:=fun x  =>  gluingB (T.g x) (S.packet x).f1 (S.packet x).b1 (S.packet x).f2 (S.packet x).b2
  let C:E   →   ℂ:=fun x  =>  (gluingC (T.g x) (S.packet x).b1 (S.packet x).b2:ℂ)
  have BC:Continuous B:=S.Bcont
  have CC:Continuous C:=Complex.continuous_ofReal.comp S.Ccont
  have N:∀x,C x≠0:=fun x  =>  Complex.ofReal_ne_zero.mpr ((S.packet x).Cpositive (T.gPos x)).ne'
  exact BC.div CC N

def ContinuousPhysicalTrials.minLoss {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)(x:E):ℝ:=
  (S.packet x).loss (S.packet x).alpha

theorem ContinuousPhysicalTrials.minLossCont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous S.minLoss:=by
  let a:E   →   ℂ:=fun x  =>  (S.packet x).alpha
  let A:E   →   ℝ:=fun x  =>  gluingA (T.g x) (S.packet x).f1 (S.packet x).f2
  let C:E   →   ℝ:=fun x  =>  gluingC (T.g x) (S.packet x).b1 (S.packet x).b2
  let B:E   →   ℂ:=fun x  =>  gluingB (T.g x) (S.packet x).f1 (S.packet x).b1 (S.packet x).f2 (S.packet x).b2
  have AC:Continuous A:=S.Acont
  have CC:Continuous C:=S.Ccont
  have BC:Continuous B:=S.Bcont
  have aC:Continuous a:=S.alphaCont
  have J:Continuous (fun x  =>  A x+normSq (a x)*C x-2*(conj (a x)*B x).re):=
    (AC.add ((Complex.continuous_normSq.comp aC).mul CC)).sub
      (continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp aC).mul BC)))
  convert J using 1
  funext x
  let P:=S.packet x
  exact gluingLoss_quad (T.g x) _ _ _ _ P.f1_cont P.b1_cont P.f2_cont P.b2_cont P.alpha

theorem ContinuousPhysicalTrials.minLossNonneg {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)(x:E):
    0≤S.minLoss x:=(S.packet x).loss_nonneg _

#print axioms ContinuousPhysicalTrials.alphaCont
#print axioms ContinuousPhysicalTrials.minLossCont
end AdS5CFT4.Perturbative.QSC.MixedQ
