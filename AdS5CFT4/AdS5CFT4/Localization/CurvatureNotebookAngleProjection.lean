import AdS5CFT4.Localization.CurvatureNotebookAngleBase
import AdS5CFT4.Localization.CurvatureCircleExpMeasure
import Mathlib.Analysis.Real.Pi.Bounds
/-! Full normalized tilted Bessel ratios as actual compact
Cauchy and Fourier measurements of the h=gφ exponential.
This provides an entire angle expansion of the numerators
without differentiating any formal Laurent truncation. -/
noncomputable section
open Complex Real Set MeasureTheory Filter
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (z)
open AdS5CFT4.Localization.SchurGas (circle)

def qS(p:Point)(s:ℝ):ℂ:=projectionWeight p.1 s
def qA(_:Point)(s:ℝ):ℂ:=inner s
def qB(_:Point)(s:ℝ):ℂ:=(inner s)^2

attribute [local irreducible] projectionWeight baseNormalized

lemma qS_cont:Continuous (Function.uncurry qS):=by
  have P:Continuous (fun q:Point×ℝ=>(q.1.1,q.2)):=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  exact projection_cont.comp P
lemma qA_cont:Continuous (Function.uncurry qA):=inner_cont.comp continuous_snd
lemma qB_cont:Continuous (Function.uncurry qB):=(inner_cont.pow 2).comp continuous_snd

def qWeight(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point)(s:ℝ):ℂ:=baseNormalized g s*Q p s
lemma qWeight_cont(g:ℝ)(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (Function.uncurry (qWeight g Q)):=by
  have T:Continuous (fun q:Point×ℝ=>(g,q.2)):=continuous_const.prodMk continuous_snd
  have B:Continuous (fun q:Point×ℝ=>baseNormalized g q.2):=baseNormalized_cont.comp T
  exact B.mul C
lemma qWeight_joint_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (Function.uncurry (fun q:ℝ×Point=>qWeight q.1 Q q.2)):=by
  have T:Continuous (fun q:(ℝ×Point)×ℝ=>(q.1.1,q.2)):=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have V:Continuous (fun q:(ℝ×Point)×ℝ=>(q.1.2,q.2)):=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have B:Continuous (fun q:(ℝ×Point)×ℝ=>baseNormalized q.1.1 q.2):=baseNormalized_cont.comp T
  exact B.mul (C.comp V)

def qNumerator(g h:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=expMeasure (qWeight g Q) tiltV h p
def angleS(g h:ℝ)(p:Point):ℂ:=qNumerator g h qS p
def angleA(g h:ℝ)(p:Point):ℂ:=qNumerator g h qA p
def angleB(g h:ℝ)(p:Point):ℂ:=qNumerator g h qB p
def angleR(g h:ℝ)(p:Point):ℂ:=angleS g h p/angleA g h p
def angleRho(g h:ℝ)(p:Point):ℂ:=angleB g h p/angleA g h p

lemma qNumerator_actual(g h:ℝ)(Q:Point→ℝ→ℂ)(p:Point)(G:0<g):
    qNumerator g h Q p=(sourceI 1 g 0:ℂ)⁻¹*
      (∫s,genInner g (h/g) s*Q p s ∂circle):=by
  unfold qNumerator expMeasure qWeight
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s=>by
    have E:=actual_angle_gen g h s G
    dsimp only
    unfold angleGen at E
    rw [show baseNormalized g s*Q p s*Complex.exp ((h:ℂ)*tiltV s)=
      (baseNormalized g s*Complex.exp ((h:ℂ)*tiltV s))*Q p s by ring,E]
    unfold genInner
    ring)

theorem angleS_actual(g h:ℝ)(p:Point)(G:0<g)(H:|h/g|<π):
    angleS g h p=sourceS g (h/g) p.1/(sourceI 1 g 0:ℂ):=by
  unfold angleS
  rw [qNumerator_actual g h qS p G]
  unfold qS
  change (sourceI 1 g 0:ℂ)⁻¹*projectionOf (genInner g (h/g)) p.1=_
  rw [actual_cauchy_projection g (h/g) G H,←sourceS_bind]
  ring

theorem angleA_actual(g h:ℝ)(p:Point)(G:0<g)(H:|h/g|<π):
    angleA g h p=(sourceI 1 g (h/g):ℂ)/(sourceI 1 g 0:ℂ):=by
  unfold angleA
  rw [qNumerator_actual g h qA p G]
  unfold qA
  simp_rw [mul_comm (genInner g (h/g) _)]
  unfold genInner
  have L:(∫s,inner s*sinhGenerator g (h/g) (inner s) ∂circle)=
      (sourceI 1 g (h/g):ℂ):=by simpa using actual_generator_moment g (h/g) G H 0
  rw [L];ring

theorem angleB_actual(g h:ℝ)(p:Point)(G:0<g)(H:|h/g|<π):
    angleB g h p=(sourceI 2 g (h/g):ℂ)/(sourceI 1 g 0:ℂ):=by
  unfold angleB
  rw [qNumerator_actual g h qB p G]
  unfold qB
  simp_rw [mul_comm (genInner g (h/g) _)]
  unfold genInner
  have L:(∫s,(inner s)^2*sinhGenerator g (h/g) (inner s) ∂circle)=
      (sourceI 2 g (h/g):ℂ):=by simpa using actual_generator_moment g (h/g) G H 1
  rw [L];ring

theorem actual_angle_ratios(g h:ℝ)(p:Point)(G:0<g)(H:|h/g|<π):
    angleR g h p=rAll g (h/g) p.1 ∧ angleRho g h p=rhoAll g (h/g):=by
  have Z:|(0:ℝ)|<π:=by simp [Real.pi_pos]
  have N:=sourceI1_ne G Z
  have P:=sourceI1_ne G H
  unfold angleR angleRho rAll rhoAll
  rw [angleS_actual g h p G H,angleA_actual g h p G H,angleB_actual g h p G H]
  constructor <;>field_simp [N,P]

lemma angle_radius(g:ℝ)(G:0<g)(h:ℝ)(H:h∈Icc (-(g/2)) (g/2)):|h/g|<π:=by
  rw [abs_div,abs_of_pos G]
  apply (div_lt_iff₀ G).mpr
  have L:=abs_le.mpr H
  have W:0<π-1/2:=by linarith [Real.pi_gt_three]
  nlinarith [mul_pos W G]

lemma angleA_ne(g:ℝ)(G:0<g)(h:ℝ)(H:h∈Icc (-(g/2)) (g/2))(p:Point):
    angleA g h p≠0:=by
  rw [angleA_actual g h p G (angle_radius g G h H)]
  exact div_ne_zero (sourceI1_ne G (angle_radius g G h H)) (sourceI1_ne G (by simp [Real.pi_pos]))

def q0(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=expM0 (qWeight g Q) p
def q1(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=expM1 (qWeight g Q) tiltV p
def q2(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=expM2 (qWeight g Q) tiltV p

lemma q0_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (fun p:ℝ×Point=>q0 p.1 Q p.2):=circle_param_cont (qWeight_joint_cont Q C)
lemma q1_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (fun p:ℝ×Point=>q1 p.1 Q p.2):=
  circle_param_cont ((qWeight_joint_cont Q C).mul (tiltV_cont.comp continuous_snd))
lemma q2_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (fun p:ℝ×Point=>q2 p.1 Q p.2):=
  circle_param_cont (((qWeight_joint_cont Q C).mul ((tiltV_cont.comp continuous_snd).pow 2)).div_const _)

def qExpansion(g r:ℝ)(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Expansion r (qNumerator g · Q) (q0 g Q) (q1 g Q) (q2 g Q):=
  circleExpExpansion r (qWeight g Q) tiltV (qWeight_cont g Q C) tiltV_cont

lemma q0_at(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):q0 g Q p=qNumerator g 0 Q p:=by
  unfold q0 qNumerator expM0 expMeasure
  simp
lemma qA0_identity(g:ℝ)(G:0<g)(p:Point):q0 g qA p=1:=by
  have H:|0/g|<π:=by simp [Real.pi_pos]
  rw [q0_at]
  change angleA g 0 p=_
  rw [angleA_actual g 0 p G H,zero_div,div_self (sourceI1_ne G (by simp [Real.pi_pos]))]

#print axioms actual_angle_ratios
#print axioms qExpansion
end AdS5CFT4.Localization.CurvatureNotebookBessel
