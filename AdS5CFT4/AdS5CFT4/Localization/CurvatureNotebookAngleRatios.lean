import AdS5CFT4.Localization.CurvatureNotebookAngleProjection
import AdS5CFT4.Localization.CurvatureJetReciprocal
/-! Genuine full angle quotient jets at fixed g>0, with joint
continuous coefficient functions in g down to zero. A
nonzero original I1, not a formal diagonal ratio, controls
the quotient on the actual |h|≤g/2 interval. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet

def normalizedNumerator(g h:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=qNumerator g h Q p/angleA g h p
def nq0(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=q0 g Q p
def nq1(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=q1 g Q p-q0 g Q p*q1 g qA p
def nq2(g:ℝ)(Q:Point→ℝ→ℂ)(p:Point):ℂ:=
  q2 g Q p-q1 g Q p*q1 g qA p+q0 g Q p*((q1 g qA p)^2-q2 g qA p)

lemma nq0_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (fun p:ℝ×Point=>nq0 p.1 Q p.2):=q0_cont Q C
lemma nq1_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (fun p:ℝ×Point=>nq1 p.1 Q p.2):=
  (q1_cont Q C).sub ((q0_cont Q C).mul (q1_cont qA qA_cont))
lemma nq2_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Continuous (fun p:ℝ×Point=>nq2 p.1 Q p.2):=
  ((q2_cont Q C).sub ((q1_cont Q C).mul (q1_cont qA qA_cont))).add
    ((q0_cont Q C).mul (((q1_cont qA qA_cont).pow 2).sub (q2_cont qA qA_cont)))

def angleAExpansion(g:ℝ)(G:0<g):
    Expansion (g/2) (angleA g) (fun _=>1) (q1 g qA) (q2 g qA):=by
  have E:(fun _:Point=>(1:ℂ))=q0 g qA:=funext (fun p=>(qA0_identity g G p).symm)
  rw [E]
  exact qExpansion g (g/2) qA qA_cont

def normalizedExpansion(g:ℝ)(G:0<g)(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    Expansion (g/2) (fun h p=>normalizedNumerator g h Q p) (nq0 g Q) (nq1 g Q) (nq2 g Q):=by
  let A:=angleAExpansion g G
  have N:∀h∈Icc (-(g/2)) (g/2),∀p,angleA g h p≠0:=fun h H p=>angleA_ne g G h H p
  let Inv:=inverseExpansion A (by positivity) (fun _=>one_ne_zero) N
  convert mulExpansion (qExpansion g (g/2) Q C) Inv using 1
  · funext h p
    unfold normalizedNumerator
    rw [div_eq_mul_inv]
  · funext p
    unfold nq0
    simp
  · funext p
    unfold nq1
    simp
    ring
  · funext p
    unfold nq2
    simp
    ring

def angleRxExpansion(g:ℝ)(G:0<g):
    Expansion (g/2) (angleR g) (nq0 g qS) (nq1 g qS) (nq2 g qS):=
  normalizedExpansion g G qS qS_cont

def swapped(p:Point):Point:=(p.2,p.1)
lemma swapped_cont:Continuous swapped:=continuous_snd.prodMk continuous_fst

def angleRyExpansion(g:ℝ)(G:0<g):
    Expansion (g/2) (fun h p=>angleR g h (swapped p))
      (nq0 g qS∘swapped) (nq1 g qS∘swapped) (nq2 g qS∘swapped):=
  pullExpansion (angleRxExpansion g G) swapped swapped_cont

def angleRhoExpansion(g:ℝ)(G:0<g):
    Expansion (g/2) (angleRho g) (nq0 g qB) (nq1 g qB) (nq2 g qB):=
  normalizedExpansion g G qB qB_cont

lemma angle_r0_actual(g:ℝ)(G:0<g)(p:Point):nq0 g qS p=rAll g 0 p.1:=by
  have A:|(0:ℝ)/g|<π:=by simp [Real.pi_pos]
  unfold nq0
  rw [q0_at]
  have R:= (actual_angle_ratios g 0 p G A).1
  rw [zero_div] at R
  unfold angleR at R
  have B:angleA g 0 p=1:=by
    change qNumerator g 0 qA p=1
    rw [←q0_at]
    exact qA0_identity g G p
  rw [B,div_one] at R
  exact R

lemma angle_rho0_actual(g:ℝ)(G:0<g)(p:Point):nq0 g qB p=0:=by
  have A:|(0:ℝ)/g|<π:=by simp [Real.pi_pos]
  unfold nq0
  rw [q0_at]
  have R:angleB g 0 p=(sourceI 2 g 0:ℂ)/(sourceI 1 g 0:ℂ):=by
    simpa only [zero_div] using angleB_actual g 0 p G A
  change angleB g 0 p=0
  rw [R]
  have E:sourceI 2 g 0=0:=by
    rw [actual_tilted_Bessel _ _ _ (by simp [Real.pi_pos])]
    simp [normalized,factor]
  rw [E,Complex.ofReal_zero,zero_div]

#print axioms normalizedExpansion
#print axioms angle_r0_actual
end AdS5CFT4.Localization.CurvatureNotebookBessel
