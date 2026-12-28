import AdS5CFT4.SUSY.CurvedWeylPath
import AdS5CFT4.SUSY.CurvedWeylGradNormJet
/-! Local curved Euler Wess-Zumino transgression with explicit
actual total divergences. The only differential geometric inputs
not reconstructed here are the usual contracted Bianchi and
covariant scalar-Hessian commutator on the original curved
metric, as specified by true derivative jets. No global vanishing
of the boundary flux or interacting quantum anomaly asserted. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
def EinsteinGrad(R:M)(v:Vec):ℝ:=mixedHess v R-box R*minkNorm v/2
lemma actual_G_dot(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η):
 dotCurrent (EinsteinUp g) T x=EinsteinGrad (ric g x) (T.d x):=by
 rw [dot_expand]
 simp_rw [actual_EinsteinUp g x base]
 simp [EinsteinGrad,mixedHess,box,minkNorm,Fin.sum_univ_succ,flat,δ,sign]
 ring
lemma actual_V_dot(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η)(normal:metricPart g x=0):
 dotCurrent (HessDiffUp g T) T x=
 mixedHess (T.d x) (T.h x)-minkNorm (T.d x)*box (T.h x):=by
 rw [dot_expand]
 simp_rw [actual_HessDiffUp g T x normal base]
 simp [mixedHess,box,minkNorm,Fin.sum_univ_succ,flat,δ,sign]
 ring
lemma actual_W_dot(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η):
 dotCurrent (GradNormUp g T) T x=(minkNorm (T.d x))^2:=by
 rw [dot_expand]
 simp_rw [actual_GradNormUp g T x base]
 simp [minkNorm,Fin.sum_univ_succ,flat,δ,sign]
 ring
def τCurrent(F:TensorField)(T:Scalar4)(y:Vec):Vec:=fun i=>T.field y*vecCurrent F T y i
theorem actual_weighted_covDiv(g:Metric)(T:Scalar4)(F:TensorField)(x:Vec)
 (normal:metricPart g x=0)(d:M)(J:TensorJetAt F x d):
 covDiv g (τCurrent F T) x=dotCurrent F T x+T.field x*covDiv g (vecCurrent F T) x:=by
 rw [actual_normal_div g _ x normal,actual_normal_div g _ x normal]
 exact actual_tau_current_div F T x d J
def localWZ(g:Metric)(T:Scalar4)(x:Vec):ℝ:=
 T.field x*physicalDensity g x+4*EinsteinGrad (ric g x) (T.d x)-
 4*minkNorm (T.d x)*box (T.h x)+2*(minkNorm (T.d x))^2
/-- Real original Euler path integral equals the standard local
KS curved Euler WZ density plus four *actual covariant* total
divergence terms. A boundary-integrable setting may drop them
only if the corresponding fluxes vanish. Overall anomaly
coefficient −Δa/(16π²) is the physical anomaly input. -/
theorem actual_curved_WZ(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(T:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)
 (sym:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
 (mixed:∀a b i j,metricSecond g x a b i j=metricSecond g x b a i j)
 (dG dV:M)(JG:TensorJetAt (EinsteinUp g) x dG)(JV:TensorJetAt (HessDiffUp g T) x dV)
 (B:∀j:Ix,∑i:Ix,dG i j=0)
 (C:∀j:Ix,∑i:Ix,dV i j=∑k:Ix,sign j*sign k*ric g x j k*T.d x k):
 pathDensityIntegral g T x=localWZ g T x
 -4*covDiv g (τCurrent (EinsteinUp g) T) x
 -(8/3)*covDiv g (τCurrent (HessDiffUp g T) T) x
 -2*covDiv g (τCurrent (GradNormUp g T) T) x
 +(4/3)*covDiv g (vecCurrent (GradNormUp g T) T) x:=by
 rw [physical_path_integral g hg hg2 T x normal base sym mixed,
  actual_weighted_covDiv g T _ x normal dG JG,
  actual_weighted_covDiv g T _ x normal dV JV,
  actual_weighted_covDiv g T _ x normal _ (actual_W_jet g hg T x base normal),
  actual_G_div g T x base normal dG JG B,
  actual_V_div g T x base normal dV JV C,
  actual_W_div g hg T x base normal,
  actual_G_dot g T x base,actual_V_dot g T x base normal,actual_W_dot g T x base]
 unfold localWZ
 ring
#print axioms actual_weighted_covDiv
#print axioms actual_curved_WZ
end AdS5CFT4.SUSY.CurvedWeyl
