import AdS5CFT4.Perturbative.QSCAnalyticParameterData
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Real infinite Laurent trial functions, not an
assumed analytic object. A uniformly summable radius-R
envelope R>1 controls the actual coefficients on a
compact parameter family; the resulting original
Zhukovsky P source is jointly continuous on the closed
disk and holomorphic on its interior. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Metric Filter
open scoped Topology

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def actualLaurentTail(c:E  →  Fin 4  →  ℕ  →  ℂ)(x:E)(a:Fin 4)(w:ℂ):ℂ:=
  ∑'n,c x a n*w^n

theorem laurent_tail_major(c:E  →  Fin 4  →  ℕ  →  ℂ)(R:ℝ)(R0:0<R)(M:ℕ  →  ℝ)
    (B:∀x a n,‖c x a n‖≤M n)(x:E)(a:Fin 4)(n:ℕ)(w:ℂ)(W:‖w‖≤R):
    ‖c x a n*w^n‖≤M n*R^n:=by
  rw [norm_mul,norm_pow]
  exact mul_le_mul (B x a n) (pow_le_pow_left₀ (norm_nonneg _) W _) (by positivity)
    ((norm_nonneg _).trans (B x a n))

theorem laurent_tail_joint(c:E  →  Fin 4  →  ℕ  →  ℂ)(R:ℝ)(R0:0<R)(M:ℕ  →  ℝ)
    (C:∀a n,Continuous (fun x => c x a n))(B:∀x a n,‖c x a n‖≤M n)
    (S:Summable (fun n => M n*R^n))(a:Fin 4):
    ContinuousOn (fun q:E × ℂ => actualLaurentTail c q.1 a q.2) (paramDisk E R):=by
  let f:ℕ  →  E × ℂ  →  ℂ:=fun n q => c q.1 a n*q.2^n
  have F(n:ℕ):Continuous (f n):=((C a n).comp continuous_fst).mul (continuous_snd.pow n)
  have A:∀n,∀q∈paramDisk E R,‖f n q‖≤M n*R^n:=by
    intro n q Q
    exact laurent_tail_major c R R0 M B q.1 a n q.2 (by simpa [mem_closedBall,dist_eq_norm] using Q.2)
  exact continuousOn_tsum (fun n => (F n).continuousOn) S A

theorem laurent_tail_analytic(c:E  →  Fin 4  →  ℕ  →  ℂ)(R:ℝ)(R0:0<R)(M:ℕ  →  ℝ)
    (B:∀x a n,‖c x a n‖≤M n)(S:Summable (fun n => M n*R^n))(x:E)(a:Fin 4)
    (w:ℂ)(W:‖w‖<R):AnalyticAt ℂ (actualLaurentTail c x a) w:=by
  let f:ℕ  →  ℂ  →  ℂ:=fun n z => c x a n*z^n
  have F(n:ℕ):Differentiable ℂ (f n):=(differentiable_const _).mul (differentiable_id.pow n)
  have A:∀n,∀z∈ball (0:ℂ) R,‖f n z‖≤M n*R^n:=by
    intro n z Z
    exact laurent_tail_major c R R0 M B x a n z (by simpa [mem_ball,dist_eq_norm] using (mem_ball.mp Z).le)
  have H:DifferentiableOn ℂ (fun z => ∑'n,f n z) (ball 0 R):=
    Complex.differentiableOn_tsum_of_summable_norm S (fun n=>(F n).differentiableOn) isOpen_ball A
  exact H.analyticAt (isOpen_ball.mem_nhds (by simpa [mem_ball,dist_eq_norm] using W : w∈ball (0:ℂ) R))

def actualInfiniteLaurent(g d:ℝ)(c:ℕ → ℂ)(a:Fin 4)(w:ℂ):ℂ:=
  (g:ℂ)^(-kinMInt a)*kinInputA d a+w*(∑'n,c n*w^n)

theorem actualInfiniteLaurent_leading(g d:ℝ)(G:0<g)(c:ℕ → ℂ)(a:Fin 4):
    (g:ℂ)^(kinMInt a)*actualInfiniteLaurent g d c a 0=kinInputA d a:=by
  unfold actualInfiniteLaurent
  rw [zero_mul,add_zero,←mul_assoc,←zpow_add₀ (Complex.ofReal_ne_zero.mpr G.ne'),add_neg_cancel,zpow_zero,one_mul]

def infiniteLaurentFamily(g d:E  →  ℝ)(G:Continuous g)(D:Continuous d)
    (gp:∀x,0<g x)(dl:∀x,4<d x)(dh:∀x,d x<5)(R:ℝ)(R1:1<R)
    (c:E  →  Fin 4  →  ℕ  →  ℂ)(C:∀a n,Continuous (fun x => c x a n))
    (M:ℕ  →  ℝ)(B:∀x a n,‖c x a n‖≤M n)(S:Summable (fun n => M n*R^n)):AnalyticTrialFamily E where
  g:=g
  d:=d
  gCont:=G
  dCont:=D
  gPos:=gp
  dLow:=dl
  dHigh:=dh
  radius:=R
  radiusOne:=R1
  f:=fun x a => actualInfiniteLaurent (g x) (d x) (c x a) a
  fCont:=by
    intro a
    have gC:Continuous (fun q:E × ℂ => (g q.1:ℂ)):=Complex.continuous_ofReal.comp (G.comp continuous_fst)
    have A:=gC.zpow₀ (-kinMInt a) (fun q => Or.inl (ofReal_ne_zero.mpr (gp q.1).ne'))
    have L:Continuous (fun q:E × ℂ => kinInputA (d q.1) a):=(kinInputA_cont a).comp (D.comp continuous_fst)
    have F:=laurent_tail_joint c R (by linarith) M C B S a
    exact (A.mul L).continuousOn.add (continuous_snd.continuousOn.mul F)
  fAnalytic:=by
    intro x a w W
    have A:=laurent_tail_analytic c R (by linarith) M B S x a w W
    exact analyticAt_const.add (analyticAt_id.mul A)
  fLeading:=fun x a => actualInfiniteLaurent_leading _ _ (gp x) _ _

#print axioms laurent_tail_joint
#print axioms laurent_tail_analytic
#print axioms infiniteLaurentFamily
end AdS5CFT4.Perturbative.QSC.MixedQ
