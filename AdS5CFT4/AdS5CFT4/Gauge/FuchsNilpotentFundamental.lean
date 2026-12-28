import AdS5CFT4.Gauge.FuchsTaylorSolution
import Mathlib.Analysis.Normed.Operator.Bilinear
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Filter
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
def nilpotentAd(A N:End E):End (End E):=
  ContinuousLinearMap.compL ℂ E E E A-(ContinuousLinearMap.compL ℂ E E E).flip N
theorem nilpotent_ad_read(A N X:End E)(v:E):nilpotentAd A N X v=A (X v)-X (N v):=rfl
theorem nilpotent_ad_analytic{A:ℝ→End E}{r:ℝ}(H:AnalyticAt ℝ A r)(N:End E):
    AnalyticAt ℝ (fun t=>nilpotentAd (A t) N) r:=by
  unfold nilpotentAd
  exact (((ContinuousLinearMap.compL ℂ E E E).restrictScalars ℝ).analyticAt _ |>.comp H).sub analyticAt_const
theorem nilpotent_ad_cube(N:End E)(H:∀v:E,N (N v)=0)(X:End E):
    nilpotentAd N N (nilpotentAd N N (nilpotentAd N N X))=0:=by
  apply ContinuousLinearMap.ext;intro v
  simp [nilpotent_ad_read,map_sub,H] <;>abel
theorem nilpotent_ad_shift(N:End E)(H:∀v:E,N (N v)=0)(n:ℕ)(hn:1≤n):
    IsUnit (shift (nilpotentAd N N) n):=by
  let R:=nilpotentAd N N
  have n0:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have Z(X:End E)(Z:shift R n X=0):X=0:=by
    change (n:ℂ) • X-R X=0 at Z
    have V:(n:ℂ) • X=R X:=sub_eq_zero.mp Z
    have V2:R (R X)=(n:ℂ)^2 • X:=by
      calc
        _=R ((n:ℂ) • X):=congrArg R V.symm
        _=(n:ℂ) • R X:=map_smul R _ _
        _=(n:ℂ) • ((n:ℂ) • X):=congrArg (fun W:End E=>(n:ℂ) • W) V.symm
        _=_:=by rw [smul_smul,pow_two]
    have V3:R (R (R X))=(n:ℂ)^3 • X:=by
      calc
        _=R ((n:ℂ)^2 • X):=congrArg R V2
        _=(n:ℂ)^2 • R X:=map_smul R _ _
        _=(n:ℂ)^2 • ((n:ℂ) • X):=congrArg (fun W:End E=>(n:ℂ)^2 • W) V.symm
        _=_:=by rw [smul_smul]; congr 1 <;> ring
    have X0:(n:ℂ)^3 • X=0:=V3.symm.trans (nilpotent_ad_cube N H X)
    exact (smul_eq_zero.mp X0).resolve_left (pow_ne_zero _ n0)
  apply end_unit_of_injective
  intro X Y XY
  exact sub_eq_zero.mp (Z (X-Y) (by rw [map_sub,XY,sub_self]))
theorem actual_nilpotent_fundamental{A:ℝ→End E}(H:AnalyticAt ℝ A 0)(N:∀v:E,A 0 (A 0 v)=0):
    ∃Y dY:ℝ→End E,AnalyticAt ℝ Y 0∧Y 0=1∧∃δ>0,
      ∀t:ℝ,‖t‖<δ→HasDerivAt Y (dY t) t∧t • dY t=(A t).comp (Y t)-(Y t).comp (A 0):=by
  let B:=fun t:ℝ=>nilpotentAd (A t) (A 0)
  have B0:B 0 1=0:=by apply ContinuousLinearMap.ext;intro v;simp [B,nilpotent_ad_read]
  obtain ⟨Y,dY,YA,Y0,δ,dp,J⟩:=actual_fuchs_analytic_solution (nilpotent_ad_analytic H (A 0))
    (fun n hn=>nilpotent_ad_shift (A 0) N n hn) (1:End E) B0
  refine ⟨Y,dY,YA,Y0,δ,dp,?_⟩
  intro t T
  have K:=J t T
  refine ⟨K.1,?_⟩
  have L:t • dY t=nilpotentAd (A t) (A 0) (Y t):=by simpa only [zero_add] using K.2
  apply ContinuousLinearMap.ext;intro v;rw [L,nilpotent_ad_read];rfl
#print axioms nilpotent_ad_cube
#print axioms actual_nilpotent_fundamental
end AdS5CFT4.Gauge.FuchsTaylor
