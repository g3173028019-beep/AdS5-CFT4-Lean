import AdS5CFT4.Gauge.FLRWRicci
/-! Actual scalar conformal wave on the verified proper-time FLRW
metric. The curvature term is the true Ricci contraction, not an
arbitrary time-dependent mass. For the conformal scalar in 4d the
chosen classical coupling is R/6; no interacting quantum dynamics
or state construction is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear (shift actualGamma coordinateRicci)
open AdS5CFT4.Gauge.IIBLinear.GL.Static (diag_inv)

def scalarPart(F:X4→ℝ)(x:X4)(i:Ix4):ℝ:=deriv (fun t=>F (shift x i t)) 0
def scalarSecond(F:X4→ℝ)(x:X4)(i j:Ix4):ℝ:=scalarPart (fun y=>scalarPart F y j) x i

def actualScalarR(a:ℝ→ℝ)(x:X4):ℝ:=
  ∑i:Ix4, ∑j:Ix4,(frwMetric a x)⁻¹ i j*coordinateRicci (frwMetric a) x i j

theorem actual_scalar_curvature {a v:ℝ→ℝ}(ap:∀t,a t≠0)(da:∀t,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(dv:HasDerivAt v w (x 0)):
    actualScalarR a x=6*(w/a (x 0)+(v (x 0)/a (x 0))^2):=by
  unfold actualScalarR
  have ID:∀i:Ix4,(∑j:Ix4,(frwMetric a x)⁻¹ i j*coordinateRicci (frwMetric a) x i j)=
      mixedRicciModel (a (x 0)) (v (x 0)) w i:=by
    intro i
    have E:=true_frw_mixed_ricci ap da dv i i
    simp only [if_true] at E
    rw [←E]
    apply Finset.sum_congr rfl
    intro j _
    rw [true_frw_ricci ap da dv i j,true_frw_ricci ap da dv j i]
    have S:ricciModel (a (x 0)) (v (x 0)) w i j=
      ricciModel (a (x 0)) (v (x 0)) w j i:=by
      by_cases h:i=j
      · subst j;rfl
      · simp [ricciModel,h,Ne.symm h,eq_comm,and_comm]
    rw [S]
  simp_rw [ID]
  exact measured_scalar _ _ _

def originalConformalWave(a:ℝ→ℝ)(F:X4→ℝ)(x:X4):ℝ:=
  (∑i:Ix4,∑j:Ix4,(frwMetric a x)⁻¹ i j*
    (scalarSecond F x i j-∑k:Ix4,actualGamma (frwMetric a) x k i j*scalarPart F x k))-
    actualScalarR a x/6*F x

theorem actual_conformal_wave {a v:ℝ→ℝ}(ap:∀t,a t≠0)(da:∀t,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(dv:HasDerivAt v w (x 0))(F:X4→ℝ):
    originalConformalWave a F x=
      -scalarSecond F x 0 0-3*(v (x 0)/a (x 0))*scalarPart F x 0+
      (scalarSecond F x 1 1+scalarSecond F x 2 2+scalarSecond F x 3 3)/a (x 0)^2-
      (w/a (x 0)+(v (x 0)/a (x 0))^2)*F x:=by
  have hn(i:Ix4):frwDiag a x i≠0:=by by_cases h:i=0 <;>simp [frwDiag,h,ap]
  have ID:(frwMetric a x)⁻¹=Matrix.diagonal (fun k=>(frwDiag a x k)⁻¹):=
    diag_inv _ _ hn
  unfold originalConformalWave
  rw [actual_scalar_curvature ap da dv,ID]
  simp_rw [true_frw_connection (ap _) (da _)]
  norm_num [Fin.sum_univ_succ,Matrix.diagonal_apply,frwDiag,gammaModel,Hubble] <;>
    field_simp [ap (x 0)] <;>ring

#print axioms actual_scalar_curvature
#print axioms actual_conformal_wave
end AdS5CFT4.Gauge.FLRW
