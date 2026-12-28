import AdS5CFT4.Gauge.STULongParamHorizonCoeff
import AdS5CFT4.Gauge.UniformFamilyPostcompose
/-! Lift the actual finite-dimensional coefficient entries
into one continuous-parameter matrix. This assembly is linear
in the true entries; no independent block or fitted operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Filter AdS5CFT4.Gauge.UniformRadial AdS5CFT4.Gauge.FuchsTaylor
open scoped BigOperators Topology
def scalarMatrix(i j:Fin 15):ℂ→L[ℂ]End State15:=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (fuchsRankOne j (stdVec i))
variable {K:Type*} [TopologicalSpace K] [CompactSpace K]
def scalarMatrixLift(i j:Fin 15):=familyPostCLM (K:=K) (scalarMatrix i j)
theorem scalar_matrix_lift_read(i j:Fin 15)(f:C(K,ℂ))(q:K):
    scalarMatrixLift i j f q=scalarMatrix i j (f q):=rfl
theorem scalar_matrix_read(i j:Fin 15)(c:ℂ)(v:State15):
    scalarMatrix i j c v= (c*v j) • stdVec i:=by
  change c • (v j • stdVec i)=(c*v j) • stdVec i
  exact smul_smul _ _ _
theorem matrix_family_analytic{A:ℝ→K→End State15}
    (H:∀i j:Fin 15,RA (fun t q=>A t q (stdVec j) i)):
    ∃B:ℝ→C(K,End State15),AnalyticAt ℝ B 0∧
      ∀ᶠ t in 𝓝 (0:ℝ),∀q:K,B t q=A t q:=by
  classical
  choose F FA EQ using H
  let B:=fun t=>∑i:Fin 15,∑j:Fin 15,scalarMatrixLift i j (F i j t)
  refine ⟨B,?_,?_⟩
  · unfold B
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((scalarMatrixLift i j).restrictScalars ℝ).analyticAt _ |>.comp (FA i j)
  · have T:∀ᶠ t in 𝓝 (0:ℝ),∀i j:Fin 15,∀q:K,F i j t q=A t q (stdVec j) i:=
      eventually_all.mpr fun i=>eventually_all.mpr fun j=>EQ i j
    filter_upwards [T] with t E q
    apply ContinuousLinearMap.ext
    intro v
    change (∑i:Fin 15,∑j:Fin 15,scalarMatrixLift i j (F i j t)) q v=A t q v
    simp only [ContinuousMap.sum_apply]
    change (ContinuousLinearMap.apply ℂ State15 v) (∑i:Fin 15,∑j:Fin 15,scalarMatrixLift i j (F i j t) q)=_
    simp only [map_sum]
    simp only [scalar_matrix_lift_read]
    change (∑i:Fin 15,∑j:Fin 15,scalarMatrix i j (F i j t q) v)=A t q v
    simp_rw [E,scalar_matrix_read]
    rw [Finset.sum_comm]
    have W(j:Fin 15):(∑i:Fin 15,(A t q (stdVec j) i*v j) • stdVec i)=v j • A t q (stdVec j):=by
      calc
        _ = ∑i:Fin 15,v j • (A t q (stdVec j) i • stdVec i):=by
          apply Finset.sum_congr rfl;intro i hi
          rw [smul_smul,mul_comm]
        _ = v j • (∑i:Fin 15,A t q (stdVec j) i • stdVec i):=(Finset.smul_sum ..).symm
        _ = _:=congrArg (fun x:State15=>v j • x) (unit_vec_sum _)
    simp_rw [W]
    have E:=congrArg (A t q) (unit_vec_sum v)
    simp only [map_sum,map_smul] at E
    exact E
#print axioms matrix_family_analytic
end AdS5CFT4.Gauge.STULongDual
