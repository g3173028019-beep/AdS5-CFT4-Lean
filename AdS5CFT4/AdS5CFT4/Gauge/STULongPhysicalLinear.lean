import AdS5CFT4.Gauge.STULongStateLinearity
import AdS5CFT4.Gauge.STULongExteriorExistence
/-! Exact original constrained radial vector field represented
by its complex-linear map. No model fit or artificial truncation
of the matter/metric mixing is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def physLin(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ):State15→ₗ[ℂ]State15:=
  stateLin (safeBase Q (horizonM Q h) qp r) (physicalBGJet Q (horizonM Q h) r) (actualMatter Q (horizonM Q h) r)
    (matterLogD Q (horizonM Q h) r) (fun i=>axionLogD Q (horizonM Q h) i r) s k
theorem physLin_apply(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ)(a:State15):
    physLin Q h qp s k r a=physSlope Q h qp s k (r,a):=rfl
def stdVec(j:Fin 15):State15:=Pi.single j 1
theorem unit_vec_sum(a:State15): (∑j:Fin 15,a j • stdVec j)=a:=by
  classical
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stdVec,Pi.single_apply]
  rw [Finset.sum_eq_single i] <;>simp_all
theorem actual_phys_matrix(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ)(a:State15)(i:Fin 15):
    physSlope Q h qp s k (r,a) i=
      ∑j:Fin 15,a j*physSlope Q h qp s k (r,stdVec j) i:=by
  let A:=physLin Q h qp s k r
  change A a i=_
  have E:=congrArg A (unit_vec_sum a)
  rw [map_sum] at E
  simp only [map_smul] at E
  have H:=congrArg (fun v:State15=>v i) E
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  exact H.symm
#print axioms actual_phys_matrix
end AdS5CFT4.Gauge.STULongDual
