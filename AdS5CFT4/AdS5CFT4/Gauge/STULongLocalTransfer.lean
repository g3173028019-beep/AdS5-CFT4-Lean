import AdS5CFT4.Gauge.STULongPhysicalLinear
import AdS5CFT4.Gauge.STULongComplexFrequency
import Mathlib.Topology.Instances.Matrix
/-! A finite nonzero radial interval of the actual unequal-charge
longitudinal equations has an invertible physical transfer matrix,
not merely a pointwise algebraic inverse. The genuine local
solutions of every unit basis vector are brought onto a common
interval, then linearity constructs the solution for arbitrary
state data. Singular endpoints are not included. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Matrix Filter Set AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
def transferOf(u:Fin 15→ℝ→State15)(r:ℝ):Matrix (Fin 15) (Fin 15) ℂ:=fun i j=>u j r i
def transferApply(u:Fin 15→ℝ→State15)(a:State15)(r:ℝ):State15:=∑j:Fin 15,a j • u j r
theorem transfer_initial(u:Fin 15→ℝ→State15)(r:ℝ)(J:∀j,u j r=stdVec j):
    transferOf u r=1:=by
  ext i j
  simp [transferOf,J,stdVec,Matrix.one_apply,Pi.single_apply,eq_comm]
theorem transfer_evolve{Q:Charge}{h:ℝ}(qp:∀i,0≤Q i)(s k:ℂ)(u:Fin 15→ℝ→State15)(a:State15)(r:ℝ)
    (J:∀j,HasDerivAt (u j) (physSlope Q h qp s k (r,u j r)) r):
    HasDerivAt (transferApply u a) (physSlope Q h qp s k (r,transferApply u a r)) r:=by
  unfold transferApply
  have E:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(J j).const_smul (a j))
  apply E.congr_deriv
  change (∑j:Fin 15,a j • physLin Q h qp s k r (u j r))=
    physLin Q h qp s k r (∑j:Fin 15,a j • u j r)
  simp [map_sum,map_smul]
theorem transfer_matches_matrix(u:Fin 15→ℝ→State15)(a:State15)(r:ℝ):
    transferApply u a r=transferOf u r *ᵥ a:=by
  ext i
  simp only [transferApply,transferOf,Matrix.mulVec, dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro j hj;ring
theorem determinant_nonzero_band {n:Type} [Fintype n] [DecidableEq n]
    (A:ℝ→Matrix n n ℂ)(r:ℝ)(C:ContinuousAt A r)(F:A r=1):
    ∃d>0,∀t∈Metric.ball r d,(A t).det≠0:=by
  have D:Continuous (fun A:Matrix n n ℂ=>A.det):=
    (continuous_id : Continuous (id : Matrix n n ℂ→Matrix n n ℂ)).matrix_det
  have CD:ContinuousAt (fun t=>(A t).det) r:=D.continuousAt.comp C
  have Z:(A r).det≠0:=by rw [F,Matrix.det_one];norm_num
  exact Metric.mem_nhds_iff.mp (CD.eventually_ne Z)
theorem actual_transfer_from_basis{Q:Charge}{h r:ℝ}(qp:∀i,0≤Q i)(s k:ℂ)
    (X:∀j:Fin 15,∃u:ℝ→State15,u r=stdVec j∧∃ε>0,ε<r-h∧∀t∈Ioo (r-ε) (r+ε),
        HasDerivAt u (physSlope Q h qp s k (t,u t)) t):
    ∃u:Fin 15→ℝ→State15, ∃ε>0,ε<r-h∧transferOf u r=1∧
      ∀t∈Ioo (r-ε) (r+ε),(transferOf u t).det≠0∧
        ∀a:State15,HasDerivAt (transferApply u a) (physSlope Q h qp s k (t,transferApply u a t)) t:=by
  classical
  choose u U ε ep eh J using X
  let δ:ℝ:=Finset.univ.inf' Finset.univ_nonempty ε
  have dp:0<δ:=by
    dsimp [δ]
    rw [Finset.lt_inf'_iff]
    exact fun i _=>ep i
  have DE (j:Fin 15):δ≤ε j:=Finset.inf'_le _ (Finset.mem_univ j)
  have dh:δ<r-h:=(DE 0).trans_lt (eh 0)
  have F:transferOf u r=1:=transfer_initial u r U
  have C:ContinuousAt (transferOf u) r:=by
    apply continuousAt_pi.mpr;intro i
    apply continuousAt_pi.mpr;intro j
    exact (hasDerivAt_pi.mp (J j r (by constructor <;>linarith [ep j])) i).continuousAt
  obtain ⟨d,dp',DN⟩:=determinant_nonzero_band (transferOf u) r C F
  let e:=min δ d
  refine ⟨u,e,lt_min dp dp',(min_le_left ..).trans_lt dh,F,?_⟩
  intro t ht
  have H:∀j,HasDerivAt (u j) (physSlope Q h qp s k (t,u j t)) t:=by
    intro j
    have lt':e≤ε j:=(min_le_left ..).trans (DE j)
    exact J j t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨DN t ?_,fun a=>transfer_evolve qp _ _ u a t H⟩
  have ed:e≤d:=min_le_right ..
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;>linarith [ht.1,ht.2]
theorem actual_local_transfer{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s k:ℝ)(hk:k≠0):
    ∃u:Fin 15→ℝ→State15, ∃ε>0,ε<r-h∧transferOf u r=1∧
      ∀t∈Ioo (r-ε) (r+ε),(transferOf u t).det≠0∧
        ∀a:State15,HasDerivAt (transferApply u a) (physSlope Q h qp (s:ℂ) (k:ℂ) (t,transferApply u a t)) t:=
  actual_transfer_from_basis qp (s:ℂ) (k:ℂ) (fun j=>actual_local_STU_state hp hr qp temp s k hk (stdVec j))
theorem actual_complex_transfer{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0):
    ∃u:Fin 15→ℝ→State15, ∃ε>0,ε<r-h∧transferOf u r=1∧
      ∀t∈Ioo (r-ε) (r+ε),(transferOf u t).det≠0∧
        ∀a:State15,HasDerivAt (transferApply u a) (physSlope Q h qp s (k:ℂ) (t,transferApply u a t)) t:=
  actual_transfer_from_basis qp s (k:ℂ) (fun j=>actual_complex_local_state hp hr qp temp s k hk hs (stdVec j))
#print axioms actual_complex_transfer
#print axioms actual_local_transfer
#print axioms transfer_matches_matrix
end AdS5CFT4.Gauge.STULongDual
