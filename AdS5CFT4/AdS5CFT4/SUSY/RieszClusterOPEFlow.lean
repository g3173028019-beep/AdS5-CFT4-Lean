import AdS5CFT4.SUSY.RieszSpectralResponse
import Mathlib.Analysis.Complex.RealDeriv
/-! The true cluster total normalized OPE strength is basis independent
even at degeneracy. Its derivative has the two external-source terms
plus the actual marginal resolvent response. The latter only mixes
inside and outside the cluster, so it has no internal crossing pole. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def packetRead(v:J→ℂ)(P:Mat J)(w:J→ℂ):ℂ:=star v ⬝ᵥ (P*ᵥw)

def clusterJet(H C:Mat J)(c:ℂ)(r:ℝ)(v w:J→ℂ):ℂ:=
  packetRead w (projector H c r) v+
  packetRead v ((-(2*Real.pi^2):ℝ) • response H C H c r) v+
  packetRead v (projector H c r) w

def realEntryCLM(i j:J):Mat J→L[ℝ]ℂ:=(entryCLM i j).restrictScalars ℝ

theorem actual_cluster_OPE_derivative(H:ℝ→Mat J)(C:Mat J)(t:ℝ)
    (dH:HasDerivAt H ((-(2*Real.pi^2):ℝ) • C) t)
    (c:ℂ)(r:ℝ)(hr:0≤r)(G₀:contourFree (H t) c r)
    (v:ℝ→J→ℂ)(w:J→ℂ)(dv:∀i,HasDerivAt (fun s=>v s i) (w i) t):
    HasDerivAt (fun s=>weight (H s) c r (v s)) (clusterJet (H t) C c r (v t) w) t:=by
  let D:=(-(2*Real.pi^2):ℝ) • response (H t) C (H t) c r
  have M:=actual_marginal_projector H t C dH c r hr G₀
  have E(i j:J):HasDerivAt (fun s=>projector (H s) c r i j) (D i j) t:=
    (realEntryCLM i j).hasFDerivAt.comp_hasDerivAt t M
  have V(i:J):HasDerivAt (fun s=>star (v s i)) (star (w i)) t:=
    (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t (dv i)
  have R(i j:J):HasDerivAt (fun s=>star (v s i)*projector (H s) c r i j*v s j)
    (star (w i)*projector (H t) c r i j*v t j+
      star (v t i)*D i j*v t j+star (v t i)*projector (H t) c r i j*w j) t:=by
    convert ((V i).mul (E i j)).mul (dv j) using 1
    simp only [Pi.mul_apply]
    ring
  have S:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ) (fun j _=>R i j))
  unfold weight clusterJet packetRead
  convert S using 1
  · funext s
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
  · simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_add_distrib,D]
    ring_nf

theorem actual_cluster_real_OPE_flow(H:ℝ→Mat J)(C:Mat J)(t:ℝ)
    (dH:HasDerivAt H ((-(2*Real.pi^2):ℝ) • C) t)(h:(H t).IsHermitian)
    (c:ℂ)(r:ℝ)(hr:0<r)(G₀:contourFree (H t) c r)
    (v:ℝ→J→ℂ)(w:J→ℂ)(dv:∀i,HasDerivAt (fun s=>v s i) (w i) t):
    HasDerivAt (fun s=>(weight (H s) c r (v s)).re)
      (2*(packetRead (v t) (projector (H t) c r) w).re+
      (packetRead (v t) ((-(2*Real.pi^2):ℝ) • response (H t) C (H t) c r) (v t)).re) t:=by
  have L:=actual_cluster_OPE_derivative H C t dH c r hr.le G₀ v w dv
  have E:HasDerivAt (fun s=>(weight (H s) c r (v s)).re)
      (clusterJet (H t) C c r (v t) w).re t:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t L
  have K:star (packetRead (v t) (projector (H t) c r) w)=
      packetRead w (projector (H t) c r) (v t):=
    (actual_selfadjoint h c r hr ((physical_contour_free_iff h c r).mp G₀)).star_dotProduct_mulVec_comm (v t) w
  unfold clusterJet at E
  rw [←K] at E
  convert E using 1
  simp [Complex.star_def]
  ring

#print axioms actual_cluster_OPE_derivative
#print axioms actual_cluster_real_OPE_flow
end AdS5CFT4.SUSY.Riesz
