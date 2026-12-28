import AdS5CFT4.Protected.QuadraticTraceSplit
import AdS5CFT4.Protected.PlanarTraceLimit
import AdS4CFT3.M2ActualProtectedTraceHermitianRestriction
import AdS4CFT3.M2ActualProtectedDiagonalPowerTraces
import Mathlib.GroupTheory.Perm.Fin

/-! # The leading norm of a genuine single matrix trace
A single closed color loop really is Tr(Z^J) at *all* complex matrices, not
only when diagonal. Via polynomial separation from Hermitians this holds even
at nondiagonalizable matrices with repeated eigenvalues. We can therefore
use the measured large-N permutation metric on this actual observable. -/
noncomputable section
namespace AdS5CFT4.Protected.TraceSplit
open MvPolynomial Finset Filter Matrix
open scoped Classical Topology
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (readMatrix Mat contract actual_trace_eval contract_similarity)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open AdS4CFT3.M2ActualProtectedDiagonalPowerTraces (cycle_contract)
open AdS4CFT3.M2AllRankTraceGram (blockTrace)

theorem eval_tr (N k : ℕ) (A : Mat N) :
    eval (readMatrix A) (tr N k) = (A^k).trace := by
  let e := eval (readMatrix A)
  have h : (e.mapMatrix (mat N))=A := by ext i j; simp [e,mat,readMatrix]
  change e ((mat N^k).trace)=(A^k).trace
  rw [AddMonoidHom.map_trace]
  change (e.mapMatrix (mat N^k)).trace=_
  rw [map_pow,h]

theorem literal_cycle (N k : ℕ) (hk : 0<k) :
    tr N k = literalTrace (finRotate k) := by
  obtain ⟨d,rfl⟩ : ∃ d, k=d+1 := ⟨k-1, by omega⟩
  apply sub_eq_zero.mp
  apply hermitian_polynomial_separates
  intro A ha
  let U := ha.eigenvectorUnitary
  let v : Fin N→ℂ := Complex.ofReal ∘ ha.eigenvalues
  have hs : A=(U:Mat N)*diagonal v*star (U:Mat N) := by
    rw [ha.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
  have hv : star (U:Mat N)*(U:Mat N)=1 := Unitary.coe_star_mul_self U
  rw [map_sub,sub_eq_zero, eval_tr,actual_trace_eval,hs,
      contract_similarity _ _ _ _ hv,cycle_contract,Matrix.trace_mul_pow_comm,
      ← Matrix.mul_assoc,hv,one_mul]
  simp [Matrix.diagonal_pow]

theorem leading_single (k : ℕ) (hk : 2≤k) :
    Planar.leadingCount (finRotate k) (finRotate k)=k := by
  rw [Planar.leading_self,cycleType_finRotate_of_le hk]
  simp

theorem normalized_single (k : ℕ) (hk : 2≤k) :
    Tendsto (fun N => Gaussian.inner (tr N k) (tr N k)/(N:ℂ)^k) atTop (𝓝 (k:ℂ)) := by
  have H := Planar.normalized_pair (finRotate k) (finRotate k)
  rw [leading_single k hk] at H
  apply H.congr
  intro N
  rw [literal_cycle N k (by omega)]

theorem split_lower_order (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun N => Gaussian.inner (tr N (a+b)) (tr N a*tr N b)/(N:ℂ)^(a+b+1))
      atTop (𝓝 0) := by
  let s := finRotate (a+b)
  let t := blockTrace (finRotate a) (finRotate b)
  have q := (Planar.normalized_pair s t).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ))
  simp only [mul_zero] at q
  apply q.congr
  intro N
  change Gaussian.inner (literalTrace (N:=N) (finRotate (a+b)))
    (literalTrace (blockTrace (finRotate a) (finRotate b))) / (N:ℂ)^(a+b) * (N:ℂ)⁻¹ = _
  rw [literal_cycle N (a+b) (by omega),literal_cycle N a ha,literal_cycle N b hb,
    AdS4CFT3.M2ActualProtectedDiagonalBlockProduct.literal_block_product,pow_succ,
    ←div_div,div_eq_mul_inv _ (N:ℂ)]

end AdS5CFT4.Protected.TraceSplit
#print axioms AdS5CFT4.Protected.TraceSplit.literal_cycle
#print axioms AdS5CFT4.Protected.TraceSplit.normalized_single
#print axioms AdS5CFT4.Protected.TraceSplit.split_lower_order
