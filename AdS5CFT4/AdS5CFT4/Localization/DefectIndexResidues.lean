import Mathlib
import Mathlib.LinearAlgebra.Lagrange
/-! # Finite-rank cancellation of the remaining Cardy residue sum
The unshifted denominator in 2306.05463 Eq.3.34 does NOT individually
tend to one. The full sum over defect residues does, for distinct
nonzero exponentiated scaled holonomies. This is a finite-rank
identity, including all the order-one denominator factors, before
taking the large-rank limit. It is a Lagrange interpolation of the
constant polynomial at zero; no assumption of thermal saddle dominance.
-/
open Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexResidues
def weight {N:ℕ}(x:Fin (N+1)→ℂ)(i:Fin (N+1)):ℂ:=
  ∏j∈univ.erase i,(1-x i/x j)⁻¹
theorem weights {N:ℕ}(x:Fin (N+1)→ℂ)(H:Function.Injective x)
    (Z:∀i,x i≠0):(∑i,weight x i)=1:=by
  have E:=congrArg (Polynomial.evalRingHom (0:ℂ))
    (Lagrange.sum_basis (s:=univ) (v:=x) H.injOn Finset.univ_nonempty)
  rw [map_sum,map_one] at E
  change (∑i:Fin (N+1),(Lagrange.basis univ x i).eval 0)=1 at E
  rw [←E]
  apply sum_congr rfl;intro i _
  unfold weight Lagrange.basis
  rw [Polynomial.eval_prod]
  apply prod_congr rfl;intro j J
  have A:i≠j:=(mem_erase.mp J).1.symm
  have B:x i-x j≠0:=sub_ne_zero.mpr (H.ne A)
  have K:1-x i/x j≠0:=by
    intro K
    have Q:x i/x j=1:=by linear_combination -K
    exact B (sub_eq_zero.mpr (by simpa using (div_eq_iff (Z j)).mp Q))
  simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,zero_sub]
  have T:1-x i/x j= -(x i-x j)/x j:=by field_simp [Z j] <;>ring
  rw [T]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  ring
theorem normalized_limit {α:Type*}{l:Filter α}{N:ℕ}
    (x:Fin (N+1)→ℂ)(H:Function.Injective x)(Z:∀i,x i≠0)
    (K:α→Fin (N+1)→Fin (N+1)→ℂ)
    (L:∀i j, j≠i →Tendsto (fun a ↦K a i j) l (𝓝 ((1-x i/x j)⁻¹))):
    Tendsto (fun a ↦∑i,∏j∈univ.erase i,K a i j) l (𝓝 1):=by
  rw [←weights x H Z]
  exact tendsto_finsetSum _ (fun i _ ↦tendsto_finsetProd _ (fun j J ↦L i j (mem_erase.mp J).1))
#print axioms weights
#print axioms normalized_limit
end AdS5CFT4.Localization.DefectIndexResidues
