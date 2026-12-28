import AdS5CFT4.SUSY.FullMixedStableSimpleRoot
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.SpecificLimits.Basic
/-! The original positive measured Fock Gram implies real
eigenvalues at each stable integer rank, not an assumed
Euclidean Gram on a redundant trace list. The actual stable
family also has a continuous characteristic evaluation in
its inverse-rank parameter, from its genuine finite matrix. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Filter Polynomial
open scoped Classical Topology

theorem physical_root_real {K L N m:ℕ}(r:m+2≤N)(h:LPair K L→LPair K L→ℂ)(hh:spinHerm h)
    (e:ℂ)(R:(stableFamily (m:=m) h ((N:ℂ)⁻¹)).charpoly.IsRoot e):e.im=0 :=by
  obtain ⟨v,V⟩:=((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr R).exists_hasEigenvector
  have Ev:stableFamily h ((N:ℂ)⁻¹) v=e • v:=Module.End.mem_eigenspace_iff.mp V.1
  let x:=stableReadAt r v
  have X:x≠0:=by
    intro H
    apply V.2
    apply stable_read_injective r
    rw [map_zero]
    exact H
  have EX:H h x=e • x:=by
    rw [show x=stableReadAt r v from rfl,←actual_stable_rank_action r h v]
    change stableReadAt r (stableFamily h ((N:ℂ)⁻¹) v)=e • stableReadAt r v
    rw [Ev,map_smul]
  have A:=actual_H_adjoint h hh x x
  change gram (H h x) x=gram x (H h x) at A
  rw [EX,gram_smul_left,gram_smul_right] at A
  have G:gram x x≠0:=by
    intro Z
    have P:=gram_positive x X
    rw [Z,Complex.zero_re] at P
    exact (lt_irrefl 0) P
  have I:star e=e:=mul_right_cancel₀ G A
  have E:=congrArg Complex.im I
  simp only [Complex.star_def,Complex.conj_im] at E
  linarith

theorem continuous_family_eval {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(z:ℂ):
    Continuous (fun t:ℂ=>(stableFamily (m:=m) h t).charpoly.eval z):=by
  classical
  let b:=Module.Free.chooseBasis ℂ (StableQuot K L m)
  simp_rw [←LinearMap.charpoly_toMatrix _ b,Matrix.eval_charpoly,stableFamily,map_add,map_smul]
  exact (continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const))).matrix_det

def rankSequence (m n:ℕ):ℂ:=(((m+2+n:ℕ):ℂ))⁻¹
theorem rankSequence_limit (m:ℕ):Tendsto (rankSequence m) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>((m+2+n:ℕ):ℝ)) atTop atTop:=by
    simpa only [Nat.cast_add,add_assoc,add_comm,add_left_comm] using
      (tendsto_atTop_add_const_right atTop ((m+2:ℕ):ℝ) tendsto_natCast_atTop_atTop)
  have T:=(Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp
    (tendsto_inv_atTop_zero.comp H)
  change Tendsto (fun n:ℕ=>(((m+2+n:ℕ):ℂ))⁻¹) atTop (𝓝 0)
  simpa [Function.comp_def,Complex.ofReal_inv,Nat.cast_add] using T

theorem physical_eval_limit {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(z:ℂ):
    Tendsto (fun n:ℕ=>(stableFamily (m:=m) h (rankSequence m n)).charpoly.eval z)
      atTop (𝓝 ((stablePlanarH (m:=m) h).charpoly.eval z)):=by
  have H:=((continuous_family_eval (m:=m) h z).continuousAt (x:=0)).tendsto.comp (rankSequence_limit m)
  simpa [stableFamily,Function.comp_def] using H

#print axioms physical_root_real
#print axioms continuous_family_eval
#print axioms physical_eval_limit
end AdS5CFT4.SUSY.FullMixed
