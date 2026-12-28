import AdS5CFT4.Protected.PlanarMonicCycleShape
import Mathlib.Topology.Instances.Matrix

/-! The actual fixed-charge Gram on distinct trace conjugacy classes
 converges to a strictly positive diagonal metric. This uses measured
 permutation loop integrals, not a large-N single-particle assumption.
 Its inverse is consequently regular for every sufficiently large N. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.TraceSplit (P tr normalized_single)
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.Planar (leadingCount normalized_pair leading_off_class)
open scoped Classical Topology ComplexConjugate
local instance(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def shapeLead{p:ℕ}(s:Shape p):ℂ:=leadingCount (rep s) (rep s)
lemma leading_positive{p:ℕ}(s:Shape p):shapeLead s≠0:=by
 have H:0<leadingCount (rep s) (rep s):=Fintype.card_pos_iff.mpr ⟨⟨1,by simp⟩⟩
 unfold shapeLead
 exact_mod_cast H.ne'

lemma single_leading_exact(p:ℕ)(hp:2≤p):shapeLead (singleShape p)=p:=by
 have H:=normalized_pair (rep (singleShape p)) (rep (singleShape p))
 change Tendsto (fun N:ℕ=>Gaussian.inner (traceOf N (singleShape p)) (traceOf N (singleShape p))/(N:ℂ)^p) atTop (𝓝 (shapeLead (singleShape p))) at H
 simp_rw [traceOf_single _ _ (by omega:0<p)] at H
 exact tendsto_nhds_unique H (normalized_single p hp)

def gramScale(p N:ℕ):Matrix (Shape p) (Shape p) ℂ:=fun i j=>
 Gaussian.inner (traceOf N i) (traceOf N j)/(N:ℂ)^p

def limitGram(p:ℕ):Matrix (Shape p) (Shape p) ℂ:=Matrix.diagonal shapeLead

theorem actual_gram_limit(p:ℕ):Tendsto (gramScale p) atTop (𝓝 (limitGram p)):=by
 apply tendsto_pi_nhds.mpr;intro i
 apply tendsto_pi_nhds.mpr;intro j
 have H:=normalized_pair (rep i) (rep j)
 by_cases e:i=j
 · subst j
   simpa [gramScale,traceOf,limitGram,shapeLead] using H
 · rw [leading_off_class _ _ (different_rep_type e)] at H
   simpa [gramScale,traceOf,limitGram,Matrix.diagonal_apply_ne _ e] using H

lemma lim_det_ne(p:ℕ):(limitGram p).det≠0:=by
 rw [limitGram,Matrix.det_diagonal]
 exact Finset.prod_ne_zero_iff.mpr (fun s _=>leading_positive s)

theorem eventual_gram_invertible(p:ℕ):∀ᶠ N:ℕ in atTop,(gramScale p N).det≠0:=by
 have H:=continuous_id.matrix_det.continuousAt.tendsto.comp (actual_gram_limit p)
 have E:( {0}:Set ℂ)ᶜ∈𝓝 (limitGram p).det:=isOpen_compl_singleton.mem_nhds (lim_det_ne p)
 exact H E

theorem gram_inverse_limit(p:ℕ):Tendsto (fun N=> (gramScale p N)⁻¹) atTop (𝓝 ((limitGram p)⁻¹)):=by
 apply (continuousAt_matrix_inv (limitGram p) _).tendsto.comp (actual_gram_limit p)
 rw [Ring.inverse_eq_inv']
 exact continuousAt_inv₀ (lim_det_ne p)

def dualCoeff(p N:ℕ)(i:Shape p):ℂ:=((gramScale p N)⁻¹) i (singleShape p)

theorem exact_inverse_column(p N:ℕ)(h:(gramScale p N).det≠0)(i:Shape p):
 (∑j:Shape p,gramScale p N i j*dualCoeff p N j)=if i=singleShape p then 1 else 0:=by
 have H:=Matrix.mul_nonsing_inv (gramScale p N) (isUnit_iff_ne_zero.mpr h)
 have E:=congrArg (fun A:Matrix (Shape p) (Shape p) ℂ=>A i (singleShape p)) H
 simpa [Matrix.mul_apply,dualCoeff,Matrix.one_apply] using E

theorem actual_dual_coefficient_limit(p:ℕ)(hp:2≤p):
 Tendsto (fun N=>dualCoeff p N (singleShape p)) atTop (𝓝 ((p:ℂ)⁻¹)):=by
 have H:Continuous (fun A:Matrix (Shape p) (Shape p) ℂ=>A (singleShape p) (singleShape p)):=continuous_apply_apply _ _
 have E:=H.continuousAt.tendsto.comp (gram_inverse_limit p)
 change Tendsto (fun N=>dualCoeff p N (singleShape p)) atTop (𝓝 (((limitGram p)⁻¹) (singleShape p) (singleShape p))) at E
 rw [limitGram,Matrix.inv_diagonal,Matrix.diagonal_apply_eq] at E
 let u:(Shape p→ℂ)ˣ:=⟨shapeLead,fun s=>(shapeLead s)⁻¹,
  by funext s;exact mul_inv_cancel₀ (leading_positive s),by funext s;exact inv_mul_cancel₀ (leading_positive s)⟩
 have R:Ring.inverse (shapeLead:Shape p→ℂ)=fun s=>(shapeLead s)⁻¹:=Ring.inverse_unit u
 simp only [R,single_leading_exact p hp] at E
 exact E


#print axioms actual_gram_limit
#print axioms eventual_gram_invertible
#print axioms actual_dual_coefficient_limit
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
