import AdS5CFT4.Protected.PlanarGenusCoefficients

/-! First actual correction to the finite-class Gram inverse column.
 This is a resolvent identity with the independent polynomial
 color-loop matrix, at sufficiently large finite rank. For each
 non-single-trace class the outgoing dual coefficient begins
 at order 1/N, with its genuine finite sewing coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix Finset Filter
open scoped Classical Topology
local instance genusDualFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusDualEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

lemma lim_inverse_entry(p:ℕ)(i j:Shape p):((limitGram p)⁻¹) i j=if i=j then (shapeLead i)⁻¹ else 0:=by
 rw [limitGram,Matrix.inv_diagonal]
 let u:(Shape p→ℂ)ˣ:=⟨shapeLead,fun s=>(shapeLead s)⁻¹,
  by funext s;exact mul_inv_cancel₀ (leading_positive s),by funext s;exact inv_mul_cancel₀ (leading_positive s)⟩
 have H:Ring.inverse (shapeLead:Shape p→ℂ)=fun s=>(shapeLead s)⁻¹:=Ring.inverse_unit u
 rw [H,Matrix.diagonal_apply]

theorem actual_inverse_entry_limit(p:ℕ)(i j:Shape p):
 Tendsto (fun N:ℕ=>((gramScale p N)⁻¹) i j) atTop (𝓝 (if i=j then (shapeLead i)⁻¹ else 0)):=by
 rw [←lim_inverse_entry]
 exact (continuous_apply_apply i j).continuousAt.tendsto.comp (gram_inverse_limit p)

lemma limit_single_column(p:ℕ)(hp:2≤p)(i:Shape p):limitGram p i (singleShape p)=
 if i=singleShape p then (p:ℂ) else 0:=by
 by_cases e:i=singleShape p
 · subst i;rw [limitGram,Matrix.diagonal_apply_eq,single_leading_exact p hp,if_pos rfl]
 · rw [limitGram,Matrix.diagonal_apply_ne _ e,if_neg e]

lemma exact_nonsingle_inverse_difference(p N:ℕ)(hp:2≤p)(h:(gramScale p N).det≠0)(i:Shape p)(hi:i≠singleShape p):
 (N:ℂ)*dualCoeff p N i=-(∑j:Shape p,((gramScale p N)⁻¹) i j*((N:ℂ)*(gramScale p N j (singleShape p)-limitGram p j (singleShape p))))/(p:ℂ):=by
 let A:=gramScale p N
 let D:=limitGram p
 let t:=singleShape p
 have X:∑j:Shape p,(A⁻¹) i j*A j t=0:=by
  have E:=congrArg (fun M:Matrix (Shape p) (Shape p) ℂ=>M i t) (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h))
  unfold t at E
  simpa [Matrix.mul_apply,Matrix.one_apply,hi] using E
 have Y:∑j:Shape p,(A⁻¹) i j*D j t=dualCoeff p N i*(p:ℂ):=by
  simp_rw [D,t,limit_single_column p hp]
  rw [sum_eq_single t]
  · simp [dualCoeff,A,t]
  · intro j hj hne;rw [if_neg hne,mul_zero]
  · simp
 have K:∑j:Shape p,(A⁻¹) i j*((N:ℂ)*(A j t-D j t))=
   (N:ℂ)*((∑j:Shape p,(A⁻¹) i j*A j t)-(∑j:Shape p,(A⁻¹) i j*D j t)):=by
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl;intro j hj;ring
 rw [X,Y] at K
 change (N:ℂ)*dualCoeff p N i=-(∑j:Shape p,(A⁻¹) i j*((N:ℂ)*(A j t-D j t)))/(p:ℂ)
 rw [K]
 field_simp [show (p:ℂ)≠0 by exact_mod_cast (show p≠0 by omega)] <;>ring

theorem actual_nonsingle_dual_first(p:ℕ)(hp:2≤p)(i:Shape p)(hi:i≠singleShape p):
 Tendsto (fun N:ℕ=>(N:ℂ)*dualCoeff p N i) atTop
  (𝓝 (-loopCoeff (k:=1) i (singleShape p)/((p:ℂ)*shapeLead i))) :=by
 let t:=singleShape p
 have H:=tendsto_finsetSum (univ:Finset (Shape p)) (fun j _=>(actual_inverse_entry_limit p i j).mul (actual_gram_first p j t))
 have E: (∑j:Shape p,(if i=j then (shapeLead i)⁻¹ else 0)*loopCoeff (k:=1) j t)=
  (shapeLead i)⁻¹*loopCoeff (k:=1) i t:=by
  rw [sum_eq_single i]
  · simp
  · intro j hj hne;simp [Ne.symm hne]
  · simp
 rw [E] at H
 have U:=(H.neg).div_const (p:ℂ)
 have V: -((shapeLead i)⁻¹*loopCoeff (k:=1) i t)/(p:ℂ)=
  -loopCoeff (k:=1) i t/((p:ℂ)*shapeLead i):=by
   field_simp [leading_positive i,show (p:ℂ)≠0 by exact_mod_cast (show p≠0 by omega)] <;>ring
 rw [V] at U
 apply U.congr'
 filter_upwards [eventual_gram_invertible p] with N h
 exact (exact_nonsingle_inverse_difference p N hp h i hi).symm

#print axioms exact_nonsingle_inverse_difference
#print axioms actual_nonsingle_dual_first
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
