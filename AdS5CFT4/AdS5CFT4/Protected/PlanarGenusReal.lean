import AdS5CFT4.Protected.PlanarGenusDual
import AdS5CFT4.Protected.PlanarMonicNorm

/-! Real readout of the measured genus coefficients. The original
 Gram is real because its color integral is a sum of real powers;
 its exact Hermitian symmetry then gives symmetric real loop-count
 coefficients. No sign or phase of the inverse is fitted. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Complex Matrix Finset Filter
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical Topology ComplexConjugate
local instance genusRealFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusRealEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def realCoeff{k p:ℕ}(i j:Shape p):ℝ:=(loopCoeff (k:=k) i j).re

def realLead{p:ℕ}(i:Shape p):ℝ:=(shapeLead i).re

lemma shapeLead_ofReal{p:ℕ}(i:Shape p):shapeLead i=(realLead i:ℂ):=by simp [shapeLead,realLead]
lemma realLead_pos{p:ℕ}(i:Shape p):0<realLead i:=by
 unfold realLead shapeLead
 rw [Complex.natCast_re]
 have H:0<AdS5CFT4.Protected.Planar.leadingCount (rep i) (rep i):=Fintype.card_pos_iff.mpr ⟨⟨1,by simp⟩⟩
 exact_mod_cast H

lemma loopCoeff_ofReal{k p:ℕ}(i j:Shape p):loopCoeff (k:=k) i j=(realCoeff (k:=k) i j:ℂ):=by
 apply Complex.ext
 · simp [realCoeff]
 · unfold loopCoeff;rw [Complex.im_sum]
   have E(r:TraceType p):((if loopDefect (rep i) (rep j) r=k then (1:ℂ) else 0)).im=0:=by split_ifs <;>simp
   simp_rw [E,sum_const_zero,Complex.ofReal_im]

lemma gramScale_im_zero(p N:ℕ)(hN:0<N)(i j:Shape p):(gramScale p N i j).im=0:=by
 rw [gramScale_series p N hN,Complex.im_sum]
 have E(r:TraceType p):(((N:ℂ)⁻¹)^(loopDefect (rep i) (rep j) r)).im=0:=by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_im]
 simp_rw [E,sum_const_zero]

lemma gramScale_conj(p N:ℕ)(i j:Shape p):conj (gramScale p N i j)=gramScale p N j i:=by
 unfold gramScale
 rw [map_div₀,inner_conj,map_pow,map_natCast]

lemma gramScale_re_symm(p N:ℕ)(i j:Shape p):(gramScale p N i j).re=(gramScale p N j i).re:=by
 have H:=congrArg Complex.re (gramScale_conj p N i j)
 simpa using H

lemma limitGram_diag_real(p:ℕ)(i:Shape p):(limitGram p i i).re=realLead i:=by rw [limitGram,Matrix.diagonal_apply_eq];rfl
lemma limitGram_off(p:ℕ){i j:Shape p}(h:i≠j):limitGram p i j=0:=Matrix.diagonal_apply_ne _ h

lemma gram_first_real(p:ℕ)(i j:Shape p):
 Tendsto (fun N:ℕ=>(N:ℝ)*((gramScale p N i j).re-(limitGram p i j).re)) atTop (𝓝 (realCoeff (k:=1) i j)):=by
 have H:=Complex.continuous_re.continuousAt.tendsto.comp (actual_gram_first p i j)
 change Tendsto (fun N:ℕ=>((N:ℂ)*(gramScale p N i j-limitGram p i j)).re) atTop (𝓝 (realCoeff (k:=1) i j)) at H
 simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.sub_re] using H

lemma gram_first_real_off(p:ℕ){i j:Shape p}(h:i≠j):
 Tendsto (fun N:ℕ=>(N:ℝ)*(gramScale p N i j).re) atTop (𝓝 (realCoeff (k:=1) i j)):=by
 simpa [limitGram_off p h] using gram_first_real p i j

lemma gram_second_real_single(p:ℕ)(hp:2≤p):
 Tendsto (fun N:ℕ=>(N:ℝ)^2*((gramScale p N (singleShape p) (singleShape p)).re-(p:ℝ))) atTop
  (𝓝 (realCoeff (k:=2) (singleShape p) (singleShape p))) :=by
 have H:=Complex.continuous_re.continuousAt.tendsto.comp (actual_gram_second_diag p (singleShape p))
 change Tendsto (fun N:ℕ=>((N:ℂ)^2*(gramScale p N (singleShape p) (singleShape p)-limitGram p (singleShape p) (singleShape p))).re) atTop (𝓝 (realCoeff (k:=2) (singleShape p) (singleShape p))) at H
 have E(N:ℕ):((N:ℂ)^2*(gramScale p N (singleShape p) (singleShape p)-limitGram p (singleShape p) (singleShape p))).re=
  (N:ℝ)^2*((gramScale p N (singleShape p) (singleShape p)).re-p):=by
  rw [show (N:ℂ)^2=(((N:ℝ)^2:ℝ):ℂ) by push_cast;rfl,Complex.re_ofReal_mul,Complex.sub_re,limitGram_diag_real,realLead,single_leading_exact p hp,Complex.natCast_re]
 simpa only [E] using H

lemma realCoeff_first_symm(p:ℕ)(i j:Shape p):realCoeff (k:=1) i j=realCoeff (k:=1) j i:=by
 by_cases h:i=j
 · subst j;rfl
 · have A:=gram_first_real_off p h
   have B:=gram_first_real_off p (Ne.symm h)
   have E:(fun N:ℕ=>(N:ℝ)*(gramScale p N i j).re)=(fun N:ℕ=>(N:ℝ)*(gramScale p N j i).re):=by funext N;rw [gramScale_re_symm]
   rw [E] at A
   exact tendsto_nhds_unique A B

lemma actual_real_dual_single(p:ℕ)(hp:2≤p):Tendsto (fun N:ℕ=>(dualCoeff p N (singleShape p)).re) atTop (𝓝 ((p:ℝ)⁻¹)):=by
 have E:=Complex.continuous_re.continuousAt.tendsto.comp (actual_dual_coefficient_limit p hp)
 change Tendsto (fun N:ℕ=>(dualCoeff p N (singleShape p)).re) atTop (𝓝 (((p:ℂ)⁻¹).re)) at E
 rwa [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.ofReal_re] at E

lemma actual_real_dual_first(p:ℕ)(hp:2≤p)(i:Shape p)(hi:i≠singleShape p):
 Tendsto (fun N:ℕ=>(N:ℝ)*(dualCoeff p N i).re) atTop
 (𝓝 (-realCoeff (k:=1) i (singleShape p)/((p:ℝ)*realLead i))) :=by
 have H:=Complex.continuous_re.continuousAt.tendsto.comp (actual_nonsingle_dual_first p hp i hi)
 change Tendsto (fun N:ℕ=>((N:ℂ)*dualCoeff p N i).re) atTop (𝓝 ((-loopCoeff (k:=1) i (singleShape p)/((p:ℂ)*shapeLead i)).re)) at H
 rw [loopCoeff_ofReal,shapeLead_ofReal,←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_neg,←Complex.ofReal_div,Complex.ofReal_re] at H
 simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using H

#print axioms realCoeff_first_symm
#print axioms gram_second_real_single
#print axioms actual_real_dual_first
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
