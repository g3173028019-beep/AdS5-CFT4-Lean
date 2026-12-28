import AdS5CFT4.Gauge.STULongNeutralSoundJet
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-! Strict scalar maximum obstruction on an actual open
interval. Use measured one-sided endpoint limits and genuine
derivative jets, not endpoint differentiability. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter
open scoped Topology ComplexConjugate
theorem no_positive_interior_max{f g:ℝ→ℝ}
    (L:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))(R:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0))
    (J:∀x∈Ioo (0:ℝ) 1,HasDerivAt f (g x) x)
    (D:∀x∈Ioo (0:ℝ) 1,0<f x→g x=0→∃d>0,HasDerivAt g d x):
    ∀x∈Ioo (0:ℝ) 1,f x≤0:=by
  intro x X
  by_contra H
  have P:0<f x:=lt_of_not_ge H
  have E0:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 x:=Ioo_mem_nhdsGT X.1
  have E1:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo x 1:=Ioo_mem_nhdsLT X.2
  obtain ⟨a,A,fa⟩:=(E0.and (L.eventually_lt_const P)).exists
  obtain ⟨b,B,fb⟩:=(E1.and (R.eventually_lt_const P)).exists
  have C:ContinuousOn f (Icc a b):=by
    intro r rr
    exact (J r ⟨A.1.trans_le rr.1,rr.2.trans_lt B.2⟩).continuousAt.continuousWithinAt
  have ab:a<b:=A.2.trans B.1
  obtain ⟨m,M,hM⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) C
  have fm:f x≤f m:=hM ⟨A.2.le,B.1.le⟩
  have ma:a<m:=lt_of_le_of_ne M.1 (fun E=>by rw [←E] at fm;linarith)
  have mb:m<b:=lt_of_le_of_ne M.2 (fun E=>by rw [E] at fm;linarith)
  have mI:m∈Ioo (0:ℝ) 1:=⟨A.1.trans ma,mb.trans B.2⟩
  have lm:IsLocalMax f m:=hM.isLocalMax (Icc_mem_nhds ma mb)
  have gm:g m=0:=lm.hasDerivAt_eq_zero (J m mI)
  obtain ⟨d,dp,G⟩:=D m mI (P.trans_le fm) gm
  have E:∀ᶠ t in 𝓝[>] m,0<g t:=by
    have L:=((G.tendsto_slope).mono_left (nhdsGT_le_nhdsNE m)).eventually_const_lt dp
    filter_upwards [L,self_mem_nhdsWithin] with t T ht
    have F:m<t:=ht
    rw [slope_def_field,gm,sub_zero] at T
    exact (div_pos_iff_of_pos_right (sub_pos.mpr F)).mp T
  obtain ⟨c,mc,Ec⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  change m<c at mc
  let r:ℝ:=(m+min b c)/2
  have mr:m<r:=by have H:=lt_min mb mc;dsimp [r];linarith
  have rb:r<b:=by dsimp [r];linarith [min_le_left b c]
  have rc:r<c:=by dsimp [r];linarith [min_le_right b c]
  have NN:StrictMonoOn f (Icc m r):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro t ht;exact (J t ⟨mI.1.trans_le ht.1,ht.2.trans_lt (rb.trans B.2)⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(J t ⟨mI.1.trans ht.1,ht.2.trans (rb.trans B.2)⟩).deriv]
      exact Ec ⟨ht.1,ht.2.trans rc⟩
  exact not_lt_of_ge (hM ⟨ma.le.trans mr.le,rb.le⟩) (NN ⟨le_rfl,mr.le⟩ ⟨mr.le,le_rfl⟩ mr)
theorem nPositiveCoefficients{t:ℝ}(tp:0<t)(tl:t<1):
    ∃a b c:ℝ,nAA (t:ℂ)=a∧nBB (t:ℂ)=b∧nCC (t:ℂ)=c∧a<0∧0<c:=by
  let F:=1-t^4
  let D:=15-4*t^4
  have Fp:0<F:=neutral_black_pos tp tl
  have Dp:0<D:=neutral_den_pos tp tl
  have T:t^6<1:=by
    have H:t^6<t^0:=pow_lt_pow_right_of_lt_one₀ tp tl (by norm_num)
    simpa using H
  have Cp:0<3+16*F*(3-t^4-t^6)+24-16*t^4:=by
    have P:0<3-t^4-t^6:=by dsimp [F] at Fp;linarith
    dsimp [F] at Fp
    nlinarith [mul_nonneg Fp.le P.le]
  refine ⟨-F^2*D/4,F*(28*t^8-29*t^4+45)/(4*t),3+16*F*(3-t^4-t^6)+24-16*t^4,?_,?_,?_,?_,Cp⟩
  · unfold nAA nBlack nDen;dsimp [F,D];push_cast;ring
  · unfold nBB nBlack;dsimp [F];push_cast;ring
  · unfold nCC nBlack;dsimp [F];push_cast;ring
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Fp)) Dp) (by norm_num)
theorem sound_nonzero_excluded{z v:ℝ→ℂ}
    (L:Tendsto z (𝓝[>] (0:ℝ)) (𝓝 0))(R:Tendsto z (𝓝[<] (1:ℝ)) (𝓝 0))
    (J:∀t∈Ioo (0:ℝ) 1,HasDerivAt z (v t) t∧
      HasDerivAt v (-(nBB (t:ℂ)*v t+nCC (t:ℂ)*z t)/nAA (t:ℂ)) t):
    ∀t∈Ioo (0:ℝ) 1,z t=0:=by
  let f:=fun t=>Complex.normSq (z t)
  let g:=fun t=>2*(conj (z t)*v t).re
  have fL:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [f,Complex.normSq_zero,Function.comp_def] using Complex.continuous_normSq.continuousAt.tendsto.comp L
  have fR:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa [f,Complex.normSq_zero,Function.comp_def] using Complex.continuous_normSq.continuousAt.tendsto.comp R
  have F(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt f (g t) t:=uv_normSq_jet (J t ht).1
  have D(t:ℝ)(ht:t∈Ioo (0:ℝ) 1)(fp:0<f t)(G:g t=0):∃d>0,HasDerivAt g d t:=by
    obtain ⟨a,b,c,A,B,C,an,cp⟩:=nPositiveCoefficients ht.1 ht.2
    have j:HasDerivAt v (-((b:ℂ)*v t+(c:ℂ)*z t)/(a:ℂ)) t:=by simpa only [A,B,C] using (J t ht).2
    have E0:=reCLM.hasFDerivAt.comp_hasDerivAt t (J t ht).1
    have E1:=imCLM.hasFDerivAt.comp_hasDerivAt t (J t ht).1
    have V0:=reCLM.hasFDerivAt.comp_hasDerivAt t j
    have V1:=imCLM.hasFDerivAt.comp_hasDerivAt t j
    have H:=((E0.mul V0).add (E1.mul V1)).const_mul 2
    have W:HasDerivAt g (2*(Complex.normSq (v t)-b/a*(g t/2)-c/a*f t)) t:=by
      convert H using 1
      · funext r;simp [g,Complex.mul_re] <;>ring
      · simp [f,g,Complex.normSq_apply,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,
          Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im] <;>ring
    refine ⟨_,?_,W⟩
    rw [G]
    have T:0< -(c/a)*f t:=mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg cp an)) fp
    nlinarith [Complex.normSq_nonneg (v t),T]
  have Z:=no_positive_interior_max fL fR F D
  intro t ht
  exact Complex.normSq_eq_zero.mp (le_antisymm (Z t ht) (Complex.normSq_nonneg _))
#print axioms sound_nonzero_excluded
end AdS5CFT4.Gauge.STULongDual
