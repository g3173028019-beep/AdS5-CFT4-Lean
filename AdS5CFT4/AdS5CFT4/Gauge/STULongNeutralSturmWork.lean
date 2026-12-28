import AdS5CFT4.Gauge.STULongNeutralMatterJet
/-! A positive weighted complex Sturm system with actual
zero work at both endpoints has only the zero field. No
unproven global spectral representation or integrability
of the quadratic form is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter
open scoped Topology ComplexConjugate
def nWork(y p:ℝ→ℂ)(t:ℝ):ℝ:=(conj (y t)*p t).re
theorem actual_sturm_work_jet{y p:ℝ→ℂ}{t W V:ℝ}(Wp:0<W)
    (Y:HasDerivAt y (p t/(W:ℂ)) t)(P:HasDerivAt p ((V:ℂ)*y t) t):
    HasDerivAt (nWork y p) (Complex.normSq (p t)/W+V*Complex.normSq (y t)) t:=by
  have A:=reCLM.hasFDerivAt.comp_hasDerivAt t Y
  have B:=imCLM.hasFDerivAt.comp_hasDerivAt t Y
  have C:=reCLM.hasFDerivAt.comp_hasDerivAt t P
  have D:=imCLM.hasFDerivAt.comp_hasDerivAt t P
  convert (A.mul C).add (B.mul D) using 1
  · funext r;norm_num [nWork,mul_re]
  · simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im] <;>ring
theorem actual_sturm_work_limit{l:Filter ℝ}{y p:ℝ→ℂ}{a b:ℂ}
    (Y:Tendsto y l (𝓝 a))(P:Tendsto p l (𝓝 b)):
    Tendsto (nWork y p) l (𝓝 ((conj a*b).re)):=by
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp Y
  have R:=Complex.continuous_re.continuousAt.tendsto.comp (C.mul P)
  change Tendsto (fun t=>(conj (y t)*p t).re) _ _
  simpa [Function.comp_def] using R
theorem positive_work_both_ends{f d:ℝ→ℝ}
    (J:∀t∈Ioo (0:ℝ) 1,HasDerivAt f (d t) t)
    (N:∀t∈Ioo (0:ℝ) 1,0≤d t)
    (L:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))(R:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀t∈Ioo (0:ℝ) 1,d t=0:=by
  have M:MonotoneOn f (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
    · intro t ht;exact (J t ht).continuousAt.continuousWithinAt
    · intro t ht;rw [interior_Ioo] at ht;exact (J t ht).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Ioo] at ht;rw [(J t ht).deriv];exact N t ht
  have EQ(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):f t=0:=by
    have A:∀ᶠ u in 𝓝[>] (0:ℝ),f u≤f t:=by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
      exact M ⟨hu.1,hu.2.trans ht.2⟩ ht hu.2.le
    have B:∀ᶠ u in 𝓝[<] (1:ℝ),f t≤f u:=by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
      exact M ht ⟨ht.1.trans hu.1,hu.2⟩ hu.1.le
    exact le_antisymm (ge_of_tendsto R B) (le_of_tendsto L A)
  intro t ht
  have H:f=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu;exact EQ u hu
  simpa using ((J t ht).congr_of_eventuallyEq H.symm).deriv.symm
theorem neutral_positive_sturm_unique{y p:ℝ→ℂ}{W V:ℝ→ℝ}
    (J:∀t∈Ioo (0:ℝ) 1,HasDerivAt y (p t/(W t:ℂ)) t∧HasDerivAt p ((V t:ℂ)*y t) t)
    (Wp:∀t∈Ioo (0:ℝ) 1,0<W t)(Vp:∀t∈Ioo (0:ℝ) 1,0<V t)
    (L:Tendsto (nWork y p) (𝓝[>] (0:ℝ)) (𝓝 0))
    (R:Tendsto (nWork y p) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀t∈Ioo (0:ℝ) 1,y t=0:=by
  let d:=fun t=>Complex.normSq (p t)/W t+V t*Complex.normSq (y t)
  have E(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt (nWork y p) (d t) t:=
    actual_sturm_work_jet (Wp t ht) (J t ht).1 (J t ht).2
  have N(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):0≤d t:=add_nonneg (div_nonneg (Complex.normSq_nonneg _) (Wp t ht).le)
    (mul_nonneg (Vp t ht).le (Complex.normSq_nonneg _))
  have Z:=positive_work_both_ends E N L R
  intro t ht
  by_contra H
  have F:=mul_pos (Vp t ht) (Complex.normSq_pos.mpr H)
  have G:=div_nonneg (Complex.normSq_nonneg (p t)) (Wp t ht).le
  have E0:=Z t ht
  dsimp [d] at E0
  linarith
theorem neutral_sturm_coeff{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    ∃W C D:ℝ,0<W∧0<C∧0<D∧nWeight (t:ℂ)=W∧nBFPot (t:ℂ)=C∧nElPot (t:ℂ)=D:=by
  let F:=1-t^4
  have Fp:0<F:=neutral_black_pos ht.1 ht.2
  have tp:0<t:=ht.1
  have P:0<t*(4/F+16):=mul_pos tp (by positivity)
  refine ⟨t*F,4*t^3+t*(4/F+16),t*(4/F+16),mul_pos ht.1 Fp,?_,P,?_,?_,?_⟩
  · exact add_pos_of_nonneg_of_pos (by positivity) P
  · simp [nWeight,nBlack,F]
  · unfold nBFPot nElPot nBlack;dsimp [F];push_cast;ring
  · unfold nElPot nBlack;dsimp [F];push_cast;ring
#print axioms neutral_positive_sturm_unique
end AdS5CFT4.Gauge.STULongDual
