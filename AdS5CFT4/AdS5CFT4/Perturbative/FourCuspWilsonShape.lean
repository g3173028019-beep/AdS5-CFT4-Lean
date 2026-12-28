import AdS5CFT4.Perturbative.FourCuspWilsonKernel

/-! # Shape dependence of the actual integrated opposite-edge exchange

No dilogarithm identities are needed. The translated logistic difference
is even about h/2. Its total mass is h, computed with an explicit primitive.
The first moment of the true Feynman kernel is therefore h²/2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Wilson
open Real Set MeasureTheory Filter
open scoped Interval Topology
set_option linter.unusedSimpArgs false

theorem occ_cont : Continuous occ:=by unfold occ;exact continuous_exp.div (continuous_const.add continuous_exp) (fun _=>by positivity)
theorem sym_delta (h t : ℝ) : delta h (h-t)=delta h t:=by
  unfold delta;rw [show h-t= -(t-h) by ring,show -(t-h)-h= -t by ring,occ_reflect,occ_reflect];ring

theorem soft_D (t : ℝ) : HasDerivAt soft (occ t) t :=by
  change HasDerivAt (fun x : ℝ=>log (1+exp x)) (exp t/(1+exp t)) t
  simpa using ((Real.hasDerivAt_exp t).const_add 1).log (show 1+exp t≠0 by positivity)
theorem diff_D (h t : ℝ) : HasDerivAt (diffPrim h) (delta h t) t:=by
  change HasDerivAt (fun x : ℝ=>soft x-soft (x-h)) (occ t-occ (t-h)) t
  simpa [Function.comp_def,Pi.sub_def] using (soft_D t).sub ((soft_D (t-h)).comp t ((hasDerivAt_id t).sub_const h))
theorem soft_reflect (t : ℝ) : soft t=t+soft (-t):=by
  unfold soft;rw [←log_exp t,←log_mul (exp_ne_zero _) (by positivity),log_exp,exp_neg]
  congr 1;field_simp [exp_ne_zero t];ring

theorem bottom : Tendsto soft atBot (𝓝 0):=by
  have a:=Real.tendsto_exp_atBot.const_add 1
  change Tendsto (fun x : ℝ=>log (1+exp x)) atBot (𝓝 0)
  simpa [Function.comp_def] using (Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp (show Tendsto (fun t : ℝ=>1+exp t) atBot (𝓝 1) by simpa using a)
theorem top_excess : Tendsto (fun t : ℝ=>soft t-t) atTop (𝓝 0):=by
  have A:=bottom.comp (tendsto_neg_atTop_atBot (G:=ℝ))
  apply A.congr;intro t;dsimp only [Function.comp_apply];rw [soft_reflect t];ring

theorem primitive_limits (h : ℝ) : Tendsto (diffPrim h) atTop (𝓝 h) ∧ Tendsto (diffPrim h) atBot (𝓝 0) :=by
  have T : Tendsto (fun t : ℝ=>t-h) atTop atTop:=by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-h) tendsto_id
  have B : Tendsto (fun t : ℝ=>t-h) atBot atBot:=by simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-h) tendsto_id
  constructor
  · have k:=(top_excess.sub (top_excess.comp T)).add_const h
    simp only [sub_zero,zero_add] at k
    apply k.congr;intro t;dsimp [diffPrim,Function.comp_apply];ring
  · change Tendsto (fun x : ℝ=>soft x-soft (x-h)) atBot (𝓝 0)
    simpa [Function.comp_def] using bottom.sub (bottom.comp B)

theorem moment_finite (h a b : ℝ) (S : a+b=h) :
    (∫ t in a..b,t*delta h t)=h/2*(diffPrim h b-diffPrim h a) :=by
  have D : Continuous (delta h):=occ_cont.sub (occ_cont.comp (continuous_id.sub continuous_const))
  have CD : Continuous (fun t : ℝ=>t*delta h t):=continuous_id.mul D
  have V:=intervalIntegral.integral_comp_sub_left (a:=a) (b:=b) (fun t : ℝ=>t*delta h t) h
  rw [show h-b=a by linarith,show h-a=b by linarith] at V
  simp only [sym_delta] at V
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (_ : t∈uIcc a b)=>diff_D h t) (D.intervalIntegrable a b)
  have K : (∫ t in a..b,(h-t)*delta h t)=h*(∫t in a..b,delta h t)-(∫t in a..b,t*delta h t):=by
    simp only [sub_mul];rw [intervalIntegral.integral_sub ((show Continuous (fun t : ℝ=>h*delta h t) from continuous_const.mul D).intervalIntegrable a b) (CD.intervalIntegrable a b),intervalIntegral.integral_const_mul]
  rw [K,I] at V;linarith

def oppositeShape (h R : ℝ) :=
  ∫ t in h/2-R..h/2+R,oneEdge h t-oneEdge 0 t

theorem real_shape (h : ℝ) : Tendsto (oppositeShape h) atTop (𝓝 (h^2/2)) :=by
  have A : Tendsto (fun R : ℝ=>h/2+R) atTop atTop :=tendsto_atTop_add_const_left atTop _ tendsto_id
  have B : Tendsto (fun R : ℝ=>h/2-R) atTop atBot:=by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop (h/2) (tendsto_neg_atTop_atBot (G:=ℝ))
  obtain ⟨T,F⟩:=primitive_limits h
  have L:=((T.comp A).sub (F.comp B)).const_mul (h/2)
  rw [show h/2*(h-0)=h^2/2 by ring] at L
  apply L.congr;intro R;unfold oppositeShape;simp only [edge_difference]
  exact (moment_finite h _ _ (by ring)).symm

end AdS5CFT4.Perturbative.FourCusp.Wilson
#print axioms AdS5CFT4.Perturbative.FourCusp.Wilson.real_shape
