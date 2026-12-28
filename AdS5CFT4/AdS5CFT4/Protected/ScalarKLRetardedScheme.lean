import AdS5CFT4.Protected.ScalarKLRetardedSubtracted
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Real local subtraction polynomials have no absorption cut.
The opposite iε side is the actual complex-conjugate Cauchy
transform. This separates the spectral discontinuity from
renormalization scheme and fixes its sign at both frequencies. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Complex Filter Finset
open scoped Topology BigOperators ComplexConjugate
def localCounterterm(k:ℕ)(c:Fin k→ℝ)(P:ℂ):ℂ:=∑j,(c j:ℂ)*P^(j.val)
lemma counterterm_real(k:ℕ)(c:Fin k→ℝ)(s:ℝ):
    (localCounterterm k c (-(s:ℂ))).im=0:=by
  unfold localCounterterm
  have E:(∑j,(c j:ℂ)*(-(s:ℂ))^(j.val))=((∑j,c j*(-s)^(j.val):ℝ):ℂ):=by
    push_cast;rfl
  rw [E,Complex.ofReal_im]
lemma counterterm_cont(k:ℕ)(c:Fin k→ℝ)(s:ℝ):
    Continuous (fun e:ℝ=>localCounterterm k c (retPole s e)):=by
  unfold localCounterterm retPole
  exact continuous_finsetSum _ fun j _=>continuous_const.mul
    ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _)
lemma local_counterterm_no_cut(k:ℕ)(c:Fin k→ℝ)(s:ℝ):
    Tendsto (fun e:ℝ=>(localCounterterm k c (retPole s e)).im) (𝓝[>] 0) (𝓝 0):=by
  have H:Continuous (fun e:ℝ=>(localCounterterm k c (retPole s e)).im):=
    Complex.continuous_im.comp (counterterm_cont k c s)
  have J:=H.continuousAt (x:=0) |>.tendsto |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:retPole s 0=-(s:ℂ):=by simp [retPole]
  simpa [E,counterterm_real] using J
theorem retarded_cut_scheme_independent(n k:ℕ)(d M s:ℝ)(c:Fin k→ℝ)
    (hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>(retardedTransform n d M s e+localCounterterm k c (retPole s e)).im)
      (𝓝[>] 0) (𝓝 (π*density d s)):=by
  have H:=(actual_retarded_cut n d M s hd hn hM hs).add (local_counterterm_no_cut k c s)
  simpa [Complex.add_im] using H
lemma conjugate_subtracted(n:ℕ)(d M μ:ℝ)(P:ℂ):
    conj (subtractedC n d P M μ)=subtractedC n d (conj P) M μ:=by
  simp [subtractedC,map_mul,map_div,map_pow,map_neg,map_sub,map_add]
lemma retarded_upper_literal(n:ℕ)(d M s e:ℝ):
    retardedTransform n d M s (-e)=conj (retardedTransform n d M s e):=by
  unfold retardedTransform
  have E:retPole s (-e)=conj (retPole s e):=by simp [retPole,map_sub,map_mul]
  rw [E]
  -- Conjugation is an actual real-linear continuous isometry,
  -- so Bochner integral interchanges with it even before
  -- evaluating the resulting upper-side spectral cut.
  have J:=Complex.conjCLE.integral_comp_comm (μ:=posMeasure) (fun μ=>subtractedC n d (retPole s e) M μ)
  change (∫μ,conj (subtractedC n d (retPole s e) M μ) ∂posMeasure)=conj (∫μ,subtractedC n d (retPole s e) M μ ∂posMeasure) at J
  simpa only [conjugate_subtracted] using J
theorem upper_cut(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>(retardedTransform n d M s (-e)).im) (𝓝[>] 0)
      (𝓝 (-π*density d s)):=by
  have H:=(actual_retarded_cut n d M s hd hn hM hs).neg
  simpa [retarded_upper_literal,Complex.conj_im,neg_mul] using H
#print axioms retarded_cut_scheme_independent
#print axioms upper_cut
end AdS5CFT4.Protected.ScalarKL
