import AdS5CFT4.Localization.CuspLadderExactGround
/-! Actual one-dimensional Hardy estimate. Exponential weights are
compared to the zero-angle ground probability density in the next leaf.
No external weighted Poincare theorem or spectrum input. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderFinite

def expWeight(a x:ℝ):ℝ:=exp (a*x)
def wd(a:ℝ)(h:ℝ→ℝ)(x:ℝ):ℝ:=expWeight a x*(h x)^2

lemma wd_jet(a:ℝ)(h v:ℝ→ℝ)(D:∀ x,HasDerivAt h (v x) x)(x:ℝ):
    HasDerivAt (wd a h) (a*wd a h x+2*(expWeight a x*h x*v x)) x:=by
  have H:=((((hasDerivAt_id x).const_mul a).exp).mul ((D x).pow 2))
  unfold wd expWeight
  convert H using 1
  · rfl
  · simp only [id,Pi.pow_apply]
    ring

lemma weighted_cross (a:ℝ)(h v:ℝ→ℝ)(μ:Measure ℝ)
    (D:∀ x,HasDerivAt h (v x) x)
    (A:Integrable (wd a h) μ)(B:Integrable (wd a v) μ):
    Integrable (fun x=>expWeight a x*h x*v x) μ:=by
  have C:Continuous h:=continuous_iff_continuousAt.mpr (fun x=>(D x).continuousAt)
  have E:Measurable v:=by
    rw [show v=deriv h from funext (fun x=>(D x).deriv.symm)]
    exact measurable_deriv _
  have W:Continuous (expWeight a):=continuous_exp.comp (continuous_const.mul continuous_id)
  apply ((A.add B).div_const 2).mono' ((W.measurable.mul C.measurable).mul E).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖expWeight a x*h x*v x‖ ≤ (wd a h x+wd a v x)/2
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (show 0 < expWeight a x from exp_pos _)]
  unfold wd
  have E:=mul_nonneg (show 0 ≤ expWeight a x by exact (exp_pos _).le)
    (sq_nonneg (|h x|-|v x|))
  rw [sub_sq,sq_abs,sq_abs] at E
  linarith only [E]

lemma weighted_jet_integrable(a:ℝ)(h v:ℝ→ℝ)(μ:Measure ℝ)
    (D:∀ x,HasDerivAt h (v x) x)
    (A:Integrable (wd a h) μ)(B:Integrable (wd a v) μ):
    Integrable (fun x=>a*wd a h x+2*(expWeight a x*h x*v x)) μ:=
  (A.const_mul _).add ((weighted_cross a h v μ D A B).const_mul _)

lemma young_weighted{a:ℝ}(A:0 < a)(w f g:ℝ)(W:0 ≤ w):
    2*(w*f*g) ≤ a/2*(w*f^2)+2/a*(w*g^2):=by
  have E:=mul_nonneg W (sq_nonneg (a*f/2-g))
  have T:0 ≤ w*(a*f/2-g)^2*(2/a):=mul_nonneg E (by positivity)
  have H:(w*(a*f/2-g)^2*(2/a))=(a/2*(w*f^2)+2/a*(w*g^2))-2*(w*f*g):=by
    field_simp [A.ne'];ring
  rw [H] at T
  linarith only [T]


#print axioms weighted_jet_integrable
#print axioms young_weighted
end AdS5CFT4.Localization.LadderFinite
