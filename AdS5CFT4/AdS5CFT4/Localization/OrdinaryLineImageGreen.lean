import AdS5CFT4.Localization.OrdinaryLineLogGreen
/-! Image Green for the actual Neumann half-plane. The
covariant representative has zero-mode subtraction, not a
second naive homogeneous Green. The AdS₂ conformal factor
acts on the true separated second derivatives. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryLine

def flat(x z w:ℝ):ℝ:=-(logR x (z-w)+logR x (z+w))/(4*π)
def flatX(x z w:ℝ):ℝ:=-(jet x (z-w)+jet x (z+w))/(4*π)
def flatZ(x z w:ℝ):ℝ:=-(jet (z-w) x+jet (z+w) x)/(4*π)
def flatXX(x z w:ℝ):ℝ:=-(hess x (z-w)+hess x (z+w))/(4*π)
def flatZZ(x z w:ℝ):ℝ:=-(hess (z-w) x+hess (z+w) x)/(4*π)
def Regular(x z w:ℝ):Prop:=0<r2 x (z-w) ∧ 0<r2 x (z+w)

theorem flatDx{x z w:ℝ}(R:Regular x z w):
    HasDerivAt (fun t=>flat t z w) (flatX x z w) x:=by
  unfold flat flatX
  exact ((logR_D R.1).add (logR_D R.2)).neg.div_const _
theorem flatDxx{x z w:ℝ}(R:Regular x z w):
    HasDerivAt (fun t=>flatX t z w) (flatXX x z w) x:=by
  unfold flatX flatXX
  exact ((jet_D R.1).add (jet_D R.2)).neg.div_const _
theorem flatDz{x z w:ℝ}(R:Regular x z w):
    HasDerivAt (fun t=>flat x t w) (flatZ x z w) z:=by
  have H:HasDerivAt (fun t:ℝ=>logR x (t-w)) (jet (z-w) x) z:=by
    simpa [Function.comp_def] using (transverse_D R.1).comp z ((hasDerivAt_id' z).sub_const w)
  have J:HasDerivAt (fun t:ℝ=>logR x (t+w)) (jet (z+w) x) z:=by
    simpa [Function.comp_def] using (transverse_D R.2).comp z ((hasDerivAt_id' z).add_const w)
  unfold flat flatZ
  exact (H.add J).neg.div_const _
theorem flatDzz{x z w:ℝ}(R:Regular x z w):
    HasDerivAt (fun t=>flatZ x t w) (flatZZ x z w) z:=by
  have H:HasDerivAt (fun t:ℝ=>jet (t-w) x) (hess (z-w) x) z:=by
    simpa [Function.comp_def] using (jet_D (show 0<r2 (z-w) x by rw [r2_symm];exact R.1)).comp z ((hasDerivAt_id' z).sub_const w)
  have J:HasDerivAt (fun t:ℝ=>jet (t+w) x) (hess (z+w) x) z:=by
    simpa [Function.comp_def] using (jet_D (show 0<r2 (z+w) x by rw [r2_symm];exact R.2)).comp z ((hasDerivAt_id' z).add_const w)
  unfold flatZ flatZZ
  exact (H.add J).neg.div_const _

theorem flat_harmonic(x z w:ℝ):flatXX x z w+flatZZ x z w=0:=by
  unfold flatXX flatZZ hess
  rw [r2_symm (z-w) x,r2_symm (z+w) x]
  ring

theorem regular_boundary(x:ℝ){w:ℝ}(W:0<w):Regular x 0 w:=by
  unfold Regular r2
  constructor <;> nlinarith [sq_nonneg x,sq_pos_of_ne_zero W.ne']

theorem flat_neumann(x:ℝ){w:ℝ}(W:0<w):HasDerivAt (fun z=>flat x z w) 0 0:=by
  have H:=flatDz (regular_boundary x W)
  have E:flatZ x 0 w=0:=by
    unfold flatZ jet r2
    simp only [zero_sub,zero_add,neg_sq]
    ring
  rwa [E] at H

theorem flat_boundary(x:ℝ):flat x 0 0= -log (x^2)/(2*π):=by
  unfold flat logR r2
  norm_num
  ring

def cov(x z w:ℝ):ℝ:=flat x z w+(log z+log (2*w))/(2*π)
theorem cov_literal{x z w:ℝ}(R:Regular x z w)(Z:0<z)(W:0<w):
    cov x z w=-(log (r2 x (z-w)/(2*z*w))+log (r2 x (z+w)/(2*z*w)))/(4*π):=by
  have E:0<2*z*w:=by positivity
  rw [log_div R.1.ne' E.ne',log_div R.2.ne' E.ne']
  have H:log (2*z*w)=log z+log (2*w):=by rw [show 2*z*w=z*(2*w) by ring,log_mul Z.ne' (by positivity)]
  rw [H]
  unfold cov flat logR
  ring

def covZ(x z w:ℝ):ℝ:=flatZ x z w+1/(2*π*z)
def covZZ(x z w:ℝ):ℝ:=flatZZ x z w-1/(2*π*z^2)

theorem covDx{x z w:ℝ}(R:Regular x z w):
    HasDerivAt (fun t=>cov t z w) (flatX x z w) x:=by
  exact (flatDx R).add_const _
theorem covDz{x z w:ℝ}(R:Regular x z w)(Z:0<z):
    HasDerivAt (fun t=>cov x t w) (covZ x z w) z:=by
  unfold cov covZ
  convert (flatDz R).add (((Real.hasDerivAt_log Z.ne').add_const (log (2*w))).div_const (2*π)) using 1
  ring
theorem covDzz{x z w:ℝ}(R:Regular x z w)(Z:0<z):
    HasDerivAt (fun t=>covZ x t w) (covZZ x z w) z:=by
  unfold covZ covZZ
  have H:=(((hasDerivAt_id' z).inv Z.ne').div_const (2*π))
  convert (flatDzz R).add H using 1 <;> try rfl
  · funext t
    simp only [div_eq_mul_inv,Pi.add_apply,Pi.inv_apply]
    ring
  · ring

theorem cov_zero_mode_source(x z w:ℝ)(Z:0<z):
    -z^2*(flatXX x z w+covZZ x z w)=1/(2*π):=by
  unfold covZZ
  rw [show flatXX x z w+(flatZZ x z w-1/(2*π*z^2))=
      flatXX x z w+flatZZ x z w-1/(2*π*z^2) by ring,flat_harmonic]
  field_simp [Z.ne',pi_ne_zero]
  <;>ring

theorem weighted_normal_limit(x:ℝ){w:ℝ}(W:0<w):
    Tendsto (fun z=>z*covZ x z w) (𝓝[>]0) (𝓝 (1/(2*π))) :=by
  have K:ContinuousAt (fun z=>flatZ x z w) 0:=(flatDzz (regular_boundary x W)).continuousAt
  have T:=((continuous_id.continuousAt (x:=(0:ℝ))).mul K).tendsto
  have T':Tendsto (fun z=>z*flatZ x z w+1/(2*π)) (𝓝[>]0) (𝓝 (1/(2*π))) :=by
    simpa using (T.add_const (1/(2*π))).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply T'.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  change 0<z at Z
  unfold covZ
  field_simp [Z.ne',pi_ne_zero]
  <;>ring

#print axioms flat_neumann
#print axioms cov_literal
#print axioms covDz
#print axioms covDzz
#print axioms cov_zero_mode_source
#print axioms weighted_normal_limit
end AdS5CFT4.Localization.OrdinaryLine
