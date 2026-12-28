import AdS5CFT4.SUSY.IntegratedRadialChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Real partial derivatives of the actual radial complex chart,
including the angular coordinate `η=cos θ` Jacobian.
The endpoints η=±1 are not differentiated. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real

lemma angular_root_pos {η:ℝ}(hη:|η|<1):0<rootEta η:=by
 unfold rootEta
 apply sqrt_pos.mpr
 have H:=abs_lt.mp hη
 nlinarith [mul_pos (show 0<1-η by linarith) (show 0<1+η by linarith)]
theorem angular_root_derivative{η:ℝ}(hη:|η|<1):HasDerivAt rootEta (-η/rootEta η) η:=by
 have P:0<1-η^2:=by
   have H:=abs_lt.mp hη
   nlinarith [mul_pos (show 0<1-η by linarith) (show 0<1+η by linarith)]
 have D:=((hasDerivAt_id' η).pow 2).const_sub (1:ℝ)
 have E:=D.sqrt (by simpa using P.ne')
 unfold rootEta
 convert E using 1
 norm_num
 field_simp [(sqrt_pos.mpr P).ne']
theorem actual_radial_partials(r η:ℝ)(hη:|η|<1):
 HasDerivAt (fun q:ℝ=>(rhoC q η).re) η r∧
 HasDerivAt (fun q:ℝ=>(rhoC q η).im) (rootEta η) r∧
 HasDerivAt (fun q:ℝ=>(rhoC r q).re) r η∧
 HasDerivAt (fun q:ℝ=>(rhoC r q).im) (-r*η/rootEta η) η:=by
 refine ⟨?_,?_,?_,?_⟩
 · simpa [rhoC] using (hasDerivAt_id' r).mul_const η
 · simpa [rhoC] using (hasDerivAt_id' r).mul_const (rootEta η)
 · simpa [rhoC] using (hasDerivAt_id' η).const_mul r
 · change HasDerivAt (fun q=>r*rootEta q) _ η
   convert (angular_root_derivative hη).const_mul r using 1
   ring
theorem actual_radial_polar_jacobian(r η:ℝ)(hr:0<r)(hη:|η|<1):
 |η*(-r*η/rootEta η)-r*rootEta η|=r/rootEta η:=by
 have H:=angular_root_pos hη
 have J:η*(-r*η/rootEta η)-r*rootEta η=-(r/rootEta η):=by
   field_simp [H.ne']
   nlinarith [congrArg (fun z:ℝ=>r*z) (etaSq hη.le)]
 rw [J,abs_neg,abs_of_pos (div_pos hr H)]
#print axioms actual_radial_partials
#print axioms actual_radial_polar_jacobian
end AdS5CFT4.SUSY.IntegratedRadial
