import AdS5CFT4.Localization.WallSphereSew
import AdS5CFT4.Localization.JanusSphere
/-! # The normalized S-wall g-factor on the imaginary-coupling axis
This closed two-hemisphere overlap has the S image of the left coupling
in its distance, unlike the smooth equal-rank Janus observable. It
equals one precisely for matching dual couplings (nontrivial SU(N)).
The wave and quiver localization identifications are external inputs. -/
open Real MeasureTheory
open scoped UpperHalfPlane ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.WallSphereOverlap
open WallCartan WallHemisphere WallObservable WallSphereMeasure WallSphereSew
def logG(n:ℕ)(l r:ℝ):=
  Real.log ‖sewn (S (hemisphere (l:ℂ)):C n→ℂ) (hemisphere (r:ℂ))‖-
   (Real.log ‖sewn (hemisphere (l:ℂ):C n→ℂ) (hemisphere (l:ℂ))‖+
    Real.log ‖sewn (hemisphere (r:ℂ):C n→ℂ) (hemisphere (r:ℂ))‖)/2
def coupling (u:ℝ)(U:0< u):ℍ:=⟨⟨0,u⟩,U⟩
theorem distance {u r:ℝ}(U:0< u)(R:0< r):
    cosh (dist (coupling u U) (coupling r R)/2)=(u+r)/(2*sqrt (u*r)):=by
  rw [JanusSphere.geometry]
  have K:JanusSphere.mix (coupling u U) (coupling r R)=(((u+r)/2:ℝ):ℂ):=by
    apply Complex.ext <;> simp [JanusSphere.mix,coupling,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;>ring
  rw [K,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change (u+r)/2/sqrt (u*r)=_;ring
theorem overlap {n:ℕ}(N:0< n){l r:ℝ}(L:0< l)(R:0< r):
    logG n l r= -(d n)*log (cosh (dist (coupling l⁻¹ (inv_pos.mpr L)) (coupling r R)/2)):=by
  have U:=inv_pos.mpr L
  have A:0< l⁻¹+r:=add_pos U R
  have B:0<2*l:=by positivity
  have C:0<2*r:=by positivity
  have V:0< l^(-d n):=rpow_pos_of_pos L _
  unfold logG;rw [with_wall N L,WallSphereSew.pair,WallSphereSew.pair,distance U R]
  simp only [Complex.norm_real,Real.norm_eq_abs,←two_mul]
  rw [abs_of_pos (mul_pos V (Zpos A)),abs_of_pos (Zpos B),abs_of_pos (Zpos C)]
  rw [log_mul V.ne' (Zpos A).ne',log_rpow L,logZ N A,logZ N B,logZ N C,
      log_div A.ne' (by positivity),log_mul (by norm_num:(2:ℝ)≠0) (sqrt_pos.mpr (mul_pos U R)).ne',
      log_sqrt (mul_pos U R).le,log_mul U.ne' R.ne',log_inv,
      log_mul (by norm_num:(2:ℝ)≠0) L.ne',log_mul (by norm_num:(2:ℝ)≠0) R.ne']
  ring
theorem matched {n:ℕ}(N:0< n){l:ℝ}(L:0< l):Real.exp (logG n l l⁻¹)=1:=by
  rw [overlap N L (inv_pos.mpr L),dist_self];simp
theorem mismatched {n:ℕ}(N:1< n){l r:ℝ}(L:0< l)(R:0< r)(M:r≠l⁻¹):Real.exp (logG n l r)<1:=by
  rw [overlap (by omega) L R,exp_lt_one_iff]
  have P:coupling l⁻¹ (inv_pos.mpr L)≠coupling r R:=fun H ↦M (congrArg UpperHalfPlane.im H).symm
  have D:0<d n:=by
    unfold d
    have X:1<(n:ℝ):=by exact_mod_cast N
    nlinarith only [mul_pos (sub_pos.mpr X) (show 0<(n:ℝ)+1 by linarith)]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr D) (log_pos (Real.one_lt_cosh.mpr (half_pos (dist_pos.mpr P)).ne'))
#print axioms overlap
#print axioms matched
#print axioms mismatched
end AdS5CFT4.Localization.WallSphereOverlap
