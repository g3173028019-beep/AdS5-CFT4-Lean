import AdS5CFT4.Gauge.NeutralScalarLorentz
/-! BF-improved actual complex radial work for the neutral black
D3 scalar. The improvement is the normalizable BF surface term,
not a modification of the original Lorentzian KG equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.NeutralScalar
open Real Complex Filter Set
open scoped ComplexConjugate Topology
def renormMomentum(μ k:ℝ)(q:ℂ)(M:Mode μ k q)(r:ℝ):ℂ:=
    M.p r+((2*(r^4-1):ℝ):ℂ)*M.u r
def work{μ k:ℝ}{q:ℂ}(M:Mode μ k q)(r:ℝ):ℂ:=conj (M.u r)*renormMomentum μ k q M r
def energy(μ k r:ℝ)(u v:ℂ):ℝ:=
  P r*Complex.normSq (v+2*u/(r:ℂ))+((μ+4)*r^3+k^2*r+4/r)*Complex.normSq u
theorem energy_nonnegative {μ k r:ℝ}(hm:-4≤μ)(hr:1<r)(u v:ℂ):0≤energy μ k r u v:=by
  have R:0<r:=by linarith
  unfold energy
  exact add_nonneg (mul_nonneg (P_pos hr).le (Complex.normSq_nonneg _))
    (mul_nonneg (by positivity [show 0≤μ+4 by linarith]) (Complex.normSq_nonneg _))
theorem energy_positive {μ k r:ℝ}(hm:-4≤μ)(hr:1<r){u:ℂ}(hu:u≠0)(v:ℂ):0<energy μ k r u v:=by
  have R:0<r:=by linarith
  unfold energy
  apply add_pos_of_nonneg_of_pos
  · exact mul_nonneg (P_pos hr).le (Complex.normSq_nonneg _)
  · exact mul_pos (by positivity [show 0≤μ+4 by linarith]) (Complex.normSq_pos.mpr hu)
private theorem polynomial_work {μ k r:ℝ}(hr:1<r)(q x y:ℂ):
    conj y*((P r:ℂ)*y+((2*(r^4-1):ℝ):ℂ)*x)+conj x*
       ((((pot μ k r:ℝ):ℂ)+q^2*(W r:ℂ))*x+((8*r^3:ℝ):ℂ)*x+((2*(r^4-1):ℝ):ℂ)*y)=
      (energy μ k r x y:ℂ)+q^2*(W r:ℂ)*(Complex.normSq x:ℂ):=by
  have R:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by linarith)
  have P0:P r=r^5-r:=by unfold P F;field_simp [show r≠0 by linarith] <;>ring
  rw [P0]
  unfold energy pot
  rw [P0]
  -- q² and weight are arbitrary scalars, cancel their contribution
  -- before expanding the finite complex polarization.
  generalize q^2*(W r:ℂ)=c
  apply Complex.ext <;>
    simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.normSq_apply,Complex.div_re,Complex.div_im,
      Complex.ofReal_re,Complex.ofReal_im] <;>
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;>
    field_simp [show r≠0 by linarith] <;>ring
theorem actual_work_jet {μ k r:ℝ}{q:ℂ}(M:Mode μ k q)(hr:1<r):
    HasDerivAt (work M)
      ((energy μ k r (M.u r) (M.p r/(P r:ℂ)):ℂ)+q^2*(W r:ℂ)*(Complex.normSq (M.u r):ℂ)) r:=by
  have A:=M.Du r hr
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r A
  have B:HasDerivAt (fun t:ℝ=>((2*(t^4-1):ℝ):ℂ)) ((8*r^3:ℝ):ℂ) r:=by
    apply (((((hasDerivAt_pow 4 r).sub_const 1).const_mul 2)).ofReal_comp).congr_deriv
    norm_num <;>ring
  have N:HasDerivAt (renormMomentum μ k q M)
      ((((pot μ k r:ℝ):ℂ)+q^2*(W r:ℂ))*M.u r+((8*r^3:ℝ):ℂ)*M.u r+((2*(r^4-1):ℝ):ℂ)*(M.p r/(P r:ℂ))) r:=by
    apply (((M.Dp r hr).add (B.mul A))).congr_deriv
    ring
  apply (C.fun_mul N).congr_deriv
  let v:=M.p r/(P r:ℂ)
  have E:(P r:ℂ)*v=M.p r:=by unfold v;field_simp [Complex.ofReal_ne_zero.mpr (P_pos hr).ne']
  change conj v*(M.p r+((2*(r^4-1):ℝ):ℂ)*M.u r)+conj (M.u r)*
    ((((pot μ k r:ℝ):ℂ)+q^2*(W r:ℂ))*M.u r+((8*r^3:ℝ):ℂ)*M.u r+((2*(r^4-1):ℝ):ℂ)*v)=_
  calc
    _=conj v*((P r:ℂ)*v+((2*(r^4-1):ℝ):ℂ)*M.u r)+conj (M.u r)*
      ((((pot μ k r:ℝ):ℂ)+q^2*(W r:ℂ))*M.u r+((8*r^3:ℝ):ℂ)*M.u r+((2*(r^4-1):ℝ):ℂ)*v):=by rw [E]
    _=_:=polynomial_work hr q (M.u r) v
#print axioms actual_work_jet
#print axioms energy_positive
end AdS5CFT4.Gauge.NeutralScalar
