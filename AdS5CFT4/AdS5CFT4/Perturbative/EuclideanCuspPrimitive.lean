import AdS5CFT4.Perturbative.CuspLadderRung
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! General Euclidean Maldacena–Wilson rays at finite geometric/internal
angles. Source Drukker–Forini arXiv:1105.5144 (3.1) and fundamental
free four-dimensional gauge/scalar propagator Wick normalization.
The logarithmic radial cylinder's actual kernel is integrated, not
analytically continued from the already verified timelike result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.EuclideanCusp
open Real Filter Set
open scoped Topology Interval
open CuspLadder

def tangentL : Fin 2→ℝ:=![-1,0]
def tangentR(φ:ℝ):Fin 2→ℝ:=![-cos φ,sin φ]
def pol(θ:ℝ):Fin 2→ℝ:=![cos θ,sin θ]
def dot(a b:Fin 2→ℝ):ℝ:=∑i,a i*b i

theorem physical_dot_products(φ θ:ℝ):
    dot tangentL tangentL=1 ∧ dot (tangentR φ) (tangentR φ)=1 ∧
    dot tangentL (tangentR φ)=cos φ ∧ dot (pol θ) (pol θ)=1 ∧
    dot (pol 0) (pol θ)=cos θ:=by
  simp [dot,tangentL,tangentR,pol,Fin.sum_univ_two]
  constructor <;> nlinarith [sin_sq_add_cos_sq φ,sin_sq_add_cos_sq θ]

def density(φ x:ℝ):ℝ:=1/(2*(cosh x+cos φ))

theorem cos_lower(φ:ℝ)(P:0<φ)(Q:φ<π):-1<cos φ:=by
  have H:=cos_lt_cos_of_nonneg_of_le_pi P.le (le_refl π) Q
  rwa [cos_pi] at H

theorem density_pos(φ x:ℝ)(P:0<φ)(Q:φ<π):0<density φ x:=by
  unfold density
  exact div_pos zero_lt_one (mul_pos (by norm_num) (cylinder_den_pos φ x (cos_lower φ P Q)))

theorem density_cont(φ:ℝ)(P:0<φ)(Q:φ<π):Continuous (density φ):=by
  unfold density
  have C:Continuous (fun x:ℝ=>2*(cosh x+cos φ)):=by fun_prop
  exact continuous_const.div C (fun x=>mul_ne_zero (by norm_num:(2:ℝ)≠0)
    (cylinder_den_pos φ x (cos_lower φ P Q)).ne')

theorem actual_exchange(φ θ T S:ℝ)(P:0<φ)(Q:φ<π):
    (dot tangentL (tangentR φ)-dot (pol 0) (pol θ))*exp T*exp S/
      distanceSq φ T S=(cos φ-cos θ)*density φ (T-S):=by
  obtain ⟨_,_,A,_,B⟩:=physical_dot_products φ θ
  rw [A,B,cylinder_distance]
  unfold density
  field_simp [(exp_pos T).ne',(exp_pos S).ne',
    (cylinder_den_pos φ (T-S) (cos_lower φ P Q)).ne'] <;> ring

def primitive(φ x:ℝ):ℝ:=arctan ((exp x+cos φ)/sin φ)/sin φ

theorem primitive_jet(φ x:ℝ)(P:0<φ)(Q:φ<π):
    HasDerivAt (primitive φ) (density φ x) x:=by
  have S:0<sin φ:=sin_pos_of_pos_of_lt_pi P Q
  have E:0<exp x:=exp_pos x
  have H:=((((hasDerivAt_exp x).add_const (cos φ)).div_const (sin φ)).arctan).div_const (sin φ)
  convert H using 1
  · rfl
  · unfold density
    have D:2*(cosh x+cos φ) = ((exp x+cos φ)^2+(sin φ)^2)/exp x:=by
      rw [Real.cosh_eq,Real.exp_neg]
      field_simp [E.ne']
      linear_combination (norm:=ring) -(sin_sq_add_cos_sq φ)
    rw [D]
    have Z:0<(exp x+cos φ)^2+(sin φ)^2:=by positivity
    field_simp [S.ne',E.ne',Z.ne'] <;> ring

theorem primitive_atTop(φ:ℝ)(P:0<φ)(Q:φ<π):
    Tendsto (primitive φ) atTop (𝓝 ((π/2)/sin φ)):=by
  have S:0<sin φ:=sin_pos_of_pos_of_lt_pi P Q
  have E:=tendsto_atTop_add_const_right atTop (cos φ) Real.tendsto_exp_atTop
  have L:=E.atTop_div_const S
  have J:Tendsto arctan atTop (𝓝 (π/2)):=tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  exact (J.comp L).div_const (sin φ)

theorem primitive_atBot(φ:ℝ)(P:0<φ)(Q:φ<π):
    Tendsto (primitive φ) atBot (𝓝 ((π/2-φ)/sin φ)):=by
  have S:0<sin φ:=sin_pos_of_pos_of_lt_pi P Q
  have E:arctan (cos φ/sin φ)=π/2-φ:=by
    rw [←arctan_tan (x:=π/2-φ) (by linarith) (by linarith),tan_pi_div_two_sub,tan_eq_sin_div_cos]
    rw [inv_div]
  have L:=(Real.tendsto_exp_atBot.const_add (cos φ)).div_const (sin φ)
  rw [add_zero] at L
  have J:=((continuous_arctan.tendsto _).comp L).div_const (sin φ)
  unfold primitive
  simpa [Function.comp_def,E,add_comm] using J

theorem primitive_uniform(φ x:ℝ)(P:0<φ)(Q:φ<π):
    |primitive φ x|≤π/(2*sin φ):=by
  have S:0<sin φ:=sin_pos_of_pos_of_lt_pi P Q
  unfold primitive
  rw [abs_div,abs_of_pos S]
  have H:|arctan ((exp x+cos φ)/sin φ)|≤π/2:=abs_le.mpr
    ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  calc _≤(π/2)/sin φ:=div_le_div_of_nonneg_right H S.le
       _=_:=by ring

#print axioms actual_exchange
#print axioms primitive_jet
#print axioms primitive_atBot
#print axioms primitive_atTop
end AdS5CFT4.Perturbative.EuclideanCusp
