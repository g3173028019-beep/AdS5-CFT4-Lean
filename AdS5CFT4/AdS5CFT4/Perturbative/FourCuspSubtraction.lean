import AdS5CFT4.Perturbative.FourCuspRadialArea
import AdS5CFT4.Perturbative.CuspDictionary

/-! # Calibrating the four local cusp counterterms in the same radial scheme

For a genuine null cusp z²=2 x⁺x⁻, with edge length product K, the radial
cut ε=e⁻ʳ integrates a triangular, not square, log-lightcone domain.
Two cusp pairs have K=S,T respectively. The additive corner constant then
cancels between arbitrary shape and the square; the remainder is physical. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Radial
open MeasureTheory Real Penrose NullCusp CircularString Filter Set
open scoped Interval Topology
set_option linter.unusedSimpArgs false

theorem radial_light (u v : ℝ) :
    (z (sOf u v))^2=2*exp (u+v) :=by
  unfold z rho sOf
  rw [div_pow,rad_sq,←Real.exp_natCast_mul];norm_num;ring_nf

theorem triangle_cut {K : ℝ} (P : 0<K) (m n r x y : ℝ) (E : m+n=log K) :
    exp (-r)≤z (sOf (m-x) (n-y)) ↔ x+y≤2*r+log (2*K) :=by
  have q : 0<z (sOf (m-x) (n-y)):=by unfold z rho;exact div_pos (exp_pos _) rad_pos
  rw [←sq_le_sq₀ (exp_pos _).le q.le,radial_light,←exp_natCast_mul,
    show 2*exp (m-x+(n-y))=exp (log 2+(m-x+(n-y))) by rw [exp_add (log 2) _,exp_log (by norm_num)],
    exp_le_exp,log_mul (by norm_num) P.ne']
  norm_num;constructor <;> intro h <;>linarith

def localArea (w : ℝ) :=
  ∫x in (0:ℝ)..2*w,∫y in (0:ℝ)..(2*w-x),lightElement x y
theorem actual_local_area (w : ℝ) : localArea w=w^2/2:=by
  unfold localArea;simp only [light_element,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [show (fun x : ℝ=>(2*w-x)*(1/4))=(fun x : ℝ=>(1/4)*(2*w-x)) by funext x;ring,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_const) (show IntervalIntegrable (fun x : ℝ=>x) volume 0 (2*w) from continuous_id.intervalIntegrable _ _)]
  simp [integral_id];ring

theorem exact_offsets {a b : ℝ} (A : 0<a) (B : |b|<1) :
    exp (2*dplus a b)=2*S a b ∧ exp (2*dminus a b)=2*T a b:=by
  obtain ⟨P,M⟩:=offset_exp A B
  have p : 1+b≠0:=by linarith [(abs_lt.mp B).1]
  have m : 1-b≠0:=by linarith [(abs_lt.mp B).2]
  simp only [two_mul,exp_add,P,M,S,T];constructor <;>field_simp [p,m] <;>ring

theorem shape_angle {a b : ℝ} (A : 0<a) (B : |b|<1) :
    log (T a b/S a b)=2*(dminus a b-dplus a b) :=by
  obtain ⟨P,M⟩:=exact_offsets A B
  have S0 : S a b≠0:=by intro z;rw [z,mul_zero] at P;exact exp_ne_zero _ P
  apply exp_injective
  rw [exp_log (show 0<T a b/S a b by apply div_pos <;>linarith [exp_pos (2*dplus a b),exp_pos (2*dminus a b)]),
    mul_sub,exp_sub,M,P];field_simp

def actionDiff (tau d e r : ℝ) :=
  -tau/(2*π)*(area d e r-2*localArea (r+d)-2*localArea (r+e)-
    (area 0 0 r-4*localArea r))

theorem actual_strong_shape {a b : ℝ} (A : 0<a) (B : |b|<1) (tau : ℝ) :
    Tendsto (actionDiff tau (dplus a b) (dminus a b)) atTop
      (𝓝 (fundStringUnit tau*log (T a b/S a b)^2)) :=by
  let d:=dplus a b;let e:=dminus a b
  have H:=((physical_remainder d e).sub (physical_remainder 0 0)).const_mul (-tau/(2*π))
  have L : -tau/(2*π)*((-(d-e)^2-2*V.real core)-(-((0:ℝ)-0)^2-2*V.real core))=fundStringUnit tau*log (T a b/S a b)^2:=by
    rw [(string_unit tau).1,shape_angle A B];dsimp [d,e];ring
  rw [L] at H
  apply H.congr;intro r;simp only [actionDiff,actual_local_area];dsimp only [d,e];ring

end AdS5CFT4.Perturbative.FourCusp.Radial
#print axioms AdS5CFT4.Perturbative.FourCusp.Radial.actual_strong_shape
