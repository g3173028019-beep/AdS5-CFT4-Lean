import AdS5CFT4.Perturbative.MirrorKinematics
import AdS5CFT4.Perturbative.KonishiRadialMoments
/-! # Actual unsigned one-particle mirror weights.
Uniform finite-Q rational majorants and an explicit central momentum
interval lower bound for the original mirror Boltzmann factor.
These weights omit the real S-matrix transfer factors, interactions,
and graded trace; they are not the full physical TBA integrand. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
theorem base_pos (g:ℝ) (Q:ℕ) (v:ℝ):0<mirrorBase g Q v:=by unfold mirrorBase;rw [←Real.exp_arsinh];positivity
theorem base_lower {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) (v:ℝ):massRadius Q v/(2*g)≤mirrorBase g Q v:=by
  have X:0≤rapidity g Q v:=(rapidity_pos G N v).le
  have S:rapidity g Q v≤Real.sqrt (1+(rapidity g Q v)^2):=by
    apply (sq_le_sq₀ X (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)];linarith
  unfold mirrorBase
  have E:massRadius Q v/(2*g)=2*rapidity g Q v:=by unfold rapidity;ring
  linarith
theorem mirrorWeight_upper {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) (L:ℕ) (v:ℝ):
    mirrorWeight g Q L v≤(2*g)^(2*L)/((Q:ℝ)^2+v^2)^L:=by
  have X:0<massRadius Q v/(2*g):=div_pos (radius_pos N v) (by positivity)
  rw [mirrorWeight_pow]
  calc
    _≤((massRadius Q v/(2*g))^(2*L))⁻¹:=(inv_le_inv₀ (pow_pos (base_pos g Q v) _) (pow_pos X _)).mpr
      (pow_le_pow_left₀ X.le (base_lower G N v) _)
    _=_:=by
      rw [div_pow,inv_div,show massRadius Q v^(2*L)=(massRadius Q v^2)^L by rw [pow_mul],radius_square]
theorem central_base_upper {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) {v:ℝ} (V:|v|≤Q):
    mirrorBase g Q v≤(1+1/g)*(Q:ℝ):=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  have A:v^2≤(Q:ℝ)^2:=by rw [←sq_abs v];exact (sq_le_sq₀ (abs_nonneg _) P.le).mpr V
  have B:massRadius Q v≤2*(Q:ℝ):=by
    apply (sq_le_sq₀ (radius_pos N v).le (by positivity)).mp
    rw [radius_square];nlinarith
  have X:0≤rapidity g Q v:=(rapidity_pos G N v).le
  have Y:2*rapidity g Q v≤(Q:ℝ)/g:=by
    unfold rapidity
    rw [show 2*(massRadius Q v/(4*g))=massRadius Q v/(2*g) by ring,
      show (Q:ℝ)/g=2*(Q:ℝ)/(2*g) by ring]
    exact div_le_div_of_nonneg_right B (by positivity)
  have C:Real.sqrt (1+(rapidity g Q v)^2)≤1+rapidity g Q v:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  unfold mirrorBase
  have Z:1≤(Q:ℝ):=by exact_mod_cast (show 1≤Q by omega)
  nlinarith [show (Q:ℝ)/g=(Q:ℝ)*(1/g) by ring]
theorem mirrorWeight_central_lower {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) (L:ℕ) {v:ℝ} (V:|v|≤Q):
    1/(((1+1/g)*(Q:ℝ))^(2*L))≤mirrorWeight g Q L v:=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  rw [mirrorWeight_pow,one_div]
  exact (inv_le_inv₀ (pow_pos (by positivity : 0<(1+1/g)*(Q:ℝ)) _) (pow_pos (base_pos g Q v) _)).mpr
    (pow_le_pow_left₀ (base_pos g Q v).le (central_base_upper G N V) _)
theorem positive_period {f:ℝ→ℝ} {v:ℝ} (P:Konishi.Period f v) (S:∀x,0≤f x):
    Integrable f ∧ (∫x:ℝ,f x)/(2*π)=v:=by
  have A:=Konishi.actual_integral (P.scale (-1)) (fun x=>by linarith [S x])
  constructor
  · have E:=A.1.neg
    simpa using E
  · have E:=A.2
    rw [integral_const_mul] at E
    linear_combination -E
theorem rational_moment_three {Q:ℕ} (N:0<Q):
    Integrable (Konishi.moment (Q:ℝ) 3) ∧ (∫v:ℝ,Konishi.moment (Q:ℝ) 3 v)/(2*π)=3/(16*(Q:ℝ)^5):=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  exact positive_period (Konishi.actual_moments P).2.2.1 (fun v=>by unfold Konishi.moment;positivity)
theorem rational_moment_one {Q:ℕ} (N:0<Q):
    Integrable (Konishi.moment (Q:ℝ) 1):=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  exact (positive_period (Konishi.actual_moments P).1 (fun v=>by unfold Konishi.moment;positivity)).1
theorem mirror_weight_L1 {g:ℝ} (G:0<g) {Q L:ℕ} (N:0<Q) (H:1≤L):
    Integrable (mirrorWeight g Q L):=by
  apply ((rational_moment_one N).const_mul ((2*g)^2)).mono' (mirrorWeight_cont g Q L).aestronglyMeasurable
  apply ae_of_all;intro v
  rw [Real.norm_eq_abs,abs_of_pos (mirrorWeight_pos _ _ _ _)]
  calc
    _≤mirrorWeight g Q 1 v:=mirrorWeight_antitone G N H _
    _≤(2*g)^(2*1)/((Q:ℝ)^2+v^2)^1:=mirrorWeight_upper G N 1 _
    _=_:=by unfold Konishi.moment;rw [add_comm];ring
end AdS5CFT4.Perturbative.MagnonRep.Mirror
#print axioms AdS5CFT4.Perturbative.MagnonRep.Mirror.mirror_weight_L1
