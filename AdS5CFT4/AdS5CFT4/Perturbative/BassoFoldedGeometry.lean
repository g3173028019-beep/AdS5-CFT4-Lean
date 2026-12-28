import AdS5CFT4.Perturbative.GKPCharges
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # The short folded string with nonzero spherical Noether momentum
Use the existing genuine two-plane AdS embedding and folded conformal
chart. Adding a physical great-circle rotation to S⁵ shifts BOTH time and
AdS rotation frequencies in quadrature. It does not change the radial
worldsheet coordinate, folds, or their regularity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real MeasureTheory Set Filter Penrose
open scoped Topology
set_option linter.unusedSimpArgs false
def mean (f:ℝ→ℝ):=(2*π)⁻¹*∫θ in (0:ℝ)..2*π,f θ
def A (q:ℝ):=mean (fun θ=>(c q θ)⁻¹)
def B (q:ℝ):=mean (fun θ=>sin θ^2/(c q θ))
def K (ν q:ℝ):=√(ν^2+q^2*A q^2)
def W (ν q:ℝ):=√(ν^2+(1+q^2)*A q^2)
theorem A_cont:Continuous A:=by
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (show Continuous (fun t:ℝ×ℝ=>c t.1 t.2) by unfold c r;fun_prop).inv₀ (fun t=>(c_pos _ _).ne')
theorem B_cont:Continuous B:=by
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (show Continuous (fun t:ℝ×ℝ=>sin t.2^2) by fun_prop).div
    (show Continuous (fun t:ℝ×ℝ=>c t.1 t.2) by unfold c r;fun_prop) (fun t=>(c_pos _ _).ne')
theorem zero_data:A 0=1 ∧ B 0=1/2:=by
  constructor
  · simp [A,mean,c,r,pi_ne_zero];field_simp [pi_ne_zero]
  · simp [B,mean,c,r,integral_sin_sq,pi_ne_zero];field_simp [pi_ne_zero]
theorem A_normalization (q:ℝ):kappa q=q*A q:=by
  unfold kappa I0 A mean;rw [fourfold (fun θ=>(c q θ)⁻¹) ((cont_c q).inv₀ (fun t=>(c_pos _ _).ne'))
    (fun x=>by rw [c_shift]) (fun x=>by rw [c_reflect])]
  unfold quarter;simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul];ring
theorem K_sq (ν q:ℝ):K ν q^2=ν^2+q^2*A q^2:=Real.sq_sqrt (by positivity)
theorem W_sq (ν q:ℝ):W ν q^2=ν^2+(1+q^2)*A q^2:=Real.sq_sqrt (by positivity)
theorem boost_t (ν q:ℝ):K ν q^2=kappa q^2+ν^2:=by rw [K_sq,A_normalization];ring
theorem boost_w (ν:ℝ) {q:ℝ} (Q:0<q):W ν q^2=omega q^2+ν^2:=by
  rw [W_sq,omega_sq,A_normalization];field_simp [Q.ne'];ring

def vS (q k w t θ:ℝ):=frame k w t (dsC q (kappa q) θ) 0 (dsR q (kappa q) θ) 0
def Y (ν t:ℝ):=sixEucl (cos (ν*t)) (sin (ν*t)) 0
def rot (ν t:ℝ):=sixEucl (-sin (ν*t)) (cos (ν*t)) 0
def yT (ν t:ℝ):=sixEucl (-ν*sin (ν*t)) (ν*cos (ν*t)) 0
theorem sphere_row (ν t:ℝ):inner ℝ (Y ν t) (Y ν t)=1 ∧ inner ℝ (yT ν t) (yT ν t)=ν^2 ∧
    inner ℝ (rot ν t) (yT ν t)=ν:=by
  have H:=sin_sq_add_cos_sq (ν*t);simp only [Y,rot,yT,sixEucl_pair,d4,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  exact ⟨by linear_combination H,by linear_combination ν^2*H,by linear_combination ν*H⟩

theorem spherical_jet (ν a b t:ℝ):
    HasDerivAt (fun τ=>CircularString.wave a b (ν*τ)) (ν*CircularString.wave b (-a) (ν*t)) t ∧
    HasDerivAt (fun τ=>ν*CircularString.wave b (-a) (ν*τ)) (-ν^2*CircularString.wave a b (ν*t)) t:=by
  have U:=CircularString.curve_wave a b t ν 0;have V:=(CircularString.curve_wave b (-a) t ν 0).const_mul ν
  simp only [add_zero] at U V;refine ⟨U,V.congr_deriv ?_⟩;unfold CircularString.wave;ring

theorem virasoro_withJ (ν:ℝ) {q:ℝ} (Q:0<q) (t θ:ℝ):
    let k:=K ν q;let w:=W ν q
    amb (Vt q k w t θ) (vS q k w t θ)=0 ∧
    amb (Vt q k w t θ) (Vt q k w t θ)+inner ℝ (yT ν t) (yT ν t)+
      amb (vS q k w t θ) (vS q k w t θ)=0:=by
  have H:=virasoro Q (omega_sq q) t θ
  simp only [Vt,Vs,frame_pair] at H
  simp only [vS,Vt,frame_pair,(sphere_row ν t).2.1];refine ⟨by ring,?_⟩
  nlinarith only [H.2.1,H.2.2,(boost_t ν q),(boost_w ν Q),c_sq q θ,
    congrArg (fun z=>z*c q θ^2) (boost_t ν q),congrArg (fun z=>z*r q θ^2) (boost_w ν Q),
    congrArg (fun z=>z*ν^2) (c_sq q θ)]

theorem AdS_jets (ν:ℝ) {q:ℝ} (Q:0<q) (p:Bool) (a b t θ:ℝ):
    let Ω:=if p then W ν q else K ν q
    let wave:=CircularString.wave a b (Ω*t)
    IsDs q (kappa q) (fun z=>f p q (K ν q) (W ν q) a b t z) (sDer p q (kappa q) θ*wave) θ ∧
    IsDs q (kappa q) (fun z=>sDer p q (kappa q) z*wave) (sDer2 p q (kappa q) θ*wave) θ ∧
    -(Ω^2)*f p q (K ν q) (W ν q) a b t θ-sDer2 p q (kappa q) θ*wave=
    -(ν^2+2*(kappa q)^2*cos θ^2)*f p q (K ν q) (W ν q) a b t θ:=by
  let Ω:=if p then W ν q else K ν q
  let w:=CircularString.wave a b (Ω*t)
  have T:IsDs q (kappa q) (amp p q) (sDer p q (kappa q) θ) θ:=by
    cases p;exact (first_profiles Q (kappa_pos Q) θ).1;exact (first_profiles Q (kappa_pos Q) θ).2
  have U:IsDs q (kappa q) (sDer p q (kappa q)) (sDer2 p q (kappa q) θ) θ:=by
    cases p;exact (second_profiles Q (kappa_pos Q) θ).1;exact (second_profiles Q (kappa_pos Q) θ).2
  refine ⟨(T.mul_const w).congr_deriv (by dsimp [Ω,w];ring),(U.mul_const w).congr_deriv (by dsimp [Ω,w];ring),?_⟩
  cases p <;> simp only [f,amp,sDer2,Bool.false_eq_true,ite_false,ite_true,boost_t,boost_w ν Q,omega_sq]
  · linear_combination (kappa q)^2*c q θ*CircularString.wave a b (K ν q*t)*(sin_sq_add_cos_sq θ)
  · linear_combination (kappa q)^2*r q θ*CircularString.wave a b (W ν q*t)*(sin_sq_add_cos_sq θ)
end AdS5CFT4.Perturbative.GKP.WithJ
#print axioms AdS5CFT4.Perturbative.GKP.WithJ.virasoro_withJ
#print axioms AdS5CFT4.Perturbative.GKP.WithJ.AdS_jets
