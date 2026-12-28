import AdS5CFT4.Localization.WallNode
/-! # Radius-one gauge scalar and FI normalization -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.WallPhysical
open WallHyper WallNode
open AdS4CFT3.Oscillatory (char)
def Z₂ (a b p:ℝ):=∫x:ℝ,phase p x*((c (x-a)*c (x-b):ℝ):ℂ)
theorem scaled (a b p:ℝ):Z₂ a b p=WallNode.node (q*a) (q*b) p/(q:ℂ):=by
  let f:=fun x:ℝ ↦char p x*(H (q*a) (q*b) x:ℂ)
  have X(x:ℝ):phase p x*((c (x-a)*c (x-b):ℝ):ℂ)=f (q*x):=by
    unfold phase c f H;rw [mul_sub,mul_sub]
  unfold Z₂;simp_rw [X];rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (show 0<q by unfold q;positivity)),Complex.real_smul]
  unfold WallNode.node f;push_cast;ring
theorem node {a b p:ℝ}(P:p≠0):
    (Complex.I*(s (a-b):ℂ)*(s p:ℂ))*Z₂ a b p=phase a p-phase b p:=by
  rw [scaled];have E:=WallNode.formula (a:=q*a) (b:=q*b) P
  have D:(q*a-q*b)/2=π*(a-b):=by unfold q;ring
  rw [D] at E
  have A:char p (q*a)=phase a p:=by unfold phase char;congr 3;ring
  have B:char p (q*b)=phase b p:=by unfold phase char;congr 3;ring
  rw [A,B] at E
  unfold s
  calc _=(2/(q:ℂ))*(2*Complex.I*(sinh (π*(a-b)):ℂ)*(sinh (π*p):ℂ)*WallNode.node (q*a) (q*b) p):=by push_cast;ring
       _=(2/(q:ℂ))*((π:ℂ)*(phase a p-phase b p)):=by rw [E]
       _=_:=by unfold q;push_cast;field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
theorem L1 (a b p:ℝ):Integrable (fun x:ℝ ↦phase p x*((c (x-a)*c (x-b):ℝ):ℂ)):=by
  let f:ℝ→ℂ:=fun x ↦char p x*(WallNode.H (q*a) (q*b) x:ℂ)
  have H:Integrable f:=AdS4CFT3.M2FIRankTwo.integrable_phased (H_L1 (q*a) (q*b)) p
  have X:Integrable (fun x:ℝ ↦f (q*x)):=(integrable_comp_mul_left_iff f (R:=q) (by unfold q;positivity)).mpr H
  apply X.congr;apply ae_of_all;intro x;unfold f c phase WallNode.H;simp only [];simp_rw [mul_sub]
#print axioms node
end AdS5CFT4.Localization.WallPhysical
