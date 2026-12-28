import AdS5CFT4.Localization.WallEnvelope
import AdS5CFT4.Localization.WallFreeRate
/-! # Confluent limit without dividing a zero alternant by a zero Weyl factor
On a common regular Weyl-vector ray the determinant is a product.
Ordinary divided slopes factor the coordinate collisions exactly.
This computes the limit along the ray. Identifying it with the honest
zero-source quiver additionally uses a dominated-convergence argument. -/
open Real Matrix Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallConfluent
open WallHyper WallQuiver WallClosed WallEnvelope
def a(t:ℝ):=dslope (fun u:ℝ ↦phase 1 u) 0 t
def b(t:ℝ):=dslope sinh 0 t
theorem a0:a 0=((q:ℂ)*Complex.I):=by
  have D:=(((((hasDerivAt_id' (0:ℝ)).const_mul q).ofReal_comp).mul_const Complex.I).cexp)
  rw [a,dslope_same];apply HasDerivAt.deriv
  simpa [phase,AdS4CFT3.Oscillatory.char] using! D
theorem b0:b 0=1:=by simp [b,dslope_same]
theorem ca:ContinuousAt a 0:=by apply continuousAt_dslope_same.mpr;unfold phase AdS4CFT3.Oscillatory.char;fun_prop
theorem cb:ContinuousAt b 0:=continuousAt_dslope_same.mpr (hasDerivAt_sinh 0).differentiableAt
theorem sub_phase_scale (t:ℝ):phase 1 t-1=(t:ℂ)*a t:=by
  have H:=sub_smul_dslope (fun x:ℝ ↦phase 1 x) 0 t
  simpa only [sub_zero,phase,AdS4CFT3.Oscillatory.char,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.real_smul,a] using H.symm
theorem root_scale (x:ℝ):sinh x=x*b x:=by
  simpa [b] using (sub_smul_dslope sinh 0 x).symm
def pair (i j:ℕ)(t:ℝ):=let d:=((j:ℝ)-i);phase t (t*i)*a (t^2*d)/
   (Complex.I*4*(π:ℂ)^2*(d:ℂ)*(b (π*t*d):ℂ)^2)
theorem single {i j:ℕ}(J:i<j):Tendsto (pair i j) (𝓝 0) (𝓝 ((q*((j:ℝ)-i):ℝ):ℂ)⁻¹):=by
  let d:ℝ:=(j:ℝ)-i
  have D:d≠0:=sub_ne_zero.mpr (by exact_mod_cast J.ne')
  have XT:Tendsto (fun t:ℝ ↦t^2*d) (𝓝 0) (𝓝 0):=by
    have C:Continuous (fun t:ℝ ↦t^2*d):=by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto
  have YT:Tendsto (fun t:ℝ ↦π*t*d) (𝓝 0) (𝓝 0):=by
    have C:Continuous (fun t:ℝ ↦π*t*d):=by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto
  have X:Tendsto (fun t:ℝ ↦a (t^2*d)) (𝓝 0) (𝓝 (a 0)):=ca.tendsto.comp XT
  have Y:Tendsto (fun t:ℝ ↦b (π*t*d)) (𝓝 0) (𝓝 (b 0)):=cb.tendsto.comp YT
  rw [a0] at X;rw [b0] at Y
  have P:Tendsto (fun t:ℝ ↦phase t (t*i)) (𝓝 0) (𝓝 1):=by
    have C:Continuous (fun t:ℝ ↦phase t (t*i)):=by unfold phase AdS4CFT3.Oscillatory.char;fun_prop
    simpa [phase_zero] using (C.continuousAt (x:=0)).tendsto
  have Z:= (P.mul X).div ((tendsto_const_nhds (x:=Complex.I*4*(π:ℂ)^2*(d:ℂ))).mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp Y).pow 2)) (by simp [D,pi_ne_zero,Complex.I_ne_zero])
  convert Z using 1
  · rfl
  · apply congrArg nhds
    change ((q*d:ℝ):ℂ)⁻¹=1*((q:ℂ)*Complex.I)/(Complex.I*4*(π:ℂ)^2*(d:ℂ)*(1:ℂ)^2)
    unfold q;push_cast
    have DC:(d:ℂ)≠0:=by exact_mod_cast D
    have PC:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
    field_simp [DC,PC,Complex.I_ne_zero] <;>ring
theorem divided {i j:ℕ}(J:i<j){t:ℝ}(T:0< t):
    phase t (t*j)-phase t (t*i)=Complex.I*((s (t*j-t*i):ℝ):ℂ)^2*pair i j t:=by
  let d:ℝ:=(j:ℝ)-i
  have D:0< d:=sub_pos.mpr (by exact_mod_cast J)
  have N:π*t*d≠0:=(mul_pos (mul_pos pi_pos T) D).ne'
  have B:b (π*t*d)≠0:=by intro h;have H:=root_scale (π*t*d);rw [h,mul_zero] at H;exact N (sinh_eq_zero.mp H)
  have H:phase t (t*j)=phase t (t*i)*phase 1 (t^2*d):=by unfold phase AdS4CFT3.Oscillatory.char;rw [←Complex.exp_add];congr 1;unfold d;push_cast;ring
  rw [H,←mul_sub_one,sub_phase_scale];unfold pair s;rw [show π*(t*j-t*i)=π*t*d by unfold d;ring,root_scale (π*t*d)]
  have dC0:(d:ℂ)≠0:=by exact_mod_cast D.ne'
  have BC:(b (π*t*d):ℂ)≠0:=by exact_mod_cast B
  have PC:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have TC:(t:ℂ)≠0:=by exact_mod_cast T.ne'
  change phase t (t*i)*(((t^2*d:ℝ):ℂ)*a (t^2*d))=Complex.I*((2*(π*t*d*b (π*t*d)):ℝ):ℂ)^2*(phase t (t*i)*a (t^2*d)/(Complex.I*4*(π:ℂ)^2*(d:ℂ)*(b (π*t*d):ℂ)^2))
  push_cast;field_simp [Complex.I_ne_zero,dC0,BC,PC,TC] <;> ring_nf
  all_goals
    have BC':(b (t*d*π):ℂ)≠0:=by simpa only [show t*d*π=π*t*d by ring] using BC
    rw [mul_assoc (phase t (t*i)*a (t^2*d)),mul_inv_cancel₀ BC',mul_one]
end AdS5CFT4.Localization.WallConfluent
