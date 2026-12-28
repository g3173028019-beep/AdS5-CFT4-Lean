import AdS5CFT4.Protected.PenroseCartesianLimit
/-! The first excited transverse probability law converges in full
Cartesian L1 as well, with a genuine polynomial Gaussian bound.
The extra factor (J+3)/J comes from the independently measured S5 norm. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Real MeasureTheory Finset Filter
open scoped Topology
lemma first_factor_bounds(n:ℕ):0≤1+3/J n∧1+3/J n≤4:=by
 have H:=Jone n
 have A:3/J n≤3:=by rw [div_le_iff₀ (Jpos n)];linarith
 exact ⟨by positivity [Jpos n],by linarith⟩
lemma first_factor_limit:Tendsto (fun n=>1+3/J n) atTop (𝓝 1):=by
 have Z:Tendsto (fun n=>(J n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp Jtop
 simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=1)).add (Z.const_mul (3:ℝ))
lemma first_limit(b:R4):Tendsto (fun n=>excited n b) atTop (𝓝 (firstGaussian b)):=by
 simpa [excited,firstGaussian] using (first_factor_limit.mul (tendsto_const_nhds (x:=q1 b))).mul (ground_limit b)
lemma first_meas(n:ℕ):Measurable (excited n):=by
 unfold excited
 exact (show Measurable (fun x:R4=>(1+3/J n)*q1 x) by unfold q1;fun_prop).mul (ground_meas n)
lemma first_gauss_meas:Measurable firstGaussian:=(show Measurable q1 by unfold q1;fun_prop).mul gauss_meas
lemma qgauss_bound(b:R4):q b*gaussian b≤2*exp (-(1/2)*q b)/π^2:=by
 have H:q b≤2*exp (q b/2):=by linarith [Real.add_one_le_exp (q b/2)]
 unfold gaussian
 rw [←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (sq_nonneg _)
 calc
   _≤(2*exp (q b/2))*exp (-q b):=mul_le_mul_of_nonneg_right H (exp_pos _).le
   _=2*exp (-(1/2)*q b):=by rw [mul_assoc,←exp_add];congr 2;ring
lemma first_bound(n:ℕ)(b:R4):0≤excited n b∧excited n b≤24*(q b*gaussian b):=by
 obtain ⟨F0,F1⟩:=first_factor_bounds n
 obtain ⟨G0,G1⟩:=ground_bound n b
 have Q0:0≤q1 b:=by unfold q1;positivity
 have Q1:=q1_le b
 unfold excited
 refine ⟨mul_nonneg (mul_nonneg F0 Q0) G0,?_⟩
 calc
  _≤(4*q b)*(6*gaussian b):=mul_le_mul (mul_le_mul F1 Q1 Q0 (by norm_num)) G1 G0 (by positivity [q_nonneg b])
  _=24*(q b*gaussian b):=by ring

theorem first_cartesian_L1:
 Tendsto (fun n=>∫b:R4,|excited n b-firstGaussian b| ∂cartMeasure) atTop (𝓝 0):=by
 have GI:Integrable (fun b:R4=>50*exp (-(1/2)*q b)/π^2) cartMeasure:=
   ((gaussian_integrable (a:=1/2) (by norm_num)).const_mul 50).div_const _
 have B(n:ℕ):∀ᵐb:R4 ∂cartMeasure,‖|excited n b-firstGaussian b|‖≤50*exp (-(1/2)*q b)/π^2:=
   ae_of_all _ (fun b=>by
     obtain ⟨h0,h1⟩:=first_bound n b
     have g0:0≤gaussian b:=by unfold gaussian;positivity
     have e0:0≤firstGaussian b:=mul_nonneg (by unfold q1;positivity) g0
     have e1:firstGaussian b≤q b*gaussian b:=mul_le_mul_of_nonneg_right (q1_le b) g0
     rw [Real.norm_eq_abs,abs_abs]
     have K:=qgauss_bound b
     have X:50*exp (-(1/2)*q b)/π^2=25*(2*exp (-(1/2)*q b)/π^2):=by ring
     rw [X]
     exact abs_le.mpr ⟨by linarith,by linarith⟩)
 have M(n:ℕ):AEStronglyMeasurable (fun b=>|excited n b-firstGaussian b|) cartMeasure:=by
   simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((first_meas n).sub first_gauss_meas).norm.aestronglyMeasurable
 have D:=tendsto_integral_of_dominated_convergence (μ:=cartMeasure)
   (fun b:R4=>50*exp (-(1/2)*q b)/π^2)
   (F:=fun n b=>|excited n b-firstGaussian b|) (f:=fun _:R4=>0) M GI B
   (ae_of_all _ (fun b=>by simpa using ((first_limit b).sub (tendsto_const_nhds (x:=firstGaussian b))).abs))
 simpa using D

#print axioms first_cartesian_L1
end AdS5CFT4.Protected.PenroseSphere
