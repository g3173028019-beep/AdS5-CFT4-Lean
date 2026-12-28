import AdS5CFT4.Protected.PenroseAngularLimit
import Mathlib.MeasureTheory.Integral.Pi
/-! Actual four-dimensional Cartesian Lebesgue L1 convergence,
not solely a radial moment or weak root-count law. The density
of the selected normalized complex first transverse excitation
is obtained by its true |z1|² angular insertion. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Real MeasureTheory Finset Filter
open scoped Topology
abbrev R4:=Fin 4→ℝ
def cartMeasure:Measure R4:=Measure.pi (fun _:Fin 4=>(volume:Measure ℝ))
def q(b:R4):ℝ:=∑i,b i^2
def q1(b:R4):ℝ:=b 0^2+b 1^2
def ground(n:ℕ)(b:R4):ℝ:=coef n*shape n (q b)/π^2
def gaussian(b:R4):ℝ:=exp (-q b)/π^2
def excited(n:ℕ)(b:R4):ℝ:=(1+3/J n)*q1 b*ground n b
def firstGaussian(b:R4):ℝ:=q1 b*gaussian b

lemma q_nonneg(b:R4):0≤q b:=sum_nonneg (fun i _=>sq_nonneg _)
lemma q1_le(b:R4):q1 b≤q b:=by
 unfold q q1
 simp [Fin.sum_univ_succ]
 nlinarith [sq_nonneg (b 2),sq_nonneg (b 3)]
lemma gaussian_integrable {a:ℝ}(A:0<a):
 Integrable (fun b:R4=>exp (-a*q b)) cartMeasure:=by
 have E(b:R4):exp (-a*q b)=∏i,exp (-a*b i^2):=by
   rw [←exp_sum,q,mul_sum]
 simp_rw [E]
 unfold cartMeasure
 have H(i:Fin 4):Integrable (fun y:ℝ=>exp (-a*y^2)) volume:=integrable_exp_neg_mul_sq A
 exact Integrable.fintype_prod (f:=fun (_:Fin 4) (y:ℝ)=>exp (-a*y^2)) (μ:=fun _=>volume) H

lemma ground_meas(n:ℕ):Measurable (ground n):=by
 have M:Measurable (shape n):=by
   unfold shape
   exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
 have Q:Measurable q:=by unfold q;fun_prop
 unfold ground
 exact ((measurable_const (a:=coef n)).mul (M.comp Q)).div_const _
lemma gauss_meas:Measurable gaussian:=by unfold gaussian q;fun_prop

lemma ground_limit(b:R4):Tendsto (fun n=>ground n b) atTop (𝓝 (gaussian b)):=by
 simpa [ground,gaussian] using (coef_limit.mul (shape_limit (q b))).div_const (π^2)
lemma ground_bound(n:ℕ)(b:R4):0≤ground n b∧ground n b≤6*gaussian b:=by
 obtain ⟨C0,C1⟩:=coef_bounds n
 obtain ⟨S0,S1⟩:=shape_bound n (q_nonneg b)
 unfold ground gaussian
 exact ⟨div_nonneg (mul_nonneg C0 S0) (sq_nonneg _),by
   rw [←mul_div_assoc];gcongr⟩

theorem cartesian_L1:Tendsto (fun n=>∫b:R4,|ground n b-gaussian b| ∂cartMeasure) atTop (𝓝 0):=by
 have GI:Integrable (fun b:R4=>7*gaussian b) cartMeasure:=by
   simpa [gaussian,mul_div_assoc] using (((gaussian_integrable (a:=1) zero_lt_one).const_mul 7).div_const (π^2))
 have B(n:ℕ):∀ᵐb:R4 ∂cartMeasure,‖|ground n b-gaussian b|‖≤7*gaussian b:=ae_of_all _ (fun b=>by
   obtain ⟨h0,h1⟩:=ground_bound n b
   have g0:0≤gaussian b:=by unfold gaussian;positivity
   rw [Real.norm_eq_abs,abs_abs];exact abs_le.mpr ⟨by linarith,by linarith⟩)
 have M(n:ℕ):AEStronglyMeasurable (fun b=>|ground n b-gaussian b|) cartMeasure:=by
   simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((ground_meas n).sub gauss_meas).norm.aestronglyMeasurable
 have D:=tendsto_integral_of_dominated_convergence (μ:=cartMeasure) (fun b:R4=>7*gaussian b)
   (F:=fun n b=>|ground n b-gaussian b|) (f:=fun _:R4=>0) M GI B
   (ae_of_all _ (fun b=>by simpa using ((ground_limit b).sub (tendsto_const_nhds (x:=gaussian b))).abs))
 simpa using D

#print axioms cartesian_L1
end AdS5CFT4.Protected.PenroseSphere
