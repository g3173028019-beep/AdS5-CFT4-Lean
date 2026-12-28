import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! The positive four-transverse-dimensional angular law in the
Penrose radial variable u=J |r|². Its normalized finite-J density
converges in actual Lebesgue L1 to the unit Gaussian's Gamma(2) radial law.
Here n+1 is the nonzero integer charge J. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Real Set Filter MeasureTheory
open scoped Topology
def J(n:ℕ):ℝ:=((n+1:ℕ):ℝ)
def coef(n:ℕ):ℝ:=(1+1/J n)*(1+2/J n)
def shape(n:ℕ)(u:ℝ):ℝ:=if u≤J n then (1-u/J n)^(n+1) else 0
def weight(n:ℕ)(u:ℝ):ℝ:=coef n*u*shape n u
def limitWeight(u:ℝ):ℝ:=u*exp (-u)
lemma Jpos(n:ℕ):0<J n:=by unfold J;positivity
lemma Jone(n:ℕ):1≤J n:=by unfold J;exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
lemma Jtop:Tendsto J atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
lemma coef_bounds(n:ℕ):0≤coef n ∧ coef n≤6:=by
 have H:=Jone n
 have A:1/J n≤1:=(div_le_one (Jpos n)).mpr H
 have B:2/J n≤2:=by rw [div_le_iff₀ (Jpos n)];linarith
 exact ⟨by unfold coef;positivity [Jpos n],by
   unfold coef
   calc
    (1+1/J n)*(1+2/J n)≤(1+1)*(1+2):=mul_le_mul (by linarith only [A]) (by linarith only [B]) (by positivity [Jpos n]) (by norm_num)
    _=6:=by norm_num⟩
lemma coef_limit:Tendsto coef atTop (𝓝 1):=by
 have Z:Tendsto (fun n=> (J n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp Jtop
 have A:= (tendsto_const_nhds (x:=1)).add Z
 have B:= (tendsto_const_nhds (x:=1)).add (Z.const_mul (2:ℝ))
 unfold coef
 simpa [div_eq_mul_inv] using A.mul B

lemma shape_bound(n:ℕ){u:ℝ}(H:0≤u):0≤shape n u ∧ shape n u≤exp (-u):=by
 unfold shape
 split_ifs with C
 · have P:0≤1-u/J n:=sub_nonneg.mpr ((div_le_one (Jpos n)).mpr C)
   refine ⟨pow_nonneg P _,?_⟩
   have A:1-u/J n≤exp (-u/J n):=by simpa [sub_eq_add_neg,neg_div,add_comm] using add_one_le_exp (-u/J n)
   calc
    _≤(exp (-u/J n))^(n+1):=pow_le_pow_left₀ P A _
    _=exp (-u):=by rw [←exp_nat_mul];congr 1;change J n*(-u/J n)=_;field_simp [ne_of_gt (Jpos n)]
 · exact ⟨le_rfl,(exp_pos _).le⟩

lemma shape_limit(u:ℝ):Tendsto (fun n=>shape n u) atTop (𝓝 (exp (-u))):=by
 have T: Tendsto (fun n:ℕ=>(1+(-u)/(n:ℝ))^n) atTop (𝓝 (exp (-u))):=
   Real.tendsto_one_add_div_pow_exp (-u)
 apply (T.comp (tendsto_add_atTop_nat 1)).congr'
 filter_upwards [(tendsto_atTop.1 Jtop) u] with n H
 rw [shape,if_pos H]
 simp [Function.comp_def,J,sub_eq_add_neg,neg_div]

lemma weight_limit(u:ℝ):Tendsto (fun n=>weight n u) atTop (𝓝 (limitWeight u)):=by
 simpa [weight,limitWeight] using (coef_limit.mul tendsto_const_nhds).mul (shape_limit u)

lemma weight_bound(n:ℕ){u:ℝ}(H:0≤u):0≤weight n u∧weight n u≤6*limitWeight u:=by
 obtain ⟨C0,C1⟩:=coef_bounds n
 obtain ⟨S0,S1⟩:=shape_bound n H
 unfold weight limitWeight
 refine ⟨mul_nonneg (mul_nonneg C0 H) S0,?_⟩
 calc
  _≤(6*u)*exp (-u):=mul_le_mul (mul_le_mul_of_nonneg_right C1 H) S1 S0 (by positivity)
  _=6*(u*exp (-u)):=by ring

def radMeasure:Measure ℝ:=volume.restrict (Ioi 0)
lemma limit_int:Integrable limitWeight radMeasure:=by
 unfold limitWeight radMeasure
 change IntegrableOn (fun u:ℝ=>u*exp (-u)) (Ioi 0)
 simpa using (integrableOn_rpow_mul_exp_neg_rpow (p:=1) (s:=1) (by norm_num) (by norm_num))
 
lemma weight_meas(n:ℕ):Measurable (weight n):=by
 have M:Measurable (shape n):=by
   unfold shape
   exact Measurable.ite (measurableSet_Iic (a:=J n)) (by fun_prop) measurable_const
 unfold weight
 exact (show Measurable (fun u:ℝ=>coef n*u) by fun_prop).mul M

theorem actual_L1:
 Tendsto (fun n=>∫u,|weight n u-limitWeight u| ∂radMeasure) atTop (𝓝 0):=by
 have B:∀n,∀ᵐu ∂radMeasure,‖|weight n u-limitWeight u|‖≤7*limitWeight u:=by
   intro n
   filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
   have ⟨h0,h1⟩:=weight_bound n U.le
   have L0:0≤limitWeight u:=mul_nonneg U.le (exp_pos _).le
   rw [Real.norm_eq_abs,abs_abs]
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 have M:Measurable limitWeight:=by unfold limitWeight;fun_prop
 have H:=tendsto_integral_of_dominated_convergence (μ:=radMeasure)
   (fun u=>7*limitWeight u)
   (F:=fun n u=>|weight n u-limitWeight u|) (f:=fun _:ℝ=>0)
   (fun n=>(by simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((weight_meas n).sub M).norm.aestronglyMeasurable))
   (limit_int.const_mul 7) B
   (ae_of_all _ (fun u=>by simpa using ((weight_limit u).sub (tendsto_const_nhds (x:=limitWeight u))).abs))
 simpa using H

#print axioms shape_limit
#print axioms actual_L1
end AdS5CFT4.Protected.PenroseSphere
