import AdS5CFT4.Perturbative.QSCHahnWalkMixture
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Weak convergence against every real continuous test function.
The actual QSC roots have a common compact support for all S≥2,
and the independently measured arcsine mixture does too. The
all-moment solution therefore determines the thermodynamic law
by uniform polynomial approximation, not merely by fitting a
handful of moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Filter Set Finset MeasureTheory Polynomial
open scoped Interval Topology

def empirical(S:ℕ)(f:ℝ→ℝ):ℝ:=(∑i:Fin S,f (eigval S i))/(S:ℝ)

theorem empirical_add(S:ℕ)(f g:ℝ→ℝ):
    empirical S (fun x=>f x+g x)=empirical S f+empirical S g:=by
  unfold empirical
  rw [sum_add_distrib,add_div]

theorem empirical_scale(S:ℕ)(a:ℝ)(f:ℝ→ℝ):
    empirical S (fun x=>a*f x)=a*empirical S f:=by
  unfold empirical
  rw [←mul_sum]
  ring

theorem inner_cont(f:ℝ→ℝ)(C:Continuous f):
    Continuous (fun u:ℝ=>∫θ in (0:ℝ)..π,f (mixPoint u θ)):=by
  have A:Continuous (fun p:ℝ×ℝ=>f (mixPoint p.1 p.2)):=by
    apply C.comp
    unfold mixPoint
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' A _ _

theorem mix_add(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g):
    mixEval (fun x=>f x+g x)=mixEval f+mixEval g:=by
  have A(u:ℝ):(∫θ in (0:ℝ)..π,f (mixPoint u θ)+g (mixPoint u θ))=
    (∫θ in (0:ℝ)..π,f (mixPoint u θ))+(∫θ in (0:ℝ)..π,g (mixPoint u θ)):=by
    have C:Continuous (mixPoint u):=by unfold mixPoint;fun_prop
    exact intervalIntegral.integral_add ((F.comp C).intervalIntegrable _ _)
      ((G.comp C).intervalIntegrable _ _)
  unfold mixEval
  simp_rw [A]
  rw [intervalIntegral.integral_add ((inner_cont f F).intervalIntegrable _ _)
    ((inner_cont g G).intervalIntegrable _ _)]
  ring

theorem mix_scale(a:ℝ)(f:ℝ→ℝ):mixEval (fun x=>a*f x)=a*mixEval f:=by
  unfold mixEval
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem mix_sub(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g):
    mixEval (fun x=>f x-g x)=mixEval f-mixEval g:=by
  have E:(fun x=>f x-g x)=fun x=>f x+(-1)*g x:=by funext x;ring
  rw [E,mix_add f _ F (G.const_mul _),mix_scale]
  ring

theorem actual_polynomial_limit(p:Polynomial ℝ):
    Tendsto (fun n=>empirical (n+2) p.eval) atTop (𝓝 (mixEval p.eval)):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    simp_rw [Polynomial.eval_add,empirical_add,mix_add _ _ p.continuous q.continuous]
    exact hp.add hq
  | monomial r a=>
    simp_rw [Polynomial.eval_monomial,empirical_scale,mix_scale]
    exact (physical_all_moments r).const_mul a

theorem eigen_support_compact(S:ℕ)(H:2≤S)(i:Fin S):eigval S i∈Icc (-2:ℝ) 2:=by
  have T:=actual_scaled_support S i
  have S0:0<(S:ℝ):=by exact_mod_cast (show 0<S by omega)
  have S2:(2:ℝ)≤S:=by exact_mod_cast H
  have A:2/(S:ℝ)≤1:=(div_le_iff₀ S0).mpr (by linarith)
  have B:|eigval S i|≤2:=T.trans (by linarith)
  exact abs_le.mp B

theorem mixture_support(u θ:ℝ)(L:0≤u)(U:u≤1):mixPoint u θ∈Icc (-2:ℝ) 2:=by
  apply abs_le.mp
  unfold mixPoint
  rw [abs_mul,abs_div,abs_of_nonneg L,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have A:u/2≤1:=by linarith
  exact (mul_le_mul A (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem empirical_compare(S:ℕ)(H:2≤S)(f g:ℝ→ℝ)(ε:ℝ)
    (E:∀x∈Icc (-2:ℝ) 2,|f x-g x|≤ε):
    |empirical S f-empirical S g|≤ε:=by
  have S0:0<(S:ℝ):=by exact_mod_cast (show 0<S by omega)
  unfold empirical
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos S0]
  apply (div_le_iff₀ S0).mpr
  calc
    _≤∑i:Fin S,|f (eigval S i)-g (eigval S i)|:=abs_sum_le_sum_abs _ _
    _≤∑_i:Fin S,ε:=sum_le_sum (fun i _=>E _ (eigen_support_compact S H i))
    _=_:=by simp [nsmul_eq_mul,mul_comm]

theorem mixture_compare(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g)(ε:ℝ)
    (E:∀x∈Icc (-2:ℝ) 2,|f x-g x|≤ε):
    |mixEval f-mixEval g|≤ε:=by
  rw [←mix_sub f g F G]
  unfold mixEval
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/π)]
  have A:|∫u in (0:ℝ)..1,∫θ in (0:ℝ)..π,f (mixPoint u θ)-g (mixPoint u θ)|≤ε*π:=by
    have C:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (C:=ε*π) (f:=fun u=>∫θ in (0:ℝ)..π,f (mixPoint u θ)-g (mixPoint u θ)) (fun u H=>by
        have Hu:=Set.uIoc_of_le (by norm_num:0≤(1:ℝ)) ▸ H
        have P:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=π) (C:=ε)
          (f:=fun θ=>f (mixPoint u θ)-g (mixPoint u θ)) (fun θ _=>by
            rw [Real.norm_eq_abs]
            exact E _ (mixture_support u θ Hu.1.le Hu.2))
        rwa [sub_zero,abs_of_pos pi_pos] at P)
    rwa [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at C
  calc
    _≤(1/π)*(ε*π):=mul_le_mul_of_nonneg_left A (by positivity)
    _=_:=by field_simp

theorem actual_weak_limit(f:ℝ→ℝ)(F:Continuous f):
    Tendsto (fun n=>empirical (n+2) f) atTop (𝓝 (mixEval f)):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  obtain ⟨p,P⟩:=exists_polynomial_near_of_continuousOn (-2) 2 f F.continuousOn
    (ε/4) (by linarith)
  have B:∀x∈Icc (-2:ℝ) 2,|f x-p.eval x|≤ε/4:=by
    intro x X
    rw [abs_sub_comm]
    exact (P x X).le
  filter_upwards [(Metric.tendsto_nhds.mp (actual_polynomial_limit p)) (ε/4) (by linarith)] with n N
  have A:=empirical_compare (n+2) (by omega) f p.eval (ε/4) B
  have C:=mixture_compare f p.eval F p.continuous (ε/4) B
  rw [Real.dist_eq] at N ⊢
  calc
    _=|(empirical (n+2) f-empirical (n+2) p.eval)+
      (empirical (n+2) p.eval-mixEval p.eval)+(mixEval p.eval-mixEval f)|:=by congr 1;ring
    _≤|empirical (n+2) f-empirical (n+2) p.eval|+
        |empirical (n+2) p.eval-mixEval p.eval|+
        |mixEval p.eval-mixEval f|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _<ε:=by rw [abs_sub_comm (mixEval p.eval) (mixEval f)];linarith

#print axioms actual_polynomial_limit
#print axioms actual_weak_limit
end AdS5CFT4.Perturbative.QSC.Hahn
