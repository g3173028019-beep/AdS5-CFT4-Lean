import AdS5CFT4.Perturbative.NestedGluonEnergyBessel
import AdS5CFT4.Perturbative.BESCuspDressingKernel

/-! Selected actual source BES kernel at the regular zero endpoint,
including independently measured quadratic even Bessel coefficient
and the true doubled dressing order. These global estimates precede
the real unbounded thermal limit; no formal series inversion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.NestedGluon (bessel0_second)
set_option backward.isDefEq.respectTransparency false

theorem K0_edge_symm(g t s:ℝ):K0 g t s=K0 g s t:=by
  unfold K0
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem K1_edge_zero_right(g t:ℝ):K1 g t 0=0:=by simp [K1,bessel1_zero]

theorem K0_edge_second(g t:ℝ):|K0 g t 0-(1/2-g^2*t^2/4)|≤g^4*t^4/9:=by
  let f:ℝ→ℝ:=fun r=>r*(bessel0 (g*r*t)-(1-(g*r*t)^2))
  have X:Continuous (fun r:ℝ=>g*r*t):=(continuous_const.mul continuous_id).mul continuous_const
  have C1:Continuous (fun r:ℝ=>r*bessel0 (g*r*t)):=continuous_id.mul (continuous_bessel0.comp X)
  have C2:Continuous (fun r:ℝ=>r*(1-(g*r*t)^2)):=continuous_id.mul (continuous_const.sub (X.pow 2))
  have F:Continuous f:=continuous_id.mul ((continuous_bessel0.comp X).sub (continuous_const.sub (X.pow 2)))
  have C3:Continuous (fun r:ℝ=>(g^2*t^2)*r^3):=continuous_const.mul (continuous_id.pow 3)
  have J:(∫r in (0:ℝ)..1,r*(1-(g*r*t)^2))=1/2-g^2*t^2/4:=by
    rw [show (fun r:ℝ=>r*(1-(g*r*t)^2))=fun r=>r-(g^2*t^2)*r^3 by funext r;ring,
      intervalIntegral.integral_sub (show IntervalIntegrable (fun r:ℝ=>r) volume 0 1 from continuous_id.intervalIntegrable _ _)
        (C3.intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  have E:K0 g t 0-(1/2-g^2*t^2/4)=∫r in (0:ℝ)..1,f r:=by
    unfold K0 f
    simp only [mul_zero,bessel0_zero,mul_one]
    rw [←J,←intervalIntegral.integral_sub (C1.intervalIntegrable _ _) (C2.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [E]
  have H:=weighted_abs f F 5 ((2/3)*g^4*t^4) (fun r R=>by
    unfold f
    rw [abs_mul,abs_of_nonneg R.1]
    calc _≤r*((2/3)*(g*r*t)^4):=mul_le_mul_of_nonneg_left (bessel0_second _) R.1
         _=_:=by ring)
  convert H using 1 <;>norm_num <;>ring

def edge(g t:ℝ):ℝ:=(K0 g t 0-1/2)/g^2
def sourceJet(g t:ℝ):ℝ:=(Kfull g t 0-1/2)/g^2

theorem edge_bound {g:ℝ}(G:g≠0)(t:ℝ):|edge g t|≤t^2/2:=by
  unfold edge
  rw [abs_div,abs_of_pos (sq_pos_of_ne_zero G)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero G)).2
  exact (K0_deficit g t 0).trans_eq (by ring)

theorem source_edge(g t:ℝ):Kfull g t 0=K0 g t 0+Kd g t 0:=by simp [Kfull,Kmain,K1_edge_zero_right]
theorem output_edge(g t:ℝ):Kfull g 0 t=K0 g t 0:=by
  rw [Kfull,Kmain,Kd_zero_left,K1_zero_left,add_zero,add_zero,K0_edge_symm]

theorem edge_limit(t:ℝ):Tendsto (fun g:ℝ=>edge g t) (𝓝[>] 0) (𝓝 (-t^2/4)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g:ℝ=>g^2*t^4/9) (Eventually.of_forall (fun _=>abs_nonneg _))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
    have P:0<g:=G
    have E:edge g t-(-t^2/4)=(K0 g t 0-(1/2-g^2*t^2/4))/g^2:=by
      unfold edge
      field_simp [P.ne'] <;>ring
    rw [E,abs_div,abs_of_pos (sq_pos_of_pos P)]
    apply (div_le_iff₀ (sq_pos_of_pos P)).2
    exact (K0_edge_second g t).trans_eq (by ring)
  · have C:Continuous (fun g:ℝ=>g^2*t^4/9):=by fun_prop
    simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds

theorem dress_edge_bound {g:ℝ}(G:g≠0)(t:ℝ):|Kd g t 0/g^2|≤g^2*|t| *moment 2:=by
  rw [abs_div,abs_of_pos (sq_pos_of_ne_zero G)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero G)).2
  exact (Kd_small g t 0).trans_eq (by ring)

theorem sourceJet_bound {g:ℝ}(G:g≠0)(t:ℝ):
    |sourceJet g t|≤t^2/2+g^2*|t| *moment 2:=by
  unfold sourceJet
  rw [source_edge,show (K0 g t 0+Kd g t 0-1/2)/g^2=edge g t+Kd g t 0/g^2 by unfold edge;ring]
  exact (abs_add_le _ _).trans (add_le_add (edge_bound G t) (dress_edge_bound G t))

theorem sourceJet_limit(t:ℝ):Tendsto (fun g:ℝ=>sourceJet g t) (𝓝[>] 0) (𝓝 (-t^2/4)):=by
  have D:Tendsto (fun g:ℝ=>Kd g t 0/g^2) (𝓝[>] 0) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (g:=fun g:ℝ=>g^2*|t| *moment 2) (Eventually.of_forall (fun _=>abs_nonneg _))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
      exact dress_edge_bound (ne_of_gt G) t
    · have C:Continuous (fun g:ℝ=>g^2*|t| *moment 2):=by fun_prop
      simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds
  have E:= (edge_limit t).add D
  convert E using 1
  · funext g;unfold sourceJet edge;rw [source_edge];ring
  · ring

#print axioms K0_edge_second
#print axioms sourceJet_limit
end AdS5CFT4.Perturbative.BES.Cusp
