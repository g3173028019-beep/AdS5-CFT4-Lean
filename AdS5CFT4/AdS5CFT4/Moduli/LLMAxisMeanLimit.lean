import AdS5CFT4.Moduli.LLMAxisMean
import AdS5CFT4.Moduli.LLMAxisKernelIntegral
import AdS5CFT4.Moduli.LLMGraySea
/-! Actual finite-rank microscopic axial mean and its distinction
from the fixed-height coarse-grained LLM readout. No infinite
probability-space coupling is needed for these first moments. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real Finset MeasureTheory Filter Set
open scoped BigOperators Topology

def strideSea(N d:ℕ)(s:ℝ):ℝ:=∑k∈range N,LLM.weight s (d*k)

theorem gamma_weight_poisson(k:ℕ)(s:ℝ):gammaWeight k s=LLM.weight s k:=by
 unfold gammaWeight LLM.weight
 ring

theorem actual_mean_radial_sum {c:ℝ}(cp:0<c)(N d:ℕ):
 (∑i:Fin N,gammaMoment (d*i.val) (axisRadial c))=
   ∫s in Ioi (0:ℝ),axisRadial c s*strideSea N d s:=by
 unfold strideSea
 simp_rw [mul_sum,←gamma_weight_poisson]
 rw [integral_finsetSum _ (fun i _=>gamma_axis_int (d*i) cp)]
 rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>gammaMoment (d*i) (axisRadial c))]
 rfl

theorem stride_vacuum(N:ℕ)(s:ℝ):strideSea N 1 s=seaProfile N s:=by simp [strideSea,seaProfile]
theorem stride_stair(N:ℕ)(s:ℝ):strideSea N 2 s=evenSea N s:=rfl

theorem stride_cont(N d:ℕ):Continuous (strideSea N d):=by
 unfold strideSea
 apply continuous_finsetSum
 intro k _
 unfold LLM.weight
 fun_prop

theorem vacuum_moment_limit {c:ℝ}(cp:0<c):
 Tendsto (fun N:ℕ=>∫s in Ioi (0:ℝ),axisRadial c s*strideSea N 1 s) atTop (𝓝 1):=by
 have J:=tendsto_integral_filter_of_dominated_convergence
   (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
   (F:=fun N s=>axisRadial c s*strideSea N 1 s) (f:=axisRadial c)
   (axisRadial c)
   (.of_forall fun N=>((axis_cont cp).mul (stride_cont N 1)).aestronglyMeasurable)
   ?_ (micro_mass cp).1 ?_
 · rwa [(micro_mass cp).2] at J
 · filter_upwards with N
   filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
   have B:=bounded_sea N (show 0≤s from (show 0<s from hs).le)
   rw [stride_vacuum,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (micro_positive cp s).le B.1)]
   exact mul_le_of_le_one_right (micro_positive cp s).le B.2
 · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
   have T: Tendsto (fun N=>strideSea N 1 s) atTop (𝓝 1):=by
    simp_rw [stride_vacuum]
    exact (weights_sum (show 0≤s from (show 0<s from hs).le)).tendsto_sum_nat
   simpa using T.const_mul (axisRadial c s)

theorem stair_moment_limit {c:ℝ}(cp:0<c):
 Tendsto (fun N:ℕ=>∫s in Ioi (0:ℝ),axisRadial c s*strideSea N 2 s) atTop
  (𝓝 (∫s in Ioi (0:ℝ),axisRadial c s*((1+exp (-2*s))/2))) :=by
 have J:=tendsto_integral_filter_of_dominated_convergence
   (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
   (F:=fun N s=>axisRadial c s*strideSea N 2 s)
   (f:=fun s=>axisRadial c s*((1+exp (-2*s))/2))
   (axisRadial c)
   (.of_forall fun N=>((axis_cont cp).mul (stride_cont N 2)).aestronglyMeasurable)
   ?_ (micro_mass cp).1 ?_
 · exact J
 · filter_upwards with N
   filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
   have hs0:0≤s:=(show 0<s from hs).le
   have B:=gray_error N hs0
   have C:=bounded_sea (2*N) hs0
   rw [stride_stair,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (micro_positive cp s).le B.2.2.1)]
   exact mul_le_of_le_one_right (micro_positive cp s).le (B.2.2.2.trans C.2)
 · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
   simpa [stride_stair,evenSea,neg_mul] using ((even_and_odd_total s).1.tendsto_sum_nat).const_mul (axisRadial c s)

theorem stair_integral_value {c:ℝ}(cp:0<c):
 (∫s in Ioi (0:ℝ),axisRadial c s*((1+exp (-2*s))/2)) =
   (1+∫s in Ioi (0:ℝ),axisRadial c s*exp (-2*s))/2:=by
 have M:IntegrableOn (fun s=>axisRadial c s*exp (-2*s)) (Ioi 0):=by
  simp_rw [mul_comm (axisRadial c _)]
  apply (micro_mass cp).1.bdd_mul (by fun_prop :
     AEStronglyMeasurable (fun s:ℝ=>exp (-2*s)) (volume.restrict (Ioi 0)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le,exp_le_one_iff]
  have hs0:0<s:=hs
  linarith
 have E(s:ℝ):axisRadial c s*((1+exp (-2*s))/2)=
   (axisRadial c s+axisRadial c s*exp (-2*s))/2:=by ring
 simp_rw [E]
 rw [integral_div,integral_add (micro_mass cp).1 M,(micro_mass cp).2]

theorem actual_vacuum_mean_limit {c:ℝ}(cp:0<c):
 Tendsto (fun n:ℕ=>(expect (fun i:Fin (n+2)=>i.val)
   (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re) atTop (𝓝 (-1/2)):=by
 have J:=((vacuum_moment_limit cp).comp (tendsto_add_atTop_nat 2)).const_sub (1/2:ℝ)
 rw [show (1/2:ℝ)-1= -1/2 by norm_num] at J
 apply J.congr
 intro n
 rw [actual_axis_mean Fin.val_injective cp]
 have E:=actual_mean_radial_sum cp (n+2) 1
 simpa using congrArg (fun z:ℝ=>1/2-z) E.symm

theorem actual_stair_mean_limit {c:ℝ}(cp:0<c):
 Tendsto (fun n:ℕ=>(expect (fun i:Fin (n+2)=>2*i.val)
   (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re) atTop
    (𝓝 (-(∫s in Ioi (0:ℝ),axisRadial c s*exp (-2*s))/2)):=by
 have J:=((stair_moment_limit cp).comp (tendsto_add_atTop_nat 2)).const_sub (1/2:ℝ)
 rw [stair_integral_value cp,show (1/2:ℝ)-(1+∫s in Ioi (0:ℝ),axisRadial c s*exp (-2*s))/2=
    -(∫s in Ioi (0:ℝ),axisRadial c s*exp (-2*s))/2 by ring] at J
 apply J.congr
 intro n
 rw [actual_axis_mean (fun i j h=>Fin.ext (by omega)) cp]
 exact congrArg (fun z:ℝ=>1/2-z) (actual_mean_radial_sum cp (n+2) 2).symm

theorem actual_stair_mean_nonzero {c:ℝ}(cp:0<c):
 -(∫s in Ioi (0:ℝ),axisRadial c s*exp (-2*s))/2<0:=by
 have P:=micro_exp_weight cp
 linarith

#print axioms actual_vacuum_mean_limit
#print axioms actual_stair_mean_limit
#print axioms actual_stair_mean_nonzero
end AdS5CFT4.Moduli.LLM.Probe
