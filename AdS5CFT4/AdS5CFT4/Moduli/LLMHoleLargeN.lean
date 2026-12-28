import AdS5CFT4.Moduli.LLMCoherentBerry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The free coherent giant measures the angular momentum of an actual
hole in the droplet. On the macroscopic scale |z|²=aN one obtains
J/N→max(1−a,0) for the Schur charge J=N−E[j]. The edge a=1 is
included by monotonicity, not by assuming a step function at the edge. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Real Filter Finset Set
open scoped Topology BigOperators
def excited(N:ℕ)(t:ℝ):ℝ:=((N:ℝ)-angle N t)
theorem probability_charge(N:ℕ)(t:ℝ)(h:0≤t):
    (∑j∈range (N+1),((N:ℝ)-(j:ℝ))*basisWeight j t)/moment N 0 t=excited N t:=by
  simp only [sub_mul,sum_sub_distrib,←mul_sum];unfold excited angle moment
  simp only [pow_zero,pow_one,one_mul]
  have nz:= (total_pos N h).ne';unfold moment at nz;simp only [pow_zero,one_mul] at nz
  field_simp

theorem cap(N:ℕ){t:ℝ}(h:0≤t):angle N t≤N:=by
  rw [angle,div_le_iff₀ (total_pos N h)];unfold moment;rw [mul_sum]
  apply sum_le_sum;intro j hj;simp only [pow_zero,pow_one,one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)) (by unfold basisWeight;positivity)
theorem monotone_angle (N:ℕ):MonotoneOn (angle N) (Ici 0):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x hx↦(angle_slope N hx).continuousAt.continuousWithinAt
  · rw [interior_Ici];exact fun x hx↦(angle_slope N (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici];exact fun x hx↦curvature_nonnegative N hx

theorem cutoff_abs (N:ℕ)(t:ℝ):LLM.seaProfile (N+1) t=exp (-t)*moment N 0 t:=by
  simp [LLM.seaProfile,LLM.weight,moment,basisWeight,mul_sum,mul_div_assoc]
theorem poisson_first(N:ℕ)(t:ℝ):exp (-t)*moment N 1 t=t*LLM.seaProfile N t:=by
  unfold moment LLM.seaProfile
  rw [sum_range_succ',mul_sum]
  simp only [pow_one,Nat.cast_zero,zero_mul,add_zero]
  rw [mul_sum]
  apply sum_congr rfl;intro j _
  simp only [LLM.weight,basisWeight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];field_simp <;> ring
theorem mean_ratio(N:ℕ)(t:ℝ):
    angle N t=t*LLM.seaProfile N t/LLM.seaProfile (N+1) t:=by
  rw [←poisson_first,cutoff_abs,angle,mul_div_mul_left _ _ (exp_pos _).ne']
theorem bulk_inside {a:ℝ}(ha:0<a)(one:a<1):
    Tendsto (fun N:ℕ↦angle N (a*N)/(N:ℝ)) atTop (𝓝 a):=by
  have h:=LLM.sharp_disk_limit ha one.ne
  rw [if_pos one] at h
  have succ:Tendsto (fun N:ℕ↦LLM.seaProfile (N+1) (a*N)) atTop (𝓝 1):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    · intro n;dsimp only;unfold LLM.seaProfile;rw [sum_range_succ];exact le_add_of_nonneg_right (LLM.weights_nonneg (by positivity) _)
    · exact fun n↦(LLM.bounded_sea _ (by positivity)).2
  have v:=(h.const_mul a).div succ (by norm_num)
  simp only [mul_one,div_one] at v
  apply v.congr';filter_upwards [eventually_gt_atTop 0] with N hN
  change a*LLM.seaProfile N (a*N)/LLM.seaProfile (N+1) (a*N)=_
  rw [mean_ratio]
  have q:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  by_cases z:LLM.seaProfile (N+1) (a*N)=0
  · simp [z]
  · field_simp

theorem capped_edge {a:ℝ}(ha:1≤a):
    Tendsto (fun N:ℕ↦angle N (a*N)/(N:ℝ)) atTop (𝓝 1):=by
  apply Metric.tendsto_nhds.mpr;intro ε εp
  let δ:=min (ε/2) (1/2)
  have dp:0<δ:=lt_min (by linarith) (by norm_num)
  have dh:δ≤ε/2:=min_le_left _ _;have d1:δ≤1/2:=min_le_right _ _
  have hb:0<1-δ:=by linarith
  have far:1-δ<1:=by linarith
  have conv:=Metric.tendsto_nhds.mp (bulk_inside hb far) δ dp
  filter_upwards [conv,eventually_gt_atTop 0] with N hn hp
  have nr:(0:ℝ)<N:=by exact_mod_cast hp
  rw [Real.dist_eq,abs_lt] at hn ⊢
  have up:angle N (a*N)/(N:ℝ)≤1:=(div_le_one nr).mpr (cap N (mul_nonneg (by linarith) nr.le))
  have lo:=monotone_angle N (a:=(1-δ)*N) (b:=a*N) (mul_nonneg hb.le nr.le) (mul_nonneg (by linarith) nr.le) (mul_le_mul_of_nonneg_right (by linarith) nr.le)
  have low:=div_le_div_of_nonneg_right lo nr.le
  constructor <;>linarith
theorem sym_charge_limit {a:ℝ}(ha:0<a):
    Tendsto (fun N:ℕ↦excited N (a*N)/(N:ℝ)) atTop (𝓝 (max (1-a) 0)):=by
  have adjust:(fun N:ℕ↦excited N (a*N)/(N:ℝ))=ᶠ[atTop] fun N:ℕ↦1-angle N (a*N)/(N:ℝ):=by
    filter_upwards [eventually_gt_atTop 0] with N h;unfold excited
    rw [sub_div,div_self (by exact_mod_cast h.ne')]
  apply Filter.Tendsto.congr' adjust.symm
  by_cases inside:a<1
  · rw [max_eq_left (by linarith)];exact (bulk_inside ha inside).const_sub 1
  · rw [max_eq_right (by linarith)];simpa using (capped_edge (le_of_not_gt inside)).const_sub 1
#print axioms sym_charge_limit
end AdS5CFT4.Moduli.LLM.Hole
