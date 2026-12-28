import AdS5CFT4.Moduli.SphereThermalTrace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Ordinary signed zero-point energy of the free conformal fields on a
round S³ cylinder. All fields use the same physical energy cutoff
exp(−ε E); no supersymmetric index or independent species cutoffs.
The shell dimensions are the actual on-shell singleton spaces above.
The free cylinder state-operator map is the common input. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open Real Filter Set Module
open scoped Topology BigOperators

def zeroPointShell (y:ℝ)(n:ℕ):ℝ:=
  ((6*(finrank ℂ (descend 0 0 n):ℝ)*(n+1)*y^2+
   ((finrank ℂ (descend 2 0 n)+finrank ℂ (descend 0 2 n):ℕ):ℝ)*(n+2)*y^4-
   4*((finrank ℂ (descend 1 0 n)+finrank ℂ (descend 0 1 n):ℕ):ℝ)*((n:ℝ)+3/2)*y^3)/2)*(y^2)^n

theorem cubic_geometric {r:ℝ}(hr:‖r‖<1):
    HasSum (fun n:ℕ=>(n:ℝ)^3*r^n) (r*(1+4*r+r^2)/(1-r)^4):=by
  have h:=hasSum_pow_mul_geometric_of_norm_lt_one 3 hr
  have hne:1-r≠0:=by have p:=abs_lt.mp (by simpa [Real.norm_eq_abs] using hr); linarith [p.2]
  convert h using 1
  norm_num [Finset.sum_range_succ,Nat.stirlingSecond]
  field_simp [hne];ring

theorem cubic_trace (A B C D r:ℝ)(hr:‖r‖<1):
    HasSum (fun n:ℕ=>(A*(n:ℝ)^3+B*n^2+C*n+D)*r^n)
      (A*(r*(1+4*r+r^2)/(1-r)^4)+B*(r*(1+r)/(1-r)^3)+C*(r/(1-r)^2)+D*(1-r)⁻¹):=by
  have h:=(((cubic_geometric hr).mul_left A).add
    ((hasSum_sq_mul_geometric_of_norm_lt_one hr).mul_left B)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left C)
  have h:=h.add ((hasSum_geometric_of_norm_lt_one hr).mul_left D)
  convert h using 1
  funext n; ring

theorem actual_zero_point {y:ℝ}(hy:0≤y)(h1:y<1):
    HasSum (zeroPointShell y) (3*y^2/(1+y)^4):=by
  have hq:y^2<1:=pow_lt_one₀ hy h1 (by decide)
  have hr:‖y^2‖<1:=by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)] using hq
  have h:=cubic_trace (3*y^2+y^4-4*y^3) (9*y^2+6*y^4-18*y^3)
    (9*y^2+11*y^4-26*y^3) (3*y^2+6*y^4-12*y^3) (y^2) hr
  convert h using 1
  · funext n
    rw [zeroPointShell,(free_shells n).1,(free_shells n).2.1,(free_shells n).2.2]
    push_cast;ring
  · field_simp [(sub_pos.mpr hq).ne',(show 1+y≠0 by positivity)];ring

def regulatedEnergy(L color eps:ℝ):ℝ:=color/L*∑' n,zeroPointShell (exp (-eps/(2*L))) n

theorem common_energy_cutoff {L eps:ℝ}(lp:0<L)(ep:0<eps)(color:ℝ):
    regulatedEnergy L color eps=color/L*(3*exp (-eps/(2*L))^2/(1+exp (-eps/(2*L)))^4):=by
  unfold regulatedEnergy
  rw [(actual_zero_point (exp_pos _).le (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ep) (by positivity)))).tsum_eq]

theorem free_vacuum_energy {L:ℝ}(lp:0<L)(color:ℝ):
    Tendsto (regulatedEnergy L color) (𝓝[>] 0) (𝓝 (3*color/(16*L))):=by
  have t:Tendsto (fun eps:ℝ=>exp (-eps/(2*L))) (𝓝 0) (𝓝 1):=by
    have h:Continuous (fun eps:ℝ=>exp (-eps/(2*L))):=by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto
  have q:=(((t.pow 2).const_mul 3).div ((t.const_add 1).pow 4) (by norm_num)).const_mul (color/L)
  have e:color/L*(3*1^2/(1+1)^4)=3*color/(16*L):=by ring
  rw [e] at q
  apply (q.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps hp
  exact (common_energy_cutoff lp hp color).symm
#print axioms actual_zero_point
#print axioms free_vacuum_energy
end AdS5CFT4.Moduli.Letters
