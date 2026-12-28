import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.F1GlobalVacuum
open Real Filter Set Finset
open scoped Topology BigOperators
/-- Physical global time energy exponential regulator x=e^(−ε/2).
The complete normalizable frequencies/multiplicities are the explicit
standard input hep-th/0001204v3 Eq4.20 and 4.21. -/
def term (x:ℝ)(n:ℕ):ℝ:=
 (5*((n:ℝ)+1)*x^(2*n+2)+3*((n:ℝ)+2)*x^(2*n+4)-8*((n:ℝ)+3/2)*x^(2*n+3))/2
def energy(x:ℝ):ℝ:=∑'n:ℕ,term x n
def closed(x:ℝ):ℝ:=x^2*(1-x)*(3*x+5)/(2*(1+x)^2)
private lemma sq_lt {x:ℝ}(xp:0<x)(xl:x<1):‖x^2‖<1:=by
 rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
 nlinarith [mul_pos xp (sub_pos.mpr xl)]
lemma tower_sum {x:ℝ}(xp:0<x)(xl:x<1)(d:ℕ)(a:ℝ):
 HasSum (fun n:ℕ=>((n:ℝ)+a)*x^(2*n+d))
   (x^d*(x^2/(1-x^2)^2+a/(1-x^2))):=by
 have H:=hasSum_coe_mul_geometric_of_norm_lt_one (𝕜:=ℝ) (sq_lt xp xl)
 have G:= (hasSum_geometric_of_norm_lt_one (ξ:=x^2) (sq_lt xp xl)).mul_left a
 have S:=(H.add G).mul_left (x^d)
 convert S using 1
 · funext n;rw [pow_add,pow_mul];ring
 · ring
theorem actual_energy_sum {x:ℝ}(xp:0<x)(xl:x<1):HasSum (term x) (closed x):=by
 have A:=(tower_sum xp xl 2 1).mul_left 5
 have B:=(tower_sum xp xl 4 2).mul_left 3
 have C:=(tower_sum xp xl 3 (3/2)).mul_left 8
 have S:=((A.add B).sub C).mul_left (1/2:ℝ)
 convert S using 1
 · funext n;unfold term;ring
 · unfold closed
   have xn:1-x^2≠0:=by have Q:=sq_lt xp xl;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)] at Q;linarith
   have D:1+x≠0:=by positivity
   field_simp [xn,D] <;>ring
theorem energy_exact {x:ℝ}(xp:0<x)(xl:x<1):energy x=closed x:=(actual_energy_sum xp xl).tsum_eq
theorem finite_energy_positive {x:ℝ}(xp:0<x)(xl:x<1):0<energy x:=by rw [energy_exact xp xl];unfold closed;positivity
def regulated(ε:ℝ):ℝ:=energy (exp (-ε/2))
theorem actual_physical_vacuum_limit:Tendsto regulated (𝓝[>] (0:ℝ)) (𝓝 0):=by
 have C:ContinuousAt (fun ε:ℝ=>closed (exp (-ε/2))) 0:=by unfold closed;fun_prop (disch:=norm_num)
 have E:closed (exp (-(0:ℝ)/2))=0:=by simp [closed]
 have H:Tendsto (fun ε:ℝ=>closed (exp (-ε/2))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
   simpa only [E] using C.continuousWithinAt (s:=Ioi 0) |>.tendsto
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with ε ep
 have e:0<ε:=ep
 unfold regulated
 rw [energy_exact (exp_pos _) (exp_lt_one_iff.mpr (by linarith))]
/-- Graded one-particle mode trace is not the vacuum energy or full partition. -/
def gradeTerm(x:ℝ)(n:ℕ):ℝ:=5*x^(2*n+2)+3*x^(2*n+4)-8*x^(2*n+3)
def gradedTrace(x:ℝ):ℝ:=∑'n:ℕ,gradeTerm x n
def gradeClosed(x:ℝ):ℝ:=x^2*(5-3*x)/(1+x)
theorem actual_grade_sum {x:ℝ}(xp:0<x)(xl:x<1):HasSum (gradeTerm x) (gradeClosed x):=by
 have H:=hasSum_geometric_of_norm_lt_one (ξ:=x^2) (sq_lt xp xl)
 have C:=H.mul_left (5*x^2+3*x^4-8*x^3)
 convert C using 1
 · funext n;unfold gradeTerm;repeat rw [pow_add x (2*n)];simp only [pow_mul];ring
 · unfold gradeClosed
   have xn:1-x^2≠0:=by have Q:=sq_lt xp xl;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)] at Q;linarith
   have D:1+x≠0:=by positivity
   field_simp [xn,D] <;>ring
theorem actual_grade_limit:Tendsto gradedTrace (𝓝[<] (1:ℝ)) (𝓝 1):=by
 have C:ContinuousAt gradeClosed (1:ℝ):=by unfold gradeClosed;fun_prop (disch:=norm_num)
 have E:gradeClosed 1=1:=by norm_num [gradeClosed]
 have H:Tendsto gradeClosed (𝓝[<](1:ℝ)) (𝓝 1):=by simpa only [E] using C.continuousWithinAt (s:=Iio 1) |>.tendsto
 apply H.congr'
 have P:∀ᶠ x:ℝ in 𝓝[<](1:ℝ),0<x:=(eventually_gt_nhds (by norm_num: (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
 filter_upwards [P,self_mem_nhdsWithin] with x xp xl
 exact (actual_grade_sum xp xl).tsum_eq.symm
theorem equal_index_cut(N:ℕ):
 ∑n∈range N,((5*((n:ℝ)+1)+3*((n:ℝ)+2)-8*((n:ℝ)+3/2))/2)= -(N:ℝ)/2:=by
 have E(n:ℕ):(5*((n:ℝ)+1)+3*((n:ℝ)+2)-8*((n:ℝ)+3/2))/2= -(1:ℝ)/2:=by ring
 simp_rw [E,sum_const,card_range,nsmul_eq_mul]
 ring
#print axioms actual_energy_sum
#print axioms actual_physical_vacuum_limit
#print axioms actual_grade_sum
#print axioms actual_grade_limit
#print axioms equal_index_cut
end AdS5CFT4.Moduli.F1GlobalVacuum
