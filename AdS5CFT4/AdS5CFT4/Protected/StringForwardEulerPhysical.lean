import AdS5CFT4.Protected.StringForwardEulerRow
import Mathlib.Analysis.Normed.Group.Tannery
noncomputable section
namespace AdS5CFT4.Protected.StringForward
open Real Filter Set Finset
open scoped Topology
open AdS5CFT4.Localization.VirasoroEuler AdS5CFT4.Localization.VirasoroLowEnergy
open AdS5CFT4.Localization.IIBR4Constant (zeta)

lemma p_ge(j:ℕ):1≤p j:=by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) j]
lemma p_positive(j:ℕ):0<p j:=lt_of_lt_of_le zero_lt_one (p_ge j)
lemma scaled_box {x:ℝ}(hx:|x|≤1/4)(j:ℕ):|x/p j|≤1/4:=by
 rw [abs_div,abs_of_pos (p_positive j)]
 apply (div_le_iff₀ (p_positive j)).2;linarith [p_ge j]
def forwardRow(x y:ℝ)(j:ℕ):ℝ:=quot (arg (x/p j) (y/p j))/(p j^3*d (x/p j) (y/p j))
def pole(x:ℝ)(j:ℕ):ℝ:=2/(p j*(p j^2-x^2))
def Psum(x y:ℝ):ℝ:=∑'j,forwardRow x y j
lemma row_bound {x y:ℝ}(hx:|x|≤1/4)(hy:|y|≤1/4)(j:ℕ):‖forwardRow x y j‖≤8*(1/p j^3):=by
 have B:=actual_box (scaled_box hx j) (scaled_box hy j)
 have D:0<d (x/p j) (y/p j):=by linarith [B.1]
 have P:=pow_pos (p_positive j) 3
 rw [forwardRow,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos P D)]
 calc _≤4/(p j^3*d (x/p j) (y/p j)):=div_le_div_of_nonneg_right (quotient_bound B.2.1) (mul_pos P D).le
      _= (4/d (x/p j) (y/p j))/p j^3:=by ring
      _≤8*(1/p j^3):=by
       rw [mul_one_div];apply div_le_div_of_nonneg_right _ P.le
       exact (div_le_iff₀ D).2 (by linarith [B.1])
lemma row_summable {x y:ℝ}(hx:|x|≤1/4)(hy:|y|≤1/4):Summable (forwardRow x y):=
 Summable.of_norm_bounded ((spectrum (k:=3) (by decide)).summable.mul_left 8) (row_bound hx hy)
lemma row_scaled {x y:ℝ}(hx:|x|≤1/4)(hy:|y|≤1/4)(j:ℕ):
 row x j+row y j+row (-x-y) j=tri x y*forwardRow x y j:=by
 change lr (x/p j)+lr (y/p j)+lr ((-x-y)/p j)=_
 rw [show (-x-y)/p j= -(x/p j)-(y/p j) by ring,
  actual_log_row (scaled_box hx j) (scaled_box hy j),actual_restore]
 unfold forwardRow arg tri
 simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring
lemma zero_arg(x:ℝ)(j:ℕ):arg (x/p j) (0/p j)=0:=by simp [arg,tri]
lemma zero_den {x:ℝ}(hx:|x|≤1/4)(j:ℕ):0<d (x/p j) (0/p j):=by linarith [(actual_box (scaled_box hx j) (scaled_box (by norm_num:|(0:ℝ)|≤1/4) j)).1]
lemma row_zero(x:ℝ)(j:ℕ):forwardRow x 0 j=pole x j:=by
 have H:p j^3*d (x/p j) (0/p j)=p j*(p j^2-x^2):=by
  unfold d;rw [zero_div];field_simp [(p_positive j).ne'] <;>ring
 rw [forwardRow,zero_arg,show quot 0=2 by simp [quot],H,pole]
lemma row_cont {x:ℝ}(hx:|x|≤1/4)(j:ℕ):ContinuousAt (fun y=>forwardRow x y j) 0:=by
 let D:=fun y:ℝ=>d (x/p j) (y/p j)
 let T:=fun y:ℝ=>tri (x/p j) (y/p j)
 have H:Continuous D:=by dsimp [D,d];fun_prop
 have K:Continuous T:=by dsimp [T,tri];fun_prop
 have P:D 0≠0:=(zero_den hx j).ne'
 have A:Tendsto (fun y=>arg (x/p j) (y/p j)) (𝓝 0) (𝓝 0):=by
  have C:=K.continuousAt.div H.continuousAt P
  change Tendsto (fun y=>arg (x/p j) (y/p j)) (𝓝 0) (𝓝 (arg (x/p j) (0/p j))) at C
  rw [zero_arg] at C
  exact C
 have Q:=quotient_cont.tendsto.comp A
 have B:=((continuous_const.mul H : Continuous (fun y:ℝ=>p j^3*D y)).continuousAt (x:=0)).tendsto
 have G:=Q.div B (mul_ne_zero (pow_ne_zero 3 (p_positive j).ne') P)
 change Tendsto (fun y=>forwardRow x y j) (𝓝 0) (𝓝 (quot 0/(p j^3*d (x/p j) (0/p j)))) at G
 change Tendsto (fun y=>forwardRow x y j) (𝓝 0) (𝓝 (forwardRow x 0 j))
 have E:forwardRow x 0 j=quot 0/(p j^3*d (x/p j) (0/p j)):=by unfold forwardRow;rw [zero_arg]
 rw [E]
 exact G
lemma near_abs(q:ℝ)(hq:0<q):∀ᶠy:ℝ in 𝓝 0,|y|<q:=by
 simpa using (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by simpa using hq : |(0:ℝ)|<q)
lemma sum_cont {x:ℝ}(hx:|x|≤1/4):ContinuousAt (Psum x) 0:=by
 unfold ContinuousAt Psum
 apply tendsto_tsum_of_dominated_convergence ((spectrum (k:=3) (by decide)).summable.mul_left 8) (fun j=>(row_cont hx j).tendsto)
 filter_upwards [near_abs (1/4) (by norm_num)] with y hy j
 exact row_bound hx hy.le j
lemma actual_log_value {x y:ℝ}(hx:|x|≤1/4)(hy:|y|≤1/4):log (amplitude x y (-x-y))=tri x y*Psum x y:=by
 have Z:|-x-y|≤1/2:=(actual_box hx hy).2.2
 have H:=euler_limit (x:=x) (y:=y) (z:=-x-y) (by ring) (hx.trans (by norm_num)) (hy.trans (by norm_num)) Z
 simp_rw [row_scaled hx hy] at H
 have U:=(((row_summable hx hy).hasSum.mul_left (tri x y)).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
 exact tendsto_nhds_unique H U

def eq(a:ℝ):ℝ:=if a=0 then 1 else (exp a-1)/a
lemma exp_cont:ContinuousAt eq 0:=by
 rw [continuousAt_iff_punctured_nhds,show eq 0=1 by simp [eq]]
 have E:HasDerivAt exp 1 0:=by simpa using Real.hasDerivAt_exp 0
 apply E.tendsto_slope_zero.congr'
 filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with a ha
 have H:a≠0:=by simpa using ha
 simp [eq,H,smul_eq_mul,div_eq_mul_inv,mul_comm]
lemma exp_restore(a:ℝ):exp a-1=a*eq a:=by
 by_cases H:a=0
 · subst a;simp
 unfold eq;rw [if_neg H];field_simp
/-- Physical pole-subtracted forward response on a subthreshold open band. -/
theorem actual_forward {x:ℝ}(hx:|x|≤1/4)(hn:x≠0):
 Tendsto (fun y:ℝ=>(amplitude x y (-x-y)-1)/tri x y) (𝓝[≠] 0) (𝓝 (∑'j,pole x j)):=by
 have P: Tendsto (fun y=>tri x y) (𝓝 0) (𝓝 0):=by
  have H:Continuous (tri x):=by unfold tri;fun_prop
  have E:(tri x) 0=0:=by simp [tri]
  have T: Tendsto (tri x) (𝓝 0) (𝓝 ((tri x) 0)) := H.continuousAt.tendsto
  rw [E] at T
  exact T
 have T:=P.mul (sum_cont hx).tendsto
 simp only [zero_mul] at T
 have E:=exp_cont.tendsto.comp T
 have A:=E.mul (sum_cont hx).tendsto
 simp only [show eq 0=1 by simp [eq],one_mul,Function.comp_def] at A
 have B:Psum x 0=∑'j,pole x j:=by unfold Psum;simp_rw [row_zero]
 rw [B] at A
 apply (A.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [eventually_nhdsWithin_of_eventually_nhds (near_abs (1/4) (by norm_num)),eventually_nhdsWithin_of_eventually_nhds (near_abs (|x|/2) (by positivity)),self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with y hy hy2 hy0
 have H:y≠0:=by simpa using hy0
 have Z:-x-y≠0:=by
  intro h
  have E:y= -x:=by linarith
  rw [E,abs_neg] at hy2
  linarith [abs_pos.mpr hn]
 have M:tri x y≠0:=mul_ne_zero (mul_ne_zero hn H) Z
 have F:=amplitude_pos (hx.trans (by norm_num)) (hy.le.trans (by norm_num)) (actual_box hx hy.le).2.2
 rw [←exp_log F,actual_log_value hx hy.le,exp_restore]
 field_simp [M] <;>ring
#print axioms actual_log_value
#print axioms actual_forward
end AdS5CFT4.Protected.StringForward
