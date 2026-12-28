import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.PositiveStringMoment
open Real Filter Polynomial
open scoped Topology Polynomial Classical

def rref(j:ℕ):ℝ:=1/((j:ℝ)+1)
def xref(j:ℕ):ℝ:=rref j^2
def wref(j:ℕ):ℝ:=rref j^3
lemma rref_pos(j:ℕ):0<rref j:=by unfold rref;positivity
lemma rref_le(j:ℕ):rref j≤1:=by unfold rref;exact (div_le_one (show 0<(j:ℝ)+1 by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) j])
lemma xref_pos(j:ℕ):0<xref j:=by unfold xref;positivity [rref_pos j]
lemma xref_le(j:ℕ):xref j≤1:=pow_le_one₀ (rref_pos j).le (rref_le j)
lemma wref_pos(j:ℕ):0<wref j:=by unfold wref;positivity [rref_pos j]
lemma ref_sum:Summable wref:=by
 have H:=((Real.summable_one_div_nat_pow (p:=3)).2 (by decide)).comp_injective Nat.succ_injective
 apply H.congr;intro j;unfold wref rref;rw [div_pow];push_cast;norm_num
lemma ref_moment_sum(n:ℕ):Summable (fun j=>wref j*xref j^n):=
 Summable.of_nonneg_of_le (fun j=>mul_nonneg (wref_pos j).le (pow_nonneg (xref_pos j).le _))
 (fun j=>mul_le_of_le_one_right (wref_pos j).le (pow_le_one₀ (xref_pos j).le (xref_le j))) ref_sum

structure MomentData (ι:Type*) where
 weight:ι→ℝ
 point:ι→ℝ
 wpos:∀i,0<weight i
 xpos:∀i,0<point i
 moment:∀n:ℕ,HasSum (fun i=>weight i*point i^n) (∑'j,wref j*xref j^n)
variable {ι:Type*}
lemma mass_sum(M:MomentData ι):Summable M.weight:=by simpa using (M.moment 0).summable
/-- No prior support/discrete level assumption. -/
theorem forced_unit_interval(M:MomentData ι)(i:ι):M.point i≤1:=by
 have B(n:ℕ):M.weight i*M.point i^n≤∑'j,wref j:=by
   calc _≤∑'k,M.weight k*M.point k^n:=(M.moment n).summable.le_tsum i (fun j _=>mul_nonneg (M.wpos j).le (pow_nonneg (M.xpos j).le _))
        _=∑'j,wref j*xref j^n:=(M.moment n).tsum_eq
        _≤_:=(ref_moment_sum n).tsum_le_tsum (fun j=>mul_le_of_le_one_right (wref_pos j).le (pow_le_one₀ (xref_pos j).le (xref_le j))) ref_sum
 by_contra! h
 have E:=((tendsto_pow_atTop_atTop_of_one_lt h).const_mul_atTop (M.wpos i)).eventually_gt_atTop (∑'j,wref j)
 obtain ⟨n,hn⟩:=E.exists
 exact (not_lt_of_ge (B n)) hn

theorem full_polynomial_moments(M:MomentData ι)(p:ℝ[X]):∃v:ℝ,HasSum (fun i=>M.weight i*p.eval (M.point i)) v∧HasSum (fun j=>wref j*p.eval (xref j)) v:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
    obtain ⟨a,ap,ar⟩:=hp;obtain ⟨b,bp,br⟩:=hq
    refine ⟨a+b,?_,?_⟩
    · apply (ap.add bp).congr_fun;intro i;rw [eval_add];ring
    · apply (ar.add br).congr_fun;intro i;rw [eval_add];ring
 | monomial n c=>
    refine ⟨c*(∑'j,wref j*xref j^n),?_,?_⟩
    · apply ((M.moment n).mul_left c).congr_fun;intro i;rw [eval_monomial];ring
    · apply ((ref_moment_sum n).hasSum.mul_left c).congr_fun;intro i;rw [eval_monomial];ring

def bump(t:ℝ)(n:ℕ):ℝ[X]:=(1-(X-C t)^2)^n
lemma bump_eval(t x:ℝ)(n:ℕ):(bump t n).eval x=(1-(x-t)^2)^n:=by simp [bump]
lemma base_nonneg{x t:ℝ}(hx:0≤x)(h1:x≤1)(ht:0≤t)(ht1:t≤1):0≤1-(x-t)^2:=by
 have H:=mul_nonneg (show 0≤1-(x-t) by linarith) (show 0≤1+(x-t) by linarith)
 nlinarith
lemma bump_point_limit{x t:ℝ}(hx:0≤x)(h1:x≤1)(ht:0≤t)(ht1:t≤1)(w:ℝ):
 Tendsto (fun n:ℕ=>w*(1-(x-t)^2)^n) atTop (𝓝 (if x=t then w else 0)):=by
 by_cases h:x=t
 · subst x;simp
 · have H:=tendsto_pow_atTop_nhds_zero_of_lt_one (base_nonneg hx h1 ht ht1) (show 1-(x-t)^2<1 by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)])
   simpa [h] using H.const_mul w

def atom{κ:Type*}(w x:κ→ℝ)(t:ℝ):ℝ:=∑'i,if x i=t then w i else 0
lemma atom_summable{κ:Type*}(w x:κ→ℝ)(t:ℝ)(W:Summable w)(wp:∀i,0≤w i):Summable (fun i=>if x i=t then w i else 0):=
 Summable.of_nonneg_of_le (fun i=>by split_ifs <;>simp [wp i]) (fun i=>by split_ifs <;>simp [wp i]) W
lemma atom_limit{κ:Type*}(w x:κ→ℝ)(W:Summable w)(wp:∀i,0≤w i)(xp:∀i,0≤x i)(x1:∀i,x i≤1){t:ℝ}(ht:0≤t)(ht1:t≤1):
 Tendsto (fun n:ℕ=>∑'i,w i*(bump t n).eval (x i)) atTop (𝓝 (atom w x t)):=by
 unfold atom;simp_rw [bump_eval]
 apply tendsto_tsum_of_dominated_convergence W (fun i=>bump_point_limit (xp i) (x1 i) ht ht1 (w i))
 filter_upwards [] with n i
 rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wp i) (pow_nonneg (base_nonneg (xp i) (x1 i) ht ht1) _))]
 exact mul_le_of_le_one_right (wp i) (pow_le_one₀ (base_nonneg (xp i) (x1 i) ht ht1) (by nlinarith [sq_nonneg (x i-t)]))
/-- True mass of every atom, including unexpected candidate levels. -/
theorem exact_atoms(M:MomentData ι){t:ℝ}(ht:0≤t)(h1:t≤1):atom M.weight M.point t=atom wref xref t:=by
 have A:=atom_limit M.weight M.point (mass_sum M) (fun i=>(M.wpos i).le) (fun i=>(M.xpos i).le) (forced_unit_interval M) ht h1
 have B:=atom_limit wref xref ref_sum (fun i=>(wref_pos i).le) (fun i=>(xref_pos i).le) xref_le ht h1
 have E:(fun n:ℕ=>∑'i,M.weight i*(bump t n).eval (M.point i))=(fun n:ℕ=>∑'j,wref j*(bump t n).eval (xref j)):=by
   funext n;obtain ⟨v,L,R⟩:=full_polynomial_moments M (bump t n);rw [L.tsum_eq,R.tsum_eq]
 rw [E] at A;exact tendsto_nhds_unique A B
#print axioms forced_unit_interval
#print axioms full_polynomial_moments
#print axioms exact_atoms
end AdS5CFT4.Protected.PositiveStringMoment
