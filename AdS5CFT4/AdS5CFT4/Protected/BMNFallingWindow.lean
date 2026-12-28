import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Uniform logarithmic error for a growing falling-factorial packet
For a packet of J+1 adjacent occupied levels displaced by b, the linear
logarithmic cumulant is exact up to 2(J+1)(J/N)^2. It is independent of
the location b in the entire physical interval [0,J]. This quantitatively
separates the fixed-winding planar limit from the BMN window J²/N=O(1). -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace.BMN
open Real Filter Finset
open scoped Topology Classical
def ladder(N J b:ℕ):ℝ:=((N+b).descFactorial (J+1):ℝ)/(N:ℝ)^(J+1)
def shift(N b i:ℕ):ℝ:=((b:ℝ)-i)/N
def first(N J b:ℕ):ℝ:=((J:ℝ)+1)*((b:ℝ)-J/2)/N
def remainder(N J:ℕ):ℝ:=2*((J:ℝ)+1)*((J:ℝ)/N)^2
lemma offset_bound {N J b i:ℕ}(hn:0<N)(hb:b≤J)(hi:i≤J):
 |shift N b i|≤(J:ℝ)/N:=by
 have n:0<(N:ℝ):=by exact_mod_cast hn
 unfold shift;rw [abs_div,abs_of_pos n];apply div_le_div_of_nonneg_right _ n.le
 rw [abs_le];constructor
 · have v:(i:ℝ)≤J:=by exact_mod_cast hi
   linarith [Nat.cast_nonneg (α:=ℝ) b]
 · have v:(b:ℝ)≤J:=by exact_mod_cast hb
   linarith [Nat.cast_nonneg (α:=ℝ) i]
lemma product_read {N J:ℕ}(hn:0<N)(hJ:J≤N)(b:ℕ):ladder N J b=∏i∈range (J+1),(1+shift N b i):=by
 unfold ladder;rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
 rw [←show (∏i∈range (J+1),(N:ℝ))=(N:ℝ)^(J+1) by simp,←prod_div_distrib]
 apply prod_congr rfl;intro i hi
 rw [Nat.cast_sub (by have:=mem_range.mp hi;omega)]
 unfold shift;push_cast;field_simp [show (N:ℝ)≠0 by exact_mod_cast hn.ne'];ring
lemma shift_pos {N J b i:ℕ}(hn:0<N)(hb:b≤J)(hi:i≤J)(half:(J:ℝ)/N≤1/2):
 0<1+shift N b i:=by
 have e:|shift N b i|≤1/2:=(offset_bound hn hb hi).trans half
 linarith [(abs_le.mp e).1]
lemma packet_pos {N J b:ℕ}(hn:0<N)(hJ:J≤N)(hb:b≤J)(half:(J:ℝ)/N≤1/2):
 0<ladder N J b:=by
 rw [product_read hn hJ];exact prod_pos (fun i hi=>shift_pos hn hb (by have:=mem_range.mp hi;omega) half)
lemma log_remainder {t:ℝ}(h:|t|≤1/2):|log (1+t)-t|≤2*t^2:=by
 have v:=abs_log_sub_add_sum_range_le (x:=-t) (by rw [abs_neg];linarith) 1
 have a:|-t+log (1+t)|≤|t|^2/(1-|t|):=by simpa [sub_neg_eq_add] using v
 rw [sub_eq_neg_add];apply a.trans
 rw [sq_abs,div_le_iff₀ (by linarith:0<1-|t|)]
 nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤1-2*|t| by linarith)]
lemma index_sum (J:ℕ):(∑i∈range (J+1),(i:ℝ))=(J:ℝ)*(J+1)/2:=by
 induction J with
 | zero=>simp
 | succ J ih=>rw [sum_range_succ,ih];push_cast;ring
lemma shift_sum (N J b:ℕ):(∑i∈range (J+1),shift N b i)=first N J b:=by
 unfold shift first;rw [←sum_div,sum_sub_distrib,sum_const,card_range,index_sum]
 push_cast;ring
theorem log_ladder {N J b:ℕ}(hn:0<N)(hJ:J≤N)(hb:b≤J)(half:(J:ℝ)/N≤1/2):
 |log (ladder N J b)-first N J b|≤remainder N J:=by
 rw [product_read hn hJ,Real.log_prod (fun i hi=>(shift_pos hn hb (by have:=mem_range.mp hi;omega) half).ne'),
   ←shift_sum,←sum_sub_distrib]
 calc
  _≤∑i∈range (J+1),|log (1+shift N b i)-shift N b i|:=Finset.abs_sum_le_sum_abs _ _
  _≤∑i∈range (J+1),2*((J:ℝ)/N)^2:=by
     apply sum_le_sum;intro i hi
     have a:=offset_bound hn hb (show i≤J by have:=mem_range.mp hi;omega)
     apply (log_remainder (a.trans half)).trans
     rw [←sq_abs (shift N b i)];gcongr
  _=remainder N J:=by simp [remainder];ring
/-- The standard double-scaling regime is stated with diverging charge and
its independent finite genus-counting parameter. -/
structure Window (J:ℕ→ℕ) (g:ℝ):Prop where
 charge:Tendsto (fun N=>(J N:ℝ)) atTop atTop
 genus:Tendsto (fun N=>(J N:ℝ)^2/N) atTop (𝓝 g)
lemma small_charge {J:ℕ→ℕ}{g:ℝ}(w:Window J g):Tendsto (fun N:ℕ=>(J N:ℝ)/N) atTop (𝓝 0):=by
 have L:=w.genus.mul (tendsto_inv_atTop_zero.comp w.charge)
 rw [mul_zero] at L;apply L.congr'
 filter_upwards [w.charge.eventually (eventually_gt_atTop (0:ℝ))] with N h
 change (J N:ℝ)^2/N*(J N:ℝ)⁻¹=(J N:ℝ)/N
 field_simp [h.ne']
lemma head_ratio {J:ℕ→ℕ}{g:ℝ}(w:Window J g):Tendsto (fun N=>((J N:ℝ)+1)/(J N:ℝ)) atTop (𝓝 1):=by
 have L:=(tendsto_inv_atTop_zero.comp w.charge).const_add 1
 rw [add_zero] at L;apply L.congr'
 filter_upwards [w.charge.eventually (eventually_gt_atTop (0:ℝ))] with N h
 change 1+(J N:ℝ)⁻¹=_;field_simp [h.ne']
theorem window_ladder {J b:ℕ→ℕ}{g x:ℝ}(w:Window J g)(hb:∀N,b N≤J N)
 (hfrac:Tendsto (fun N=>(b N:ℝ)/J N) atTop (𝓝 x)):
 Tendsto (fun N:ℕ=>ladder N (J N) (b N)) atTop (𝓝 (exp (g*(x-1/2)))):=by
 have hJ:=small_charge w;have h1:=head_ratio w
 have nh:∀ᶠ N:ℕ in atTop,0<N:=eventually_gt_atTop 0
 have jh:=w.charge.eventually (eventually_gt_atTop (0:ℝ))
 have hh:∀ᶠ N:ℕ in atTop,(J N:ℝ)/N≤1/2:=hJ.eventually_le_const (by norm_num)
 have ok:∀ᶠ N:ℕ in atTop,J N≤N:=by
   filter_upwards [nh,hh] with N n h
   have n':0<(N:ℝ):=by exact_mod_cast n
   exact_mod_cast (show (J N:ℝ)≤N by have:= (div_le_iff₀ n').mp h;linarith)
 have R:Tendsto (fun N=>remainder N (J N)) atTop (𝓝 0):=by
   have L:=((h1.mul w.genus).mul hJ).const_mul 2
   simp only [mul_zero] at L;apply L.congr';filter_upwards [nh,jh] with N n j
   unfold remainder;change 2*(((J N:ℝ)+1)/(J N:ℝ)*((J N:ℝ)^2/N)*((J N:ℝ)/N))=_
   field_simp [j.ne',show (N:ℝ)≠0 by exact_mod_cast n.ne'] <;> ring
 have A:Tendsto (fun N=>first N (J N) (b N)) atTop (𝓝 (g*(x-1/2))):=by
   have L:=(h1.mul w.genus).mul (hfrac.sub_const (1/2))
   rw [one_mul] at L;apply L.congr';filter_upwards [nh,jh] with N n j
   unfold first;change ((J N:ℝ)+1)/(J N:ℝ)*((J N:ℝ)^2/N)*((b N:ℝ)/J N-1/2)=_
   field_simp [j.ne',show (N:ℝ)≠0 by exact_mod_cast n.ne'] <;> ring
 have E:Tendsto (fun N=>log (ladder N (J N) (b N))-first N (J N) (b N)) atTop (𝓝 0):=by
   apply squeeze_zero_norm' _ R
   filter_upwards [nh,ok,hh] with N n j h using log_ladder n j (hb N) h
 have L:=Real.continuous_exp.continuousAt.tendsto.comp (E.add A)
 rw [zero_add] at L;apply L.congr';filter_upwards [nh,ok,hh] with N n j h
 change exp (log (ladder N (J N) (b N))-first N (J N) (b N)+first N (J N) (b N))=_
 rw [sub_add_cancel,exp_log (packet_pos n j (hb N) h)]
end AdS5CFT4.Protected.ExtremeTrace.BMN
#print axioms AdS5CFT4.Protected.ExtremeTrace.BMN.window_ladder
