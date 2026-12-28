import AdS5CFT4.Localization.VirasoroLowEnergy
noncomputable section
namespace AdS5CFT4.Protected.StringForward
open Real Filter Set Finset
open scoped Topology
open AdS5CFT4.Localization.VirasoroEuler

def lr(a:ℝ):ℝ:=log ((1+a)/(1-a))
def quot(a:ℝ):ℝ:=if a=0 then 2 else lr a/a
def d(a b:ℝ):ℝ:=1-a^2-a*b-b^2
def tri(a b:ℝ):ℝ:=a*b*(-a-b)
def arg(a b:ℝ):ℝ:=tri a b/d a b
lemma actual_box {a b:ℝ}(ha:|a|≤1/4)(hb:|b|≤1/4):
  1/2≤d a b ∧ |arg a b|≤1/2 ∧ |-a-b|≤1/2:=by
 have A:=abs_le.mp ha
 have B:=abs_le.mp hb
 have A2:a^2≤1/16:=by nlinarith only [mul_nonneg (show 0≤1/4-a by linarith) (show 0≤a+1/4 by linarith)]
 have B2:b^2≤1/16:=by nlinarith only [mul_nonneg (show 0≤1/4-b by linarith) (show 0≤b+1/4 by linarith)]
 have AB:|a*b|≤1/16:=by
  rw [abs_mul]
  calc _≤(1/4:ℝ)*(1/4):=mul_le_mul ha hb (abs_nonneg _) (by norm_num)
       _=_:=by norm_num
 have D:1/2≤d a b:=by unfold d;linarith [le_abs_self (a*b)]
 have C:|-a-b|≤1/2:=by rw [show -a-b= -(a+b) by ring,abs_neg];exact (abs_add_le a b).trans (by linarith)
 have T:|tri a b|≤1/32:=by
  unfold tri
  rw [abs_mul]
  calc _≤(1/16:ℝ)*(1/2):=mul_le_mul AB C (abs_nonneg _) (by norm_num)
       _=_:=by norm_num
 refine ⟨D,?_,C⟩
 unfold arg;rw [abs_div,abs_of_pos (show 0<d a b by linarith)]
 apply (div_le_iff₀ (show 0<d a b by linarith)).2;linarith
lemma quotient_cont:ContinuousAt quot 0:=by
 have H:HasDerivAt lr 2 0:=by
  have E:=((((hasDerivAt_id (0:ℝ)).const_add 1).div ((hasDerivAt_id (0:ℝ)).const_sub 1) (by norm_num)).log (by norm_num))
  convert E using 1 <;> first | rfl | norm_num [lr]
 rw [continuousAt_iff_punctured_nhds,show quot 0=2 by simp [quot]]
 apply H.tendsto_slope_zero.congr'
 filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with a ha
 have hn:a≠0:=by simpa using ha
 simp [quot,hn,lr,smul_eq_mul,div_eq_mul_inv,mul_comm]
lemma quotient_bound {a:ℝ}(ha:|a|≤1/2):|quot a|≤4:=by
 by_cases h:a=0
 · subst a;norm_num [quot]
 have H:=Real.sum_range_sub_log_div_le (show |a|<1 by linarith) 0
 have W:|lr a|/2≤|a|/(1-a^2):=by simpa [lr,abs_mul,abs_of_pos (by norm_num:0<(1/2:ℝ)),div_eq_mul_inv,mul_comm] using H
 have A:=abs_le.mp ha
 have D:1/2≤1-a^2:=by nlinarith only [mul_nonneg (show 0≤1/2-a by linarith) (show 0≤a+1/2 by linarith)]
 have K:|a|/(1-a^2)≤2*|a|:=by
  apply (div_le_iff₀ (show 0<1-a^2 by linarith)).2
  nlinarith only [mul_nonneg (abs_nonneg a) (show 0≤1-a^2-1/2 by linarith)]
 rw [quot,if_neg h,abs_div];exact (div_le_iff₀ (abs_pos.mpr h)).2 (by linarith)
lemma actual_log_row {a b:ℝ}(ha:|a|≤1/4)(hb:|b|≤1/4):
 lr a+lr b+lr (-a-b)=lr (arg a b):=by
 have A:=abs_le.mp ha;have B:=abs_le.mp hb
 have D:= (actual_box ha hb).1
 have T:=abs_le.mp (actual_box ha hb).2.1
 have R:0<(1+a)/(1-a):=div_pos (by linarith) (by linarith)
 have S:0<(1+b)/(1-b):=div_pos (by linarith) (by linarith)
 have W:0<(1+(-a-b))/(1-(-a-b)):=div_pos (by linarith) (by linarith)
 unfold lr
 rw [←log_mul R.ne' S.ne',←log_mul (mul_pos R S).ne' W.ne']
 congr 1
 have hD:d a b≠0:=by linarith
 have hT:1-arg a b≠0:=by linarith
 unfold arg at hT ⊢
 unfold d at hD hT ⊢
 unfold tri at hT ⊢
 have hDT:1-a^2-a*b-b^2-a*b*(-a-b)≠0:=by
  intro H;apply hT;field_simp [hD];linear_combination H
 field_simp [show 1-a≠0 by linarith,show 1-b≠0 by linarith,show 1-(-a-b)≠0 by linarith,hD,hT,hDT] <;> ring
lemma actual_restore(a:ℝ):lr a=a*quot a:=by
 by_cases h:a=0
 · subst a;simp [lr]
 unfold quot;rw [if_neg h];field_simp
#print axioms actual_log_row
#print axioms quotient_cont
#print axioms quotient_bound
end AdS5CFT4.Protected.StringForward
