import AdS5CFT4.SUSY.TwistSix2233Checked

/-! # Two exact Casimir resolvents for the mixed twist-six unitarity square
The 2233 exchange contributes to the variance. The resulting complete
weighted moment requires both J²−12 and J²−6, where J²=(ℓ+4)(ℓ+5).
Derive a triangular finite-spin recurrence, solve it for every Taylor
coefficient, and keep each solution tied to the real Gauss partial waves. -/
open Real Finset Filter
noncomputable section
namespace AdS5CFT4.SUSY.MixedCut
open MixedRow TwistFour OneLoopLC

def E (n:ℕ):ℝ:=(n+1:ℝ)*(n+8)
def Hh (n:ℕ):ℝ:=(n+2:ℝ)*(n+7)
def d (b:Bool)(n:ℕ):ℝ:=if b then E n else Hh n
def mark (b:Bool)(n i:ℕ):=band 1 n i/d b (2*i)
def cf (b:Bool)(n:ℕ):=∑i∈range (n+1),mark b n i

theorem dpos (b:Bool)(n:ℕ):0<d b n:=by cases b <;>simp [d,E,Hh] <;>positivity
theorem d_one (b:Bool)(n:ℕ):1≤d b n:=by
  cases b <;>simp [d,E,Hh] <;>nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
theorem single (b:Bool)(n i:ℕ):d b (n+1)*band 1 (n+1) i-(n+5:ℝ)^2*band 1 n i=d b (2*i)*band 1 (n+1) i:=by
  by_cases h:2*i≤n
  · have p:=eig_entry (1+2*i) (n-2*i)
    simp only [band,if_pos h,if_pos (show 2*i≤n+1 by omega)]
    rw [show n+1-2*i=n-2*i+1 by omega]
    push_cast at p;rw [Nat.cast_sub h] at p;push_cast at p
    cases b <;>simp [d,E,Hh] <;>linear_combination p
  · by_cases w:2*i≤n+1
    · have e:n+1=2*i:=by omega
      simp [band,h,w,e]
    · simp [band,h,w]

theorem rec_s (b:Bool)(n:ℕ):d b (n+1)*cf b (n+1)-(n+5:ℝ)^2*cf b n=carry 1 (n+1):=by
  have K:cf b n=∑i∈range (n+2),mark b n i:=by
    rw [sum_range_succ];unfold cf;simp [mark,band,show ¬2*(n+1)≤n by omega]
  rw [K,cf,←sum_band,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i hi;unfold mark
  field_simp [(dpos b (2*i)).ne'];linear_combination single b n i

theorem first_source (n:ℕ):carry 1 n=10*(n+1:ℝ)*(n+2)*(n+3)/((n+5:ℝ)*(n+6)*(n+7)):=by
  unfold carry;rw [show 1+n+3=n+4 by omega,show 2*1+n+5=n+7 by omega]
  rw [show n+7=(n+6)+1 by omega,fs (n+6),show n+6=(n+5)+1 by omega,fs (n+5),
      show n+5=(n+4)+1 by omega,fs (n+4),show n+4=(n+3)+1 by omega,fs (n+3),
      show n+3=(n+2)+1 by omega,fs (n+2),show n+2=(n+1)+1 by omega,fs (n+1),fs n]
  push_cast;field_simp [(fp n).ne'];ring

def tE (n:ℕ):=10*(n+2:ℝ)*(n+3)*(n+4)/((n+5:ℝ)*(n+6)*(n+7)*(n+8))*(H (n+4)-11/6)
def tH (n:ℕ):=10*(n+3:ℝ)*(n+4)/((n+5:ℝ)*(n+6)*(n+7))*(-H (n+4)+11/6+2*(H (n+7)-49/20))
def explicit (b:Bool)(n:ℕ):=if b then tE n else tH n

theorem formula_rec (b:Bool)(n:ℕ):d b (n+1)*explicit b (n+1)-(n+5:ℝ)^2*explicit b n=carry 1 (n+1):=by
  rw [first_source]
  have h4:H (n+1+4)=H (n+4)+1/(n+5:ℝ):=by rw [show n+1+4=n+4+1 by omega,H];push_cast;ring
  have h7:H (n+1+7)=H (n+7)+1/(n+8:ℝ):=by rw [show n+1+7=n+7+1 by omega,H];push_cast;ring
  cases b <;>simp only [d,explicit,tE,tH,E,Hh,ite_false,ite_true,Bool.false_eq_true,h4,h7]
    <;>push_cast <;>field_simp <;>ring

theorem exact (b:Bool)(n:ℕ):cf b n=explicit b n:=by
  induction n with
  | zero=>cases b <;>norm_num [cf,mark,band,entry,d,E,Hh,explicit,tE,tH,fac,H]
  | succ n ih=>
    have G:=rec_s b n;rw [ih] at G;apply mul_left_cancel₀ (dpos b (n+1)).ne'
    linear_combination G-formula_rec b n

#print axioms exact
end AdS5CFT4.SUSY.MixedCut
