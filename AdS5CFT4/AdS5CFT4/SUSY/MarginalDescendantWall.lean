import AdS5CFT4.SUSY.MarginalDescendantGapMoment
/-! The external dimension-two wall is genuine: the exact
unweighted descendant ratio is at least one for every b>1.
Thus any nonzero selected marginal source has a divergent
absolute first inverse-gap moment already in a single scalar
conformal family. This is a regulator/contact issue, not a
claim of a divergent renormalized physical dimension. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Filter
open scoped Topology

def wallNumer(b x:ℝ):ℝ:=(1+b/2*x)^2*(1+(b/2-1)*x)^2
def wallDenom(b x:ℝ):ℝ:=(1+x)*(1+(b-1)*x)*(1+(b-2)*x)
theorem actual_wall_ratio_difference(b x:ℝ):
 wallNumer b x-wallDenom b x=
 x^2*(b-2)^2*(b^2*x^2+8*(b-1)*x+8)/16:=by
 unfold wallNumer wallDenom;ring
theorem actual_wall_ratio_ge{b x:ℝ}(hb:1<b)(hx:0≤x)(hx1:x≤1):
 1≤ratioFun 2 b 0 x:=by
 have A:0<1+(b-2)*x:=by
   rcases hx.eq_or_lt with h|h
   · rw [←h];norm_num
   · nlinarith [mul_pos (show 0<b-1 by linarith) h]
 have B:0<wallDenom b x:=by unfold wallDenom;positivity
 have C:0≤b^2*x^2+8*(b-1)*x+8:=by positivity
 have D:0≤x^2*(b-2)^2*(b^2*x^2+8*(b-1)*x+8)/16:=by positivity
 have E:wallDenom b x≤wallNumer b x:=by linarith [actual_wall_ratio_difference b x]
 have J:threeHalfA 2 b=b/2+1:=by unfold threeHalfA;ring
 unfold ratioFun
 rw [J,show b/2+1-1=b/2 by ring,show b/2+1-2=b/2-1 by ring]
 norm_num only [zero_add,pow_one]
 change 1≤wallNumer b x/wallDenom b x
 exact (le_div_iff₀ B).2 (by simpa using E)
theorem actual_wall_weight_lower{b:ℝ}(hb:1<b)(n:ℕ):1≤spectralWeight 2 b n:=by
 induction n with
 | zero=>norm_num [spectralWeight,rise,descDen]
 | succ n ih=>
   have H:=actual_scaledWeight_step 2 hb 0 n
   simp only [scaledWeight,pow_zero,div_one] at H
   rw [H]
   have A:0<((n:ℝ)+1):=by positivity
   have B:((n:ℝ)+1)⁻¹≤1:=inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
   have R:=actual_wall_ratio_ge hb (inv_nonneg.mpr A.le) B
   calc 1≤spectralWeight 2 b n:=ih
        _=1*spectralWeight 2 b n:=by ring
        _≤_:=mul_le_mul_of_nonneg_right R (spectralWeight_nonneg 2 hb n)
theorem actual_wall_first_moment_diverges{b:ℝ}(hb:1<b):
 ¬Summable (familyMoment 2 b 1):=by
 intro H
 let C:=|b-2|+2
 have HC:0<C:=by unfold C;positivity
 have K:∀ n:ℕ,1/(C*((n:ℝ)+1+1))≤familyMoment 2 b 1 (n+1):=by
   intro n
   have A:0<towerGap 2 b (n+1):=by unfold towerGap;push_cast;linarith
   have B:towerGap 2 b (n+1)≤C*((n:ℝ)+1+1):=by
     unfold towerGap C
     push_cast
     have Y:=le_abs_self (b-2)
     nlinarith [mul_nonneg (abs_nonneg (b-2)) (show 0≤(n:ℝ)+1 by positivity)]
   unfold familyMoment
   rw [pow_one,abs_of_pos A]
   calc
     _≤1/towerGap 2 b (n+1):=div_le_div_of_nonneg_left (by norm_num) A B
     _≤_:=div_le_div_of_nonneg_right (actual_wall_weight_lower hb _) A.le
 have S:=Summable.of_nonneg_of_le (fun n:ℕ=>(div_nonneg (by norm_num:0≤(1:ℝ)) (mul_nonneg HC.le (by positivity:0≤(n:ℝ)+1+1)))) K
    ((summable_nat_add_iff 1).2 H)
 have T:Summable (fun n:ℕ=>(1:ℝ)/((n:ℝ)+2)):=by
   have Q:=S.mul_left C
   convert Q using 1
   funext n
   field_simp [HC.ne'] <;>ring
 have P:Summable (fun n:ℕ=>(1:ℝ)/(n:ℝ)):=by
   apply (summable_nat_add_iff 2).1
   simpa only [Nat.cast_add,Nat.cast_ofNat] using T
 exact Real.not_summable_one_div_natCast P

theorem actual_wall_transition_diverges{b:ℝ}(hb:1<b)(C:ℂ)(hC:C≠0):
 ¬Summable (actualTransitionMoment 2 b 1 C):=by
 intro H
 have B:actualTransitionMoment 2 b 1 C=
    (fun n=> (4*π^4*Complex.normSq C)*familyMoment 2 b 1 n):=by
   funext n;unfold actualTransitionMoment familyMoment
   rw [actual_desc_weight 2 b hb n C];ring
 rw [B] at H
 have J:0<4*π^4*Complex.normSq C:=by positivity [Complex.normSq_pos.mpr hC]
 have K:=H.mul_left ((4*π^4*Complex.normSq C)⁻¹)
 have F:(fun n=> (4*π^4*Complex.normSq C)⁻¹*((4*π^4*Complex.normSq C)*familyMoment 2 b 1 n))=
      familyMoment 2 b 1:=by
   funext n
   field_simp [J.ne',Real.pi_ne_zero,(Complex.normSq_pos.mpr hC).ne']
 rw [F] at K
 exact actual_wall_first_moment_diverges hb K
#print axioms actual_wall_ratio_difference
#print axioms actual_wall_weight_lower
#print axioms actual_wall_transition_diverges
end AdS5CFT4.SUSY.MarginalDescendant
