import AdS5CFT4.Protected.C4MixedProduct
import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! Actual closed original five-form for C² mixed C4 coefficients.
The coordinate d5 used everywhere above is differentiated twice
via real Frechet derivatives. Genuine second-derivative symmetry
and the finite alternating insertion cancellation give d5²=0.
Then the original ten-dimensional (3,3) Bianchi rows cancel
between the two product bidegrees before any Hodge equation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.C4
open ThreeForm Finset
open scoped BigOperators
lemma partial_smooth(f:Chart→ℂ)(x:Chart)(i:Idx)(hf:ContDiffAt ℝ 2 f x):
 DifferentiableAt ℝ (fun y=>partDeriv f y i) x:=by
 have H:DifferentiableAt ℝ (fderiv ℝ f) x:=(hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
 exact H.clm_apply (differentiableAt_const _)
lemma partial_comm(f:Chart→ℂ)(x:Chart)(i j:Idx)(hf:ContDiffAt ℝ 2 f x):
 partDeriv (fun y=>partDeriv f y j) x i=partDeriv (fun y=>partDeriv f y i) x j:=by
 have H:DifferentiableAt ℝ (fderiv ℝ f) x:=(hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
 unfold partDeriv
 rw [fderiv_clm_apply H (differentiableAt_const _),fderiv_clm_apply H (differentiableAt_const _)]
 simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
 exact hf.isSymmSndFDerivAt (by simp) _ _
lemma pd_sum{ι:Type*}(s:Finset ι)(f:ι→Chart→ℂ)(x:Chart)(i:Idx)(h:∀j∈s,DifferentiableAt ℝ (f j) x):
 partDeriv (fun y=>∑j∈s,f j y) x i=∑j∈s,partDeriv (f j) x i:=by
 unfold partDeriv
 rw [fderiv_fun_sum h];simp
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma insertion_swap:∀I:Slot,∀i j:Idx,i∈I→j∈I→i≠j→
 (-1:ℤ)^(before I i+before (I.erase i) j)= -((-1:ℤ)^(before I j+before (I.erase j) i)):=by decide
def smooth2(A:Field)(x:Chart):Prop:=∀I:Slot,ContDiffAt ℝ 2 (fun y=>A y I) x
lemma d5_smooth(A:Field)(x:Chart)(h:smooth2 A x):smoothAt (d5 A) x:=by
 intro I;unfold d5
 apply DifferentiableAt.fun_sum
 intro j _
 exact (partial_smooth _ _ _ (h _)).const_mul _
lemma d5_twice_read(A:Field)(x:Chart)(I:Slot)(h:smooth2 A x):
 d5 (d5 A) x I=∑i∈I,∑j∈I.erase i,
 (-1:ℂ)^(before I i+before (I.erase i) j)*
 partDeriv (fun y=>partDeriv (fun z=>A z ((I.erase i).erase j)) y j) x i:=by
 unfold d5
 have E(i:Idx):
 partDeriv (fun y=>∑j∈I.erase i,(-1:ℂ)^before (I.erase i) j*partDeriv (fun z=>A z ((I.erase i).erase j)) y j) x i=
 ∑j∈I.erase i,(-1:ℂ)^before (I.erase i) j*partDeriv (fun y=>partDeriv (fun z=>A z ((I.erase i).erase j)) y j) x i:=by
   rw [pd_sum _ _ _ _ (fun j hj=>(partial_smooth _ _ _ (h _)).const_mul _)]
   apply sum_congr rfl;intro j _
   rw [pd_const _ _ _ _ (partial_smooth _ _ _ (h _))]
 simp_rw [E,mul_sum,pow_add]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _;ring
theorem original_d5_squared_zero(A:Field)(x:Chart)(I:Slot)(h:smooth2 A x):
 d5 (d5 A) x I=0:=by
 rw [d5_twice_read A x I h]
 let P(i j:Idx):ℂ:=if i=j then 0 else
   (-1:ℂ)^(before I i+before (I.erase i) j)*
    partDeriv (fun y=>partDeriv (fun z=>A z ((I.erase i).erase j)) y j) x i
 have F(i:Idx)(hi:i∈I):
 (∑j∈I.erase i,(-1:ℂ)^(before I i+before (I.erase i) j)*
 partDeriv (fun y=>partDeriv (fun z=>A z ((I.erase i).erase j)) y j) x i)=∑j∈I,P i j:=by
   rw [←sum_erase_add _ _ hi]
   have G:P i i=0:=by simp [P]
   rw [G,add_zero]
   apply sum_congr rfl;intro j hj
   simp [P,Ne.symm (ne_of_mem_erase hj)]
 have E:(∑i∈I,∑j∈I.erase i,(-1:ℂ)^(before I i+before (I.erase i) j)*
 partDeriv (fun y=>partDeriv (fun z=>A z ((I.erase i).erase j)) y j) x i)=∑i∈I,∑j∈I,P i j:=by
   apply sum_congr rfl;intro i hi;exact F i hi
 rw [E]
 have anti(i j:Idx)(hi:i∈I)(hj:j∈I):P i j= -P j i:=by
   by_cases H:i=j
   · subst j;simp [P]
   have S:((-1:ℂ)^(before I i+before (I.erase i) j))= -((-1:ℂ)^(before I j+before (I.erase j) i)):=by
     exact_mod_cast insertion_swap I i j hi hj H
   unfold P
   rw [if_neg H,if_neg (Ne.symm H),S,erase_right_comm]
   rw [partial_comm _ _ i j (h _),neg_mul]
 have G:(∑i∈I,∑j∈I,P i j)= -(∑i∈I,∑j∈I,P i j):=by
   calc _=∑j∈I,∑i∈I,P i j:=sum_comm
        _=∑j∈I,∑i∈I,-P j i:=by
          apply sum_congr rfl;intro j hj;apply sum_congr rfl;intro i hi;exact anti i j hi hj
        _=_:=by simp only [Finset.sum_neg_distrib]
 linear_combination G/2
lemma d10_add(W V:Field10)(x:ProductChart)(I J:Slot)(hW:smoothAt10 W x)(hV:smoothAt10 V x):
 d10 (fun y I J=>W y I J+V y I J) x I J=d10 W x I J+d10 V x I J:=by
 unfold d10 partialA partialS
 have E(i:Idx):fderiv ℝ (fun y=>W y (I.erase i) J+V y (I.erase i) J) x (basis i,0)=
  fderiv ℝ (fun y=>W y (I.erase i) J) x (basis i,0)+fderiv ℝ (fun y=>V y (I.erase i) J) x (basis i,0):=by
   rw [fderiv_fun_add (hW _ _) (hV _ _)];rfl
 have F(j:Idx):fderiv ℝ (fun y=>W y I (J.erase j)+V y I (J.erase j)) x (0,basis j)=
  fderiv ℝ (fun y=>W y I (J.erase j)) x (0,basis j)+fderiv ℝ (fun y=>V y I (J.erase j)) x (0,basis j):=by
   rw [fderiv_fun_add (hW _ _) (hV _ _)];rfl
 simp_rw [E,F,mul_add,Finset.sum_add_distrib];ring
theorem actual_Bianchi(A W:Field)(x:ProductChart)(I J:Slot)(hA:smooth2 A x.1)(hW:smooth2 W x.2):
 d10 (fieldStrength A W) x I J=0:=by
 have HA:smoothAt A x.1:=fun I=>(hA I).differentiableAt (by norm_num)
 have HW:smoothAt W x.2:=fun I=>(hW I).differentiableAt (by norm_num)
 have DA:=d5_smooth A x.1 hA
 have DW:=d5_smooth W x.2 hW
 unfold fieldStrength
 rw [d10_add _ _ _ _ _ (smooth_product 3 2 _ _ x DA HW) (smooth_product 2 3 _ _ x HA DW)]
 by_cases P:I.card=4∧J.card=2
 · rw [derivative_A 3 2 _ _ _ _ _ P.1 P.2 DA HW,
    derivative_other 2 3 _ _ _ _ _ (by constructor <;>omega),original_d5_squared_zero A _ _ hA,zero_mul,zero_add]
 by_cases Q:I.card=3∧J.card=3
 · rw [derivative_S 3 2 _ _ _ _ _ Q.1 Q.2 DA HW,
    derivative_A 2 3 _ _ _ _ _ Q.1 Q.2 HA DW]
   norm_num
 by_cases R:I.card=2∧J.card=4
 · rw [derivative_other 3 2 _ _ _ _ _ (by constructor <;>omega),
    derivative_S 2 3 _ _ _ _ _ R.1 R.2 HA DW,original_d5_squared_zero W _ _ hW];ring
 rw [derivative_other 3 2 _ _ _ _ _ ⟨P,Q⟩,derivative_other 2 3 _ _ _ _ _ ⟨Q,R⟩,zero_add]
end AdS5CFT4.Protected.KK.C4
#print axioms AdS5CFT4.Protected.KK.C4.original_d5_squared_zero
#print axioms AdS5CFT4.Protected.KK.C4.actual_Bianchi
