import AdS5CFT4.Gauge.RCurrentWeylAnomaly
/-! # Equality as distributions at separated support
Away from the source the point-split object agrees with the original current
two-point function *on actual tests*, not just formally at the level of
derivative expressions. The radial kernel need not be globally smooth: the
test and all of its coordinate derivatives vanish near its singularity. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDistribution
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource MeasureTheory Set Function
open scoped ContDiff
def Away (t:Test):Prop:=(0:E4)∉tsupport t.val
private def Regular (f:E4→ℝ):Prop:=∀ x:E4,x≠0→ContDiffAt ℝ ∞ f x
private lemma regP (k:ℕ):Regular (P k):=by
  intro x hx;exact (((contDiff_norm_sq ℝ).contDiffAt.pow k).inv (pow_ne_zero k (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))))
private lemma regD {f:E4→ℝ} (hf:Regular f) (i:Idx):Regular (D i f):=by
  intro x hx;exact ((hf x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
private lemma awayD {g:Test} (p:Away g) (i:Idx):Away (g.dp i):=fun h=>p (tsupport_fderiv_apply_subset ℝ (axis i) h)
private lemma vanish {g:Test} (p:Away g):g.val 0=0:=notMem_support.mp fun h=>p (subset_tsupport g.val h)

private lemma loc_L1 {f:E4→ℝ} (hf:Regular f) {g:Test} (p:Away g):Integrable (fun x=>f x*g.val x):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport g.val) ?_).mp
  · apply ContinuousOn.integrableOn_compact g.compact
    have H:ContinuousOn f (tsupport g.val):=fun x h=>(hf x (fun e=>p (e ▸ h))).continuousAt.continuousWithinAt
    exact H.mul g.smooth.continuous.continuousOn
  · intro x hx;apply subset_tsupport;intro e;exact hx (by simp [e])
private lemma loc_parts {f:E4→ℝ} (hf:Regular f) {g:Test} (p:Away g) (i:Idx):
    (∫x:E4,f x*(g.dp i).val x)= -∫x:E4,D i f x*g.val x:=by
  have A:Integrable (fun x=>fderiv ℝ f x (axis i)*g.val x):=loc_L1 (f:=D i f) (g:=g) (regD hf i) p
  have B:Integrable (fun x=>f x*fderiv ℝ g.val x (axis i)):=loc_L1 (f:=f) (g:=g.dp i) hf (awayD p i)
  have AB:Integrable (fun x=>f x*g.val x):=loc_L1 (f:=f) (g:=g) hf p
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable A B AB
    (fun x h=>(hf x (fun e=>p (e ▸ h))).differentiableAt (by simp))
    (fun x _=>g.smooth.differentiable (by simp) x)
private lemma second {g:Test} (p:Away g) (i j:Idx):
    (∫x:E4,P 2 x*((g.dp i).dp j).val x)=∫x:E4,D j (D i (P 2)) x*g.val x:=by
  rw [loc_parts (regP 2) (awayD p i) j,loc_parts (regD (regP 2) j) p i,neg_neg]
  apply integral_congr_ae;filter_upwards with x
  by_cases h:x=0
  · subst x;rw [vanish p];simp
  · rw [hessian h,hessian h];unfold eta
    by_cases e:i=j
    · subst j;rfl
    · simp only [if_neg e,if_neg (Ne.symm e)];ring

theorem original_on_tests (C a:ℝ) {g:Test} (p:Away g) (i j:Idx):
    JJ C a i j g=C*∫x:E4,twoPoint x 0 i j*g.val x:=by
  have V (k l:Idx):D l (D k g.val) 0=0:=vanish (awayD (awayD p k) l)
  have VT:transverse i j g.val 0=0:=by simp [transverse,V]
  have E (x:E4):subtracted a (g.trans i j).val x=
      eta i j*(∑k:Idx,P 2 x*((g.dp k).dp k).val x)-P 2 x*((g.dp i).dp j).val x:=by
    simp only [subtracted,trans_val,VT,sub_zero,ite_self]
    simp only [transverse,Test.dp]
    rw [←Finset.mul_sum];unfold P;ring
  have F (x:E4):12*(twoPoint x 0 i j*g.val x)=
      eta i j*(∑k:Idx,D k (D k (P 2)) x*g.val x)-D j (D i (P 2)) x*g.val x:=by
    by_cases h:x=0
    · subst x;simp [vanish p]
    · rw [←separated h,transverse,←Finset.sum_mul];ring
  have L (k l:Idx):Integrable (fun x=>P 2 x*((g.dp k).dp l).val x):=loc_L1 (regP 2) (awayD (awayD p k) l)
  have R (k l:Idx):Integrable (fun x=>D l (D k (P 2)) x*g.val x):=loc_L1 (regD (regD (regP 2) k) l) p
  have split (H:Idx→Idx→E4→ℝ) (U:∀k l,Integrable (H k l)):
      (∫x:E4,eta i j*(∑k:Idx,H k k x)-H i j x)=eta i j*(∑k:Idx,∫x:E4,H k k x)-∫x:E4,H i j x:=by
    have S:Integrable (fun x=>∑k:Idx,H k k x):=integrable_finsetSum _ (fun k _=>U k k)
    rw [integral_sub (S.const_mul _) (U i j),integral_const_mul,integral_finsetSum _ (fun k _=>U k k)]
  unfold JJ extension;simp_rw [E]
  have T:(∫x:E4,12*(twoPoint x 0 i j*g.val x))=12*∫x:E4,twoPoint x 0 i j*g.val x:=integral_const_mul _ _
  simp_rw [F] at T
  rw [split (fun k l x=>P 2 x*((g.dp k).dp l).val x) L]
  rw [split (fun k l x=>D l (D k (P 2)) x*g.val x) R] at T
  simp_rw [second p];rw [T];ring
#print axioms original_on_tests
end AdS5CFT4.Gauge.RDistribution
