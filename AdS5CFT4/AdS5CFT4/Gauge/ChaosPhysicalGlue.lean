import AdS5CFT4.Gauge.ChaosNearbyPoleZero
import Mathlib.Topology.Piecewise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Reconstructed physical solution across the matching seam
Equal two-sided values alone do not imply a classical equation at the seam.
We use the actual continuous first-order coefficients and a vector-valued
FTC to prove differentiability and the same original equation there.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Real Set Filter Rad Euler MeasureTheory
open AdS5CFT4.Gauge.BulkSound (f)
open scoped Topology
def m:ℝ:=1/2
abbrev IV : Set ℝ := Ioo (0:ℝ) 1
def join (U H:ℝ→ℂ × ℂ) (u:ℝ):ℂ × ℂ:=if u≤m then U u else H u
theorem linear_slope (p:Param) (u a b:ℂ) (x y:ℂ × ℂ):
    slope p u (a•x+b•y)=a•slope p u x+b•slope p u y:=by
  unfold slope;ext1 <;>simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem linear_physical {p:Param} {I:Set ℝ} {X Y:ℝ→ℂ × ℂ} (a b:ℂ) (h:physical p X I) (k:physical p Y I):
    physical p (fun u=>a•X u+b•Y u) I:=by
  intro u hu;rw [linear_slope]
  exact ((h u hu).const_smul a).add ((k u hu).const_smul b)
theorem u_cont {p:Param} (src:ℂ) (V:X):ContinuousOn (Uwave p src V) (Ioi (0:ℝ)):=(uclosed p src V).continuousOn
theorem join_cont {U H:ℝ→ℂ × ℂ} (a:ContinuousOn U IV) (b:ContinuousOn H IV) (e:U m=H m):
    ContinuousOn (join U H) IV:=by
  change ContinuousOn ((Iic m).piecewise U H) IV
  apply ContinuousOn.piecewise
  · intro x hx
    have eq:=frontier_Iic_subset m hx.2
    change x=m at eq;subst x;exact e
  · exact a.mono inter_subset_left
  · exact b.mono inter_subset_left
set_option maxHeartbeats 300000 in
theorem slope_cont {W:ℝ→ℂ × ℂ} (p:Param) (Cw:ContinuousOn W IV):
    ContinuousOn (fun u:ℝ=>slope p u (W u)) IV:=by
  intro u hu
  have pos:0<u:=hu.1
  have lt:u<1:=hu.2
  have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr pos.ne'
  have p1:1+(u:ℂ)≠0:=by exact_mod_cast (show 1+u≠0 by positivity)
  have g:f (u:ℂ)≠0:=by unfold f;exact_mod_cast (show 1-u^2≠0 by nlinarith [mul_pos (sub_pos.mpr lt) (show 0<1+u by positivity)])
  have Wc:ContinuousAt W u:=(Cw u hu).continuousAt (isOpen_Ioo.mem_nhds hu)
  apply ContinuousAt.continuousWithinAt
  unfold slope A B C D G S f
  fun_prop (disch:=first | exact n | exact p1 | exact g | exact continuousAt_const | exact Wc)
theorem glue {p:Param} {U H:ℝ→ℂ × ℂ} (a:ContinuousOn U IV) (b:ContinuousOn H IV)
    (e:U m=H m) (L:physical p U (Ioo 0 m)) (R:physical p H (Ioo m 1)):physical p (join U H) IV:=by
  let W:=join U H
  let g:=fun u:ℝ=>slope p u (W u)
  have wc:=join_cont a b e
  have gc:=slope_cont p wc
  have left {u:ℝ} (hu:u∈Ioo (0:ℝ) m):HasDerivAt W (g u) u:=by
    have h:=L u hu
    have atU:W u=U u:=if_pos hu.2.le
    unfold g;rw [atU]
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hu.2] with t ht;exact if_pos (le_of_lt ht)
  have right {u:ℝ} (hu:u∈Ioo m (1:ℝ)):HasDerivAt W (g u) u:=by
    have h:=R u hu
    have atH:W u=H u:=if_neg hu.1.not_ge
    unfold g;rw [atH]
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu.1] with t ht;exact if_neg (not_le.mpr ht)
  intro u hu;rcases lt_trichotomy u m with l|l|l
  · exact left ⟨hu.1,l⟩
  · subst u
    have hm:m∈IV:=by norm_num [m,IV]
    have Gc:ContinuousAt g m:=(gc m hm).continuousAt (isOpen_Ioo.mem_nhds hm)
    have gm:StronglyMeasurableAtFilter g (𝓝 m) volume:=ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx=>(gc x hx).continuousAt (isOpen_Ioo.mem_nhds hx)) m hm
    have D:=intervalIntegral.integral_hasDerivAt_right (a:=m) (b:=m) (by simp) gm Gc
    apply (D.const_add (W m)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
    rcases le_total x m with l|l
    · have sub:Icc x m⊆IV:=fun _ h=>⟨hx.1.trans_le h.1,h.2.trans_lt hm.2⟩
      have k:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l (wc.mono sub)
        (fun t ht=>left ⟨hx.1.trans ht.1,ht.2⟩) ((gc.mono sub).intervalIntegrable_of_Icc l)
      rw [intervalIntegral.integral_symm,k];abel
    · have sub:Icc m x⊆IV:=fun _ h=>⟨hm.1.trans_le h.1,h.2.trans_lt hx.2⟩
      have k:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l (wc.mono sub)
        (fun t ht=>right ⟨ht.1,ht.2.trans hx.2⟩) ((gc.mono sub).intervalIntegrable_of_Icc l)
      rw [k];abel
  · exact right ⟨l,hu.2⟩
#print axioms glue
end AdS5CFT4.Gauge.Chaos.Detune.Code

