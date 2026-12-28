import AdS5CFT4.Protected.ExtremalShortSupport
import AdS5CFT4.Protected.ExtremalSurfaceLimit

/-! # No cutoff on the test positions in the true extremal surface term
At any height all three terms are integrable. A pair of small disjoint
balls around the short insertions supplies a common finite-volume majorant
down to height zero; their contribution vanishes even at the BF weights.
The full boundary integral can therefore be read with the constant test 1. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real Filter MeasureTheory Set Metric Witten Witten.Contact
open scoped Topology
lemma integrable_current {q r z:ℝ} (hq:2≤q) (hr:2≤r) (hz:0<z) (x y w:E4) (χ:E4→ℝ)
 (mχ:Measurable χ) {B:ℝ} (bd:∀X,|χ X|≤B):Integrable (fun X=>χ X*current q r z x y w X):=by
 let m:=q+r
 let f:=test q r x y χ z
 let M:=B*(z^2)^(-r)*(z^2)^(-q)
 have hB:0≤B:=(abs_nonneg (χ x)).trans (bd x)
 have hm:2<m:=by unfold m;linarith
 have mf:Measurable f:=by unfold f test short;fun_prop
 have bf (X:E4):|f X|≤M:=by
   unfold f M test
   rw [abs_mul,abs_mul,abs_of_pos (short_pos q hz ..),abs_of_pos (short_pos r hz ..)]
   have b (s:ℝ) (hs:0≤s) (a:E4):short s z X a≤(z^2)^(-s):=
     geom_bound hs (sq_pos_of_pos hz) X a (by linarith [sq_nonneg (dist X a)])
   exact mul_le_mul (mul_le_mul (bd _) (b r (by linarith) x) (short_pos r hz ..).le hB)
    (b q (by linarith) y) (short_pos q hz ..).le (by positivity)
 have bf' (a X:E4):|f X*frac z X a|≤M:=by
   rw [abs_mul,abs_of_nonneg (frac_range hz ..).1]
   exact (mul_le_of_le_one_right (abs_nonneg _) (frac_range hz ..).2).trans (bf X)
 have mf' (a:E4):Measurable (fun X=>f X*frac z X a):=mf.mul (by unfold frac;fun_prop)
 have I:= (peak_test_integrable (d:=m+1) (by linarith) hz w f mf bf).const_mul (2*m*kernelMass 4 (m+1))
 have I' (a:E4) (n:ℝ):= (peak_test_integrable hm hz w _ (mf' a) (bf' a)).const_mul (2*n*kernelMass 4 m)
 have H:Integrable (fun X=>(2*m*kernelMass 4 (m+1))*(boundaryPeak (m+1) z w X*f X)-
   (2*r*kernelMass 4 m)*(boundaryPeak m z w X*(f X*frac z X x))-
   (2*q*kernelMass 4 m)*(boundaryPeak m z w X*(f X*frac z X y))):=(I.sub (I' x r)).sub (I' y q)
 exact H.congr (ae_of_all _ (fun X=>(physical_split hm hz x y w χ X).symm))
lemma separate (x y w:E4) (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 ∃e:ℝ,0<e ∧ 2*e<dist x y ∧ 2*e<dist y w ∧ 2*e<dist x w:=by
 let a:=min (dist x y) (min (dist y w) (dist x w))
 have ha:0<a:=lt_min (dist_pos.mpr hxy) (lt_min (dist_pos.mpr hyw) (dist_pos.mpr hxw))
 have h1:a≤dist x y:=min_le_left ..;have h2:a≤dist y w:=(min_le_right ..).trans (min_le_left ..)
 have h3:a≤dist x w:=(min_le_right ..).trans (min_le_right ..)
 exact ⟨a/3,by linarith,by linarith,by linarith,by linarith⟩
lemma other_sq {e:ℝ} (he:0<e) {a b X:E4} (h:2*e<dist a b) (H:X∈closedBall a e):e^2≤dist X b^2:=by
 have g:=mem_closedBall.mp H
 have l:=dist_triangle a X b
 rw [dist_comm a X] at l
 exact pow_le_pow_left₀ he.le (by linarith) 2
theorem full_boundary {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w)
 (χ:E4→ℝ) (mχ:Measurable χ) (cχ:ContinuousAt χ w) {B:ℝ} (bd:∀X,|χ X|≤B):
 Tendsto (boundaryRead q r x y w χ) (𝓝[>] 0) (𝓝 (4*(q+r-2)*χ w*residue q r x y w)):=by
 obtain ⟨e,he,exy,eyw,exw⟩:=separate x y w hxy hyw hxw
 let S:=closedBall x e ∪ closedBall y e
 have C:IsClosed S:=isClosed_closedBall.union isClosed_closedBall
 have ws:w∈Sᶜ:=by
   change ¬(w∈closedBall x e ∨ w∈closedBall y e)
   simp only [mem_closedBall,dist_comm w x,dist_comm w y]
   push_neg;constructor <;> linarith
 let f:=Sᶜ.indicator χ
 have fm:Measurable f:=mχ.indicator C.measurableSet.compl
 have fw:f w=χ w:=indicator_of_mem ws _
 have feq:f =ᶠ[𝓝 w] χ:=by
   filter_upwards [C.isOpen_compl.mem_nhds ws] with X hx
   exact indicator_of_mem hx χ
 have fc:ContinuousAt f w:=cχ.congr_of_eventuallyEq feq
 have fb (X:E4):|f X|≤B:=by by_cases h:X∈Sᶜ;simpa [f,h] using bd X;simp [f,h];exact (abs_nonneg _).trans (bd x)
 have supp (X:E4) (h:f X≠0):e^2≤dist X x^2 ∧ e^2≤dist X y^2:=by
   have no:X∉S:=by by_contra hi;exact h (indicator_of_notMem (show X∉Sᶜ by simpa using hi) _)
   change ¬(X∈closedBall x e ∨ X∈closedBall y e) at no
   simp only [mem_closedBall,not_or,not_le] at no
   exact ⟨pow_le_pow_left₀ he.le no.1.le 2,pow_le_pow_left₀ he.le no.2.le 2⟩
 have loc:=current_matches_atom hq hr (sq_pos_of_pos he) x y w hxw.symm hyw.symm f fm fc fb supp
 rw [fw] at loc
 let A (q r:ℝ):=(e^2)^(-q)*(e^2)^(-(q+r))*(4*(q+r))
 have hB:0≤B:=(abs_nonneg (χ x)).trans (bd x)
 have finite:volume S<⊤:=measure_union_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
 have h0:Tendsto (fun z=>∫X in S,χ X*current q r z x y w X) (𝓝[>] 0) (𝓝 0):=by
   suffices H:Tendsto (fun z=>∫X in S,χ X*current q r z x y w X) (𝓝[>] 0)
       (𝓝 (∫_X:E4 in S,(0:ℝ))) by simpa only [integral_zero] using H
   apply tendsto_integral_filter_of_dominated_convergence (fun _:E4=>B*max (A q r) (A r q))
   · filter_upwards [self_mem_nhdsWithin] with z hz
     exact (mχ.mul (current_measurable q r hz ..)).aestronglyMeasurable
   · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with z hz hz1
     filter_upwards [ae_restrict_mem C.measurableSet] with X hX
     have hb:|current q r z x y w X|≤max (A q r) (A r q):=by
       rcases (show X∈closedBall x e ∨ X∈closedBall y e from hX) with hx|hy
       · exact (near_short hq (by linarith) hz hz1.le (sq_pos_of_pos he) x y w X (other_sq he exy hx) (other_sq he exw hx)).trans (le_max_left ..)
       · rw [swap_short q r hz];exact (near_short hr (by linarith) hz hz1.le (sq_pos_of_pos he) y x w X
          (other_sq he (by rw [dist_comm y x];exact exy) hy) (other_sq he eyw hy)).trans (le_max_right ..)
     rw [Real.norm_eq_abs,abs_mul]
     exact mul_le_mul (bd _) hb (abs_nonneg _) hB
   · exact integrableOn_const finite.ne
   · filter_upwards [ae_restrict_of_ae (volume.ae_ne x),ae_restrict_of_ae (volume.ae_ne y),
       ae_restrict_of_ae (volume.ae_ne w)] with X hx hy hw
     simpa using (point_decay (by linarith:0<2*(q+r)-4) x y w X hx hy hw).const_mul (χ X)
 have H:=h0.add loc
 rw [zero_add] at H
 apply H.congr';filter_upwards [self_mem_nhdsWithin] with z hz
 change (∫X in S,χ X*current q r z x y w X)+(∫X,f X*current q r z x y w X)=_
 have eq (X:E4):f X*current q r z x y w X=Sᶜ.indicator (fun X=>χ X*current q r z x y w X) X:=by
   by_cases h:X∈Sᶜ <;> simp [f,h]
 simp_rw [eq];rw [integral_indicator C.measurableSet.compl]
 exact integral_add_compl C.measurableSet (integrable_current hq hr hz x y w χ mχ bd)
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.full_boundary
