import AdS5CFT4.Localization.DefectBootstrapResidueSeries
import AdS5CFT4.Localization.DefectBootstrapEdgeGap
/-! The actual long-block ratio has a sharp threshold divergence
with residue 1/J, instead of the older global envelope. This
gives a dimension-sensitive weak spectral bound on positive OPE
sums without assuming a particular state or its QSC perturbation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

theorem actual_ratio_threshold:
    Tendsto (fun a:ℝ=>(a-1)*blockRatio a) (𝓝[>] 1) (𝓝 (1/simpleResidue)):=by
  have L:=actual_threshold.div actual_simple_threshold actual_residue_positive.ne'
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with a A
  have D:1<a:=A
  have P:a-1≠0:=by linarith
  have Q:0<I2 a:=I2_positive D
  change (a-1)^2*(-I1 a)/((a-1)*I2 a)=(a-1)*((-I1 a)/I2 a)
  field_simp [P,Q.ne'] <;>ring

abbrev weakCoupling:=𝓝[>] (0:ℝ)

lemma weak_g2:Tendsto (fun g:ℝ=>g^2) weakCoupling (𝓝 0):=by
  simpa using ((continuous_id.continuousAt (x:=(0:ℝ))).tendsto.pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

lemma weak_gap_to_one(d q:ℝ→ℝ)
    (Q:Tendsto (fun g=>g^2*q g) weakCoupling (𝓝 (3/4:ℝ)))
    (H:∀ᶠg in weakCoupling,1<d g ∧ q g≤blockRatio (d g)):
    Tendsto d weakCoupling (𝓝[>] (1:ℝ)):=by
  have T:Tendsto (fun g=>g^2*(q g-3)) weakCoupling (𝓝 (3/4:ℝ)):=by
    have L:=Q.sub (weak_g2.const_mul 3)
    norm_num at L
    apply L.congr
    intro g;ring
  have S:Tendsto (fun g=>8*g^2/(g^2*(q g-3))) weakCoupling (𝓝 0):=by
    change Tendsto ((fun g:ℝ=>8*g^2) / (fun g=>g^2*(q g-3))) weakCoupling (𝓝 0)
    simpa only [mul_zero,zero_div] using (weak_g2.const_mul 8).div T (by norm_num)
  have P:∀ᶠg in weakCoupling,0<g^2*(q g-3):=T.eventually (lt_mem_nhds (show (0:ℝ)<3/4 by norm_num))
  have L:Tendsto (fun g=>d g-1) weakCoupling (𝓝 0):=by
    apply squeeze_zero' (H.mono (fun g D=>sub_nonneg.mpr D.1.le)) ?_ S
    filter_upwards [H,P,self_mem_nhdsWithin] with g H P G
    have D:1<d g:=H.1
    have X:0<g:=G
    have A:0<q g-3:=pos_of_mul_pos_right P (sq_nonneg _)
    have B:(q g-3)≤24/((d g-1)*(d g+2)):=
      (sub_le_sub_right H.2 3).trans (actual_edge_bound D)
    have C:0<(d g-1)*(d g+2):=by
      apply mul_pos (by linarith) (by linarith)
    have E: (q g-3)*((d g-1)*(d g+2))≤24:=(le_div_iff₀ C).1 B
    have F: (q g-3)*(3*(d g-1))≤24:=by
      apply le_trans (mul_le_mul_of_nonneg_left _ A.le) E
      have K:3≤d g+2:=by linarith
      simpa only [mul_comm (3:ℝ)] using mul_le_mul_of_nonneg_left K (show 0≤d g-1 by linarith)
    have W:d g-1≤8/(q g-3):=by
      apply (le_div_iff₀ A).2
      linarith only [show (q g-3)*(3*(d g-1))=3*((d g-1)*(q g-3)) by ring,F]
    calc
      _≤_:=W
      _=_:=by field_simp [A.ne',X.ne'] <;>ring
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,H.mono (fun g D=>D.1)⟩
  have U:=L.add_const 1
  simpa using U

theorem weak_necessary_gap(d q:ℝ→ℝ)
    (Q:Tendsto (fun g=>g^2*q g) weakCoupling (𝓝 (3/4:ℝ)))
    (H:∀ᶠg in weakCoupling,1<d g ∧ q g≤blockRatio (d g))
    {ε:ℝ}(E:0<ε):
    ∀ᶠg in weakCoupling,(d g-1)/g^2<4/(3*simpleResidue)+ε:=by
  have D:=weak_gap_to_one d q Q H
  have T:=actual_ratio_threshold.comp D
  have R:Tendsto (fun g=>(d g-1)*blockRatio (d g)/(g^2*q g)) weakCoupling (𝓝 (4/(3*simpleResidue))) :=by
    have L:=T.div Q (by norm_num)
    have V:(1/simpleResidue)/(3/4)=4/(3*simpleResidue):=by
      field_simp [actual_residue_positive.ne'] <;>ring
    rw [V] at L
    exact L
  have P:∀ᶠg in weakCoupling,0<g^2*q g:=Q.eventually (lt_mem_nhds (show (0:ℝ)<3/4 by norm_num))
  have P1:∀ᶠg in weakCoupling,(d g-1)*blockRatio (d g)/(g^2*q g)<4/(3*simpleResidue)+ε:=
    R.eventually (gt_mem_nhds (show 4/(3*simpleResidue)<4/(3*simpleResidue)+ε by linarith))
  filter_upwards [H,P,P1,self_mem_nhdsWithin] with g H P R G
  have X:0<g:=G
  have A:0<q g:=pos_of_mul_pos_right P (sq_nonneg _)
  have L:(d g-1)/g^2≤(d g-1)*blockRatio (d g)/(g^2*q g):=by
    apply (le_div_iff₀ P).2
    rw [show (d g-1)/g^2*(g^2*q g)=(d g-1)*q g by field_simp [X.ne']]
    exact mul_le_mul_of_nonneg_left H.2 (by linarith [H.1])
  exact L.trans_lt R

#print axioms actual_ratio_threshold
#print axioms weak_necessary_gap
end AdS5CFT4.Localization.DefectBootstrap
