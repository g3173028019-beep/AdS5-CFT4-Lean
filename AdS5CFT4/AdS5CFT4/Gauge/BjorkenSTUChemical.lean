import AdS5CFT4.Gauge.BjorkenSTULatePhysical
/-! The actual STU chemical potential / temperature ratio on the selected
stable low-charge branch. At fixed comoving J_i and increasing Y=τs,
each positive-charge ratio μ_i/T is strictly decreasing. This follows
from independently derived thermodynamics, not equal-charge symmetry. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
def chemRatio (L:ℝ) (j:Charge) (i:Fin 3) (s:ℝ):ℝ:=
  (2*Real.pi*L*j i*s/(s^2+j i^2))/stuFactor s j
theorem chemRatio_actual {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s) (i:Fin 3):
    stuChem L s j i/stuTemp L s j=chemRatio L j i s:=by
  have tp:=stu_positive_low lp sp j jp js
  have fp:stuFactor s j≠0:=by
    intro e;unfold stuTemp at tp;rw [e,mul_zero,zero_div] at tp;linarith
  unfold stuChem stuTemp chemRatio
  field_simp [lp.ne',sp.ne',Real.pi_ne_zero,(energy_pos s j).ne',fp,
    (show 0<s^2+j i^2 by positivity).ne'] <;>ring
def stuFactorD (s:ℝ) (j:Charge):ℝ:=
  2*s*j 0^2/(s^2+j 0^2)^2+2*s*j 1^2/(s^2+j 1^2)^2+2*s*j 2^2/(s^2+j 2^2)^2
theorem stuFactor_jet {s:ℝ} (sp:0<s) (j:Charge):
    HasDerivAt (fun y=>stuFactor y j) (stuFactorD s j) s:=by
  have A(i:Fin 3):HasDerivAt (fun y:ℝ=>y^2/(y^2+j i^2))
      (2*s*j i^2/(s^2+j i^2)^2) s:=by
    have P:(s^2+j i^2)≠0:=(show 0<s^2+j i^2 by positivity).ne'
    apply ((hasDerivAt_pow 2 s).fun_div ((hasDerivAt_pow 2 s).add_const (j i^2)) P).congr_deriv
    norm_num;field_simp [P] <;>ring
  unfold stuFactor stuFactorD
  exact (((A 0).add (A 1)).add (A 2)).sub_const 1
def chemNumerator (L:ℝ) (j:Charge) (i:Fin 3) (s:ℝ):ℝ:=
  2*Real.pi*L*j i*s/(s^2+j i^2)
def chemNumeratorD (L:ℝ) (j:Charge) (i:Fin 3) (s:ℝ):ℝ:=
  2*Real.pi*L*j i*(j i^2-s^2)/(s^2+j i^2)^2
theorem chemNum_jet (L:ℝ) (j:Charge) (i:Fin 3) {s:ℝ} (sp:0<s):
    HasDerivAt (chemNumerator L j i) (chemNumeratorD L j i s) s:=by
  have P:s^2+j i^2≠0:=(show 0<s^2+j i^2 by positivity).ne'
  apply ((((hasDerivAt_id' s).const_mul (2*Real.pi*L*j i))).fun_div
    ((hasDerivAt_pow 2 s).add_const (j i^2)) P).congr_deriv
  unfold chemNumeratorD;norm_num;field_simp [P] <;>ring
def chemRatioD (L:ℝ) (j:Charge) (i:Fin 3) (s:ℝ):ℝ:=
  (chemNumeratorD L j i s*stuFactor s j-chemNumerator L j i s*stuFactorD s j)/(stuFactor s j)^2
theorem chemRatio_jet {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s) (i:Fin 3):
    HasDerivAt (chemRatio L j i) (chemRatioD L j i s) s ∧
      chemRatioD L j i s≤0 ∧ (0<j i→chemRatioD L j i s<0):=by
  have tp:=stu_positive_low lp sp j jp js
  have fp:0<stuFactor s j:=by
    unfold stuTemp at tp
    exact (mul_pos_iff_of_pos_left (energy_pos s j)).mp ((div_pos_iff_of_pos_right (by positivity [Real.pi_pos] : 0<2*Real.pi*L^2*s)).mp tp)
  have H:HasDerivAt (chemRatio L j i) (chemRatioD L j i s) s:=
    (chemNum_jet L j i sp).fun_div (stuFactor_jet sp j) fp.ne'
  have N:0≤chemNumerator L j i s:=by unfold chemNumerator;positivity [Real.pi_pos,jp i]
  have F:0≤stuFactorD s j:=by unfold stuFactorD;positivity
  have C:j i^2-s^2<0:=sub_neg.mpr ((sq_lt_sq₀ (jp i) sp.le).mpr (js i))
  have M:chemNumeratorD L j i s≤0:=by
    unfold chemNumeratorD
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity [Real.pi_pos,jp i]) C.le) (sq_nonneg _)
  refine ⟨H,?_,?_⟩
  · unfold chemRatioD
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg M fp.le).trans (mul_nonneg N F))) (sq_nonneg _)
  · intro ip
    have MP:chemNumeratorD L j i s<0:=by
      unfold chemNumeratorD
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity [Real.pi_pos]) C) (by positivity)
    unfold chemRatioD
    exact div_neg_of_neg_of_pos (sub_neg_of_lt ((mul_neg_of_neg_of_pos MP fp).trans_le (mul_nonneg N F))) (sq_pos_of_pos fp)
theorem chargeLate_muRatio {L:ℝ} (lp:0<L) (j:Charge) {Y:ℝ→ℝ} {τ:ℝ} (h:0<τ)
    (sp:0<Y (lateClock τ)) (jp:∀i,0≤j i) (js:∀i,j i<Y (lateClock τ)) (i:Fin 3):
    stuChem L (chargeLateS Y τ) (idealJ j τ) i/stuTemp L (chargeLateS Y τ) (idealJ j τ)=
      chemRatio L j i (Y (lateClock τ)):=by
  unfold chargeLateS idealJ
  have H:=scaled_stu lp (cool_pos h) sp j
  rw [(H.2.2.2 i).2,H.2.1,←chemRatio_actual lp sp j jp js]
  field_simp [(cool_pos h).ne',(stu_positive_low lp sp j jp js).ne']
theorem chargeLate_chemical_decreases {L:ℝ} (lp:0<L) (j:Charge) {Y:ℝ→ℝ} {τ:ℝ} (h:0<τ)
    (sp:0<Y (lateClock τ)) (jp:∀i,0≤j i) (js:∀i,j i<Y (lateClock τ)) (i:Fin 3)
    (D:HasDerivAt Y (stuLateRHS L j (Y (lateClock τ))) (lateClock τ)):
    let v:=chemRatioD L j i (Y (lateClock τ))*
      (Y (lateClock τ)/(3*Real.pi*stuTemp L (Y (lateClock τ)) j*τ*(root3 τ)^2))
    HasDerivAt (fun t=>chemRatio L j i (Y (lateClock t))) v τ ∧
      v≤0 ∧ (0<j i→v<0):=by
  dsimp only
  have tp:=stu_positive_low lp sp j jp js
  obtain ⟨A,B,C⟩:=chemRatio_jet lp sp j jp js i
  have E:=chargeLate_comoving_jet j h sp tp D
  have P:0<Y (lateClock τ)/(3*Real.pi*stuTemp L (Y (lateClock τ)) j*τ*(root3 τ)^2):=by positivity [Real.pi_pos,root3_pos h]
  refine ⟨?_,mul_nonpos_of_nonpos_of_nonneg B P.le,fun ip=>mul_neg_of_neg_of_pos (C ip) P⟩
  have H:=A.scomp τ E
  simpa only [Function.comp_def,smul_eq_mul,mul_comm] using H
theorem physical_chargeLate_chemical_decreases {L:ℝ} (lp:0<L) (j:Charge) {Y:ℝ→ℝ} {τ:ℝ} (h:0<τ)
    (sp:0<Y (lateClock τ)) (jp:∀i,0≤j i) (js:∀i,j i<Y (lateClock τ)) (i:Fin 3)
    (D:HasDerivAt Y (stuLateRHS L j (Y (lateClock τ))) (lateClock τ)):
    ∃v:ℝ,HasDerivAt (fun t=>stuChem L (chargeLateS Y t) (idealJ j t) i/
      stuTemp L (chargeLateS Y t) (idealJ j t)) v τ ∧
      v≤0 ∧ (0<j i→v<0):=by
  obtain ⟨H,B,C⟩:=chargeLate_chemical_decreases lp j h sp jp js i D
  refine ⟨_,?_,B,C⟩
  apply H.congr_of_eventuallyEq
  have A:ContinuousAt (fun t=>Y (lateClock t)) τ:=(D.comp τ (lateClock_d h)).continuousAt
  have P₀:∀ᶠ t in 𝓝 τ,0<Y (lateClock t):=A.tendsto.eventually (Ioi_mem_nhds sp)
  have Pᵢ(i:Fin 3):∀ᶠ t in 𝓝 τ,j i<Y (lateClock t):=A.tendsto.eventually (Ioi_mem_nhds (js i))
  filter_upwards [Ioi_mem_nhds h,P₀,Pᵢ 0,Pᵢ 1,Pᵢ 2] with t ht p l0 l1 l2
  exact chargeLate_muRatio lp j ht p jp (fun k=>by fin_cases k <;>assumption) i
#print axioms physical_chargeLate_chemical_decreases
#print axioms chemRatio_actual
#print axioms chemRatio_jet
#print axioms chargeLate_muRatio
#print axioms chargeLate_chemical_decreases
end AdS5CFT4.Gauge.Bjorken
