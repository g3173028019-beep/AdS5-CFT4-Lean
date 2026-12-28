import AdS5CFT4.Localization.AnnulusFirstLaw

/-! The actual half-span derivative through the integrable turning
singularity. Its logarithmic derivative is uniformly bounded on every
interior s-band, so the original turning-envelope majorizes the
unregularized span jet. This closes the unconditional first law. -/
namespace AdS5CFT4.Localization.AnnulusRouthian
open Real Set Filter MeasureTheory AnnulusSaddle AnnulusLimits
open scoped Topology
noncomputable section

def yLog(s u:ℝ):ℝ := 1/s-s/(1-s^2)+s*u^2/A s u+s*u^2/C s u
def yJet(s u:ℝ):ℝ := yvel s u*yLog s u

theorem point_y_deriv {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>yvel t u) (yJet s u) s := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have PC:=Cpos (u:=u) (Ioo_subset_Icc_self S)
  have PD:=half_delta_pos S
  have H:=((hasDerivAt_id' s).pow 2).const_sub (1:ℝ)
  have Hs:HasDerivAt (fun t=>sqrt (1-t^2)) (sqrt (1-s^2)*(-s/(1-s^2))) s:=by
    convert H.sqrt PD.ne' using 1
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp [PD.ne',(sqrt_pos.2 PD).ne']
    rw [sq_sqrt PD.le]
  have N:=((hasDerivAt_id' s).mul Hs).mul_const (u^2)
  have D:=(sqrtA_s_log PA).mul (sqrtB_s_log PB PC)
  convert N.div D (mul_ne_zero (sqrt_pos.2 PA).ne' (sqrt_pos.2 PB).ne') using 1
  · rfl
  · unfold yJet yLog yvel
    simp only [Pi.mul_apply]
    field_simp [S.1.ne',PA.ne',PC.ne',PD.ne',(sqrt_pos.2 PA).ne',(sqrt_pos.2 PB).ne']
    ring

theorem yLog_contOn {l h:ℝ} (L:0<l) (H:h<1) :
    ContinuousOn (fun p:ℝ×ℝ=>yLog p.1 p.2) (Icc l h ×ˢ Icc (0:ℝ) 1) := by
  let K:Set (ℝ×ℝ):=Icc l h ×ˢ Icc 0 1
  have S(p:ℝ×ℝ)(P:p∈K):p.1∈Ioo (0:ℝ) 1:=⟨L.trans_le P.1.1,P.1.2.trans_lt H⟩
  have hD:Continuous (fun p:ℝ×ℝ=>1-p.1^2):=by fun_prop
  have hA:Continuous (fun p:ℝ×ℝ=>A p.1 p.2):=by unfold A;fun_prop
  have hC:Continuous (fun p:ℝ×ℝ=>C p.1 p.2):=by unfold C;fun_prop
  have hN:Continuous (fun p:ℝ×ℝ=>p.1*p.2^2):=by fun_prop
  have I:ContinuousOn (fun p:ℝ×ℝ=>1/p.1) K:=
    continuousOn_const.div continuous_fst.continuousOn (fun p P=>(S p P).1.ne')
  have II:ContinuousOn (fun p:ℝ×ℝ=>p.1/(1-p.1^2)) K:=
    continuous_fst.continuousOn.div hD.continuousOn (fun p P=>(half_delta_pos (S p P)).ne')
  have III:ContinuousOn (fun p:ℝ×ℝ=>p.1*p.2^2/A p.1 p.2) K:=
    hN.continuousOn.div
      hA.continuousOn (fun p P=>(Apos (S p P) P.2).ne')
  have IV:ContinuousOn (fun p:ℝ×ℝ=>p.1*p.2^2/C p.1 p.2) K:=
    hN.continuousOn.div
      hC.continuousOn (fun p P=>(Cpos (u:=p.2) (Ioo_subset_Icc_self (S p P))).ne')
  exact ((I.sub II).add III).add IV

theorem yLog_bound {l h:ℝ} (L:0<l) (H:h<1) :
    ∃M:ℝ,0≤M ∧ ∀s∈Icc l h,∀u∈Icc (0:ℝ) 1,‖yLog s u‖≤M := by
  have C := (yLog_contOn L H).norm
  have K := (isCompact_Icc (a:=l) (b:=h)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  obtain ⟨M,hM⟩ := (K.image_of_continuousOn C).bddAbove
  exact ⟨max M 0,le_max_right _ _,fun s S u U=>(hM ⟨(s,u),⟨S,U⟩,rfl⟩).trans (le_max_left _ _)⟩

theorem yJet_measurable(s:ℝ):Measurable (yJet s):=by
  unfold yJet yLog yvel A B C
  fun_prop

theorem span_deriv {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    HasDerivAt halfSpan (∫u in Ioo (0:ℝ) 1,yJet s u) s := by
  let l:=s/2
  let h:=(1+s)/2
  have L:0<l:=by dsimp [l];linarith [S.1]
  have H:h<1:=by dsimp [h];linarith [S.2]
  have E:s∈Ioo l h:=⟨by dsimp [l];linarith [S.1],by dsimp [h];linarith [S.2]⟩
  obtain ⟨M,MP,hM⟩:=yLog_bound L H
  have D:∀ᵐu ∂m,∀t∈Icc l h,‖yJet t u‖≤M*dom u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
    intro t T
    have TT:t∈Icc (0:ℝ) 1:=⟨L.le.trans T.1,T.2.trans H.le⟩
    rw [yJet,norm_mul,Real.norm_eq_abs,abs_of_nonneg (y_bound TT U).1]
    exact (mul_le_mul (y_bound TT U).2 (hM t T u (Ioo_subset_Icc_self U))
      (norm_nonneg _) ((y_bound TT U).1.trans (y_bound TT U).2)).trans_eq (mul_comm _ _)
  have DD:∀ᵐu ∂m,∀t∈Icc l h,HasDerivAt (fun v=>yvel v u) (yJet t u) t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
    intro t T;exact point_y_deriv ⟨L.trans_le T.1,T.2.trans_lt H⟩ U
  have ym(t:ℝ):Measurable (yvel t):=by unfold yvel A B;fun_prop
  have J:HasDerivAt (fun t=>∫u in Ioo (0:ℝ) 1,yvel t u) (∫u in Ioo (0:ℝ) 1,yJet s u) s:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m)
      (Icc_mem_nhds E.1 E.2) (Eventually.of_forall (fun t=>(ym t).aestronglyMeasurable))
      (y_i (Ioo_subset_Icc_self S)) (yJet_measurable s).aestronglyMeasurable
      D (dom_i.const_mul M) DD).2
  exact J.congr_of_eventuallyEq (Eventually.of_forall span_chart)

theorem actual_area_first_law {s:ℝ} (S:s∈Ioo (0:ℝ) 1):
    HasDerivAt halfArea (kappa s*(∫u in Ioo (0:ℝ) 1,yJet s u)) s :=
  area_first_law S (span_deriv S)

#print axioms span_deriv
#print axioms actual_area_first_law
end
end AdS5CFT4.Localization.AnnulusRouthian
