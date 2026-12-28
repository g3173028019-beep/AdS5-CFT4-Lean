import AdS5CFT4.Localization.AnnulusFirstLaw
import AdS5CFT4.Localization.AnnulusCrossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The area of every maximal-span rotational saddle lies strictly
above the separate hemisphere pair. Hence a shallow-family crossing
exists at a strictly smaller turning angle. No uniqueness of the
maximum or the crossing, and no global-surface claim, is needed. -/
namespace AdS5CFT4.Localization.AnnulusRouthian
open Real Set Filter MeasureTheory AnnulusSaddle AnnulusLimits
open scoped Topology
noncomputable section

def supportArea (s t:ℝ):ℝ := legendre t+kappa t*halfSpan s

theorem support_deriv {s t:ℝ} (T:t∈Ioo (0:ℝ) 1) :
    HasDerivAt (supportArea s) (κD t*(halfSpan s-halfSpan t)) t := by
  convert (legendre_deriv T).add ((kappa_deriv T).mul_const (halfSpan s)) using 1
  · rfl
  · ring

theorem support_cont {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    ContinuousOn (supportArea s) (Icc s 1) := by
  have K:ContinuousOn kappa (Icc s 1):=by
    unfold kappa
    exact (by fun_prop : Continuous (fun t:ℝ=>sqrt (1-t^2))).continuousOn.div
      (by fun_prop : Continuous (fun t:ℝ=>t^2)).continuousOn
      (fun t T=>pow_ne_zero _ (S.1.trans_le T.1).ne')
  have A:ContinuousOn halfArea (Icc s 1):=
    (ren_cont.mono (Icc_subset_Icc_left S.1.le)).div continuousOn_id
      (fun t T=>(S.1.trans_le T.1).ne')
  have Y:=span_cont.mono (Icc_subset_Icc_left S.1.le)
  unfold supportArea legendre
  exact (A.sub (K.mul Y)).add (K.mul continuousOn_const)

theorem max_support_antitone {s:ℝ} (S:s∈Ioo (0:ℝ) 1)
    (M:∀t∈Icc (0:ℝ) 1,halfSpan t≤halfSpan s) :
    AntitoneOn (supportArea s) (Icc s 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc s 1) (support_cont S)
  · rw [interior_Icc]
    intro t T
    exact (support_deriv (s:=s) ⟨S.1.trans T.1,T.2⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t T
    have TT:t∈Ioo (0:ℝ) 1:=⟨S.1.trans T.1,T.2⟩
    rw [(support_deriv (s:=s) TT).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (kappa_D_neg TT).le (sub_nonneg.mpr (M t (Ioo_subset_Icc_self TT)))

theorem support_at_max (s:ℝ) : supportArea s s=halfArea s := by
  unfold supportArea legendre;ring

theorem support_at_disk (s:ℝ) : supportArea s 1= -1 := by
  unfold supportArea legendre
  rw [halfArea_one,show kappa 1=0 by simp [kappa]]
  ring

theorem max_above_disks {s:ℝ} (S:s∈Ioo (0:ℝ) 1)
    (M:∀t∈Icc (0:ℝ) 1,halfSpan t≤halfSpan s) :
    -1<halfArea s := by
  have H:=max_support_antitone S M
  have S₀:s∈Icc s 1:=⟨le_rfl,S.2.le⟩
  have S₁:(1:ℝ)∈Icc s 1:=⟨S.2.le,le_rfl⟩
  have LE:=H S₀ S₁ S.2.le
  rw [support_at_disk,support_at_max] at LE
  by_contra! E
  have EQ:halfArea s= -1:=le_antisymm E LE
  have C:∀t∈Icc s 1,supportArea s t= -1:=by
    intro t T
    have L:=H S₀ T T.1
    have R:=H T S₁ T.2
    rw [support_at_max,EQ] at L
    rw [support_at_disk] at R
    exact le_antisymm L R
  have near:∀ᶠt:ℝ in 𝓝[<] 1,t∈Ioo s 1:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds S.2).filter_mono nhdsWithin_le_nhds]
      with t T U using ⟨U,T⟩
  have hsub:𝓝[<] (1:ℝ)≤𝓝[Icc 0 1] 1:=nhdsWithin_le_iff.mpr
    (near.mono (fun _ T=>⟨(S.1.trans T.1).le,T.2.le⟩))
  have V: Tendsto halfSpan (𝓝[<] 1) (𝓝 0):=by
    simpa only [span_ends.2] using (span_cont 1 (by norm_num)).tendsto.mono_left hsub
  have N:∀ᶠt:ℝ in 𝓝[<] 1,halfSpan t<halfSpan s:=V.eventually (gt_mem_nhds (span_positive S))
  obtain ⟨t,T,W⟩:=(near.and N).exists
  have DS:=support_deriv (s:=s) (show t∈Ioo (0:ℝ) 1 from ⟨S.1.trans T.1,T.2⟩)
  have EE:supportArea s =ᶠ[𝓝 t] (fun _=> -(1:ℝ)):=by
    filter_upwards [Icc_mem_nhds T.1 T.2] with v V using C v V
  have D0:HasDerivAt (supportArea s) 0 t:=(hasDerivAt_const t (-1:ℝ)).congr_of_eventuallyEq EE
  have DNEG:=mul_neg_of_neg_of_pos (kappa_D_neg (show t∈Ioo (0:ℝ) 1 from ⟨S.1.trans T.1,T.2⟩)) (sub_pos.mpr W)
  rw [←DS.deriv,D0.deriv] at DNEG
  exact (lt_irrefl (0:ℝ)) DNEG

theorem crossing_before_max {s:ℝ} (S:s∈Ioo (0:ℝ) 1)
    (M:∀t∈Icc (0:ℝ) 1,halfSpan t≤halfSpan s) :
    ∃t∈Ioo (0:ℝ) s,halfArea t= -1 ∧ 0<halfSpan t := by
  have A:∀ᶠa:ℝ in 𝓝[>] 0,a∈Ioo (0:ℝ) s ∧ halfArea a< -1:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds S.1).filter_mono nhdsWithin_le_nhds,AnnulusCrossing.shallow]
      with a A B H using ⟨⟨A,B⟩,H⟩
  obtain ⟨a,A,HA⟩:=A.exists
  have H:=max_above_disks S M
  obtain ⟨t,T,HT⟩:=intermediate_value_Icc A.2.le (halfArea_cont.mono (Icc_subset_Ioo A.1 S.2))
    (show (-1:ℝ)∈Icc (halfArea a) (halfArea s) from ⟨HA.le,H.le⟩)
  have TS:t∈Ioo (0:ℝ) s:=⟨A.1.trans_le T.1,lt_of_le_of_ne T.2 (fun h=>by rw [h] at HT;linarith)⟩
  exact ⟨t,TS,HT,span_positive ⟨TS.1,TS.2.trans S.2⟩⟩

theorem crossing_smaller_span {s:ℝ} (S:s∈Ioo (0:ℝ) 1)
    (M:∀t∈Icc (0:ℝ) 1,halfSpan t≤halfSpan s) :
    ∃t∈Ioo (0:ℝ) s,halfArea t= -1 ∧ 0<halfSpan t ∧ halfSpan t<halfSpan s := by
  obtain ⟨t,T,H,P⟩:=crossing_before_max S M
  have TT:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans S.2⟩
  have LE:=M t (Ioo_subset_Icc_self TT)
  refine ⟨t,T,H,P,lt_of_le_of_ne LE ?_⟩
  intro EQ
  have MM:∀v∈Icc (0:ℝ) 1,halfSpan v≤halfSpan t:=by
    intro v V;rw [EQ];exact M v V
  have C:=max_above_disks TT MM
  rw [H] at C
  exact (lt_irrefl _) C

#print axioms crossing_smaller_span
#print axioms max_above_disks
#print axioms crossing_before_max
end
end AdS5CFT4.Localization.AnnulusRouthian
