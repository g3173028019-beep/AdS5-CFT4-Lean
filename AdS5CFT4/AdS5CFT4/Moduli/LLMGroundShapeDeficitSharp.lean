import AdS5CFT4.Moduli.LLMGroundShapeDeficit
/-! The quantitative classical deficit bound is sharp. For each
allowed missing area a, the true inner disk plus immediate outer
annulus saturates it, with actual area and moment integrals. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.GroundShape
open Real Metric Set MeasureTheory

def swapShape(r R S:ℝ):Set ℂ:=ball 0 r ∪ (ball 0 S \ ball 0 R)

theorem swap_shape_inter {r R S:ℝ}(lo:r≤R):swapShape r R S∩ball 0 R=ball 0 r:=by
  have A:ball (0:ℂ) r⊆ball 0 R:=ball_subset_ball lo
  ext p
  simp only [swapShape,mem_inter_iff,mem_union,mem_diff]
  constructor
  · rintro ⟨h,k⟩;rcases h with h|h
    · exact h
    · exact False.elim (h.2 k)
  · intro h;exact ⟨Or.inl h,A h⟩

theorem swap_shape_union {r R S:ℝ}(lo:r≤R)(hi:R≤S):swapShape r R S∪ball 0 R=ball 0 S:=by
  have A:ball (0:ℂ) r⊆ball 0 S:=ball_subset_ball (lo.trans hi)
  have B:ball (0:ℂ) R⊆ball 0 S:=ball_subset_ball hi
  ext p
  simp only [swapShape,mem_union,mem_diff]
  constructor
  · rintro ((a|h)|b)
    · exact A a
    · exact h.1
    · exact B b
  · intro e
    by_cases h:p∈ball (0:ℂ) R
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨e,h⟩)

theorem quantitative_bound_attained {R a:ℝ}(hr:0≤R)(ap:0≤a)(amax:a≤π*R^2):
    ∃D:Set ℂ,MeasurableSet D ∧ IntegrableOn (fun p:ℂ=>‖p‖^2) D ∧
      volume D=volume (ball (0:ℂ) R) ∧ volume.real (ball (0:ℂ) R\D)=a ∧
      moment D-moment (ball 0 R)=a^2/π:=by
  let r:=sqrt (R^2-a/π)
  let S:=sqrt (R^2+a/π)
  let B:=ball (0:ℂ) R
  let D:=swapShape r R S
  have ar:0≤a/π:=div_nonneg ap pi_nonneg
  have an:a/π≤R^2:=(div_le_iff₀ pi_pos).mpr (by simpa [mul_comm] using amax)
  have rr:r^2=R^2-a/π:=sq_sqrt (sub_nonneg.mpr an)
  have ss:S^2=R^2+a/π:=sq_sqrt (by positivity)
  have rp:0≤r:=sqrt_nonneg _
  have Sp:0≤S:=sqrt_nonneg _
  have lo:r≤R:=(sq_le_sq₀ rp hr).mp (by rw [rr];linarith)
  have hi:R≤S:=(sq_le_sq₀ hr Sp).mp (by rw [ss];linarith)
  have dm:MeasurableSet D:=measurableSet_ball.union (measurableSet_ball.diff measurableSet_ball)
  have bm:MeasurableSet B:=measurableSet_ball
  have Ui:D∪B=ball 0 S:=swap_shape_union lo hi
  have In:D∩B=ball 0 r:=swap_shape_inter lo
  have sub:D⊆ball 0 S:=fun p hp=>by rw [←Ui];exact Or.inl hp
  have df:volume D≠⊤:=measure_ne_top_of_subset sub measure_ball_lt_top.ne
  have bf:volume B≠⊤:=measure_ball_lt_top.ne
  have Dm:= (disk_second_integrable S).mono_set sub
  have A:=measureReal_union_add_inter (μ:=volume) (s:=D) bm df bf
  rw [Ui,In,disk_real_area rp,disk_real_area Sp] at A
  have BB:volume.real B=π*R^2:=disk_real_area hr
  have AR:volume.real D=volume.real B:=by
    rw [rr,ss,BB] at A
    rw [BB]
    linarith
  have area:volume D=volume B:=(ENNReal.toReal_eq_toReal_iff' df bf).mp AR
  have Bdiff:=measureReal_sdiff_add_inter (μ:=volume) (s:=B) dm bf
  rw [inter_comm,In,disk_real_area rp,rr,BB] at Bdiff
  have V:volume.real (B\D)=a:=by field_simp [pi_ne_zero] at Bdiff; nlinarith
  have H:=moment_union_inter dm bm Dm (disk_second_integrable R)
  rw [Ui,In] at H
  have M:moment D-moment B=moment (ball 0 S)+moment (ball 0 r)-2*moment B:=by linarith
  refine ⟨D,dm,Dm,area,V,?_⟩
  change moment D-moment B=a^2/π
  rw [M,moment,moment,show moment B=π*R^4/2 from Superstar.actual_disk_moment _ hr,
    Superstar.actual_disk_moment _ Sp,Superstar.actual_disk_moment _ rp,
    show S^4=(S^2)^2 by ring,show r^4=(r^2)^2 by ring,ss,rr]
  field_simp [pi_ne_zero] <;>ring

#print axioms quantitative_bound_attained
end AdS5CFT4.Moduli.LLM.GroundShape
