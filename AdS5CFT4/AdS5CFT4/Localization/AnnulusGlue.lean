import AdS5CFT4.Localization.AnnulusLimits
/-! # Actual joined halves of the concentric connected annulus
The two log-radius profiles are continuous up to the turning point,
start on the two boundary circles, and join at the same bulk
circle. The turning-chart ratio θ_u/y_u tends to zero at u=1,
with no claim that u itself is a nonsingular coordinate there.
The actual span range has two distinct parameter values for every
positive span below an attained interior maximum.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnulusGlue
open AnnulusSaddle AnnulusLimits AnnulusGeometry
def leftY(s u:ℝ):ℝ:=yarc s u-halfSpan s
def rightY(s u:ℝ):ℝ:=halfSpan s-yarc s u
def left(s u φ:ℝ):Fin 3→ℝ:=cartesian (leftY s u) (θ s u) φ
def right(s u φ:ℝ):Fin 3→ℝ:=cartesian (rightY s u) (θ s u) φ
theorem arc_full {s:ℝ}(S:s∈Icc (0:ℝ) 1):IntervalIntegrable (yvel s) volume 0 1:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (y_i S)
theorem yarc_cont {s:ℝ}(S:s∈Icc (0:ℝ) 1):ContinuousOn (yarc s) (Icc (0:ℝ) 1):=by
  have H:=intervalIntegral.continuousOn_primitive_interval' (arc_full S) (a:=0) left_mem_uIcc
  change ContinuousOn (fun b:ℝ ↦∫x in (0:ℝ)..b,yvel s x) (Icc (0:ℝ) 1)
  simpa only [uIcc_of_le zero_le_one] using H
theorem joined(s φ:ℝ):left s 1 φ=right s 1 φ:=by simp [left,right,leftY,rightY,halfSpan]
theorem left_boundary(s φ:ℝ):left s 0 φ=![0,exp (-halfSpan s)*cos φ,exp (-halfSpan s)*sin φ]:=by
  simp [left,leftY,yarc,θ,cartesian,z,r]
theorem right_boundary(s φ:ℝ):right s 0 φ=![0,exp (halfSpan s)*cos φ,exp (halfSpan s)*sin φ]:=by
  simp [right,rightY,yarc,θ,cartesian,z,r]
theorem boundary_radius_ratio(s:ℝ):exp (halfSpan s)/exp (-halfSpan s)=exp (2*halfSpan s):=by
  rw [←exp_sub];congr 1;ring
theorem left_D {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1)(φ:ℝ):
    HasDerivAt (fun u ↦left s u φ)
      (tangent (leftY s u) (θ s u) φ (yvel s u) (θvel s u)) u:=
    actual_tangent ((y_D S U).sub_const _) (theta_D S U) φ
theorem right_D {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1)(φ:ℝ):
    HasDerivAt (fun u ↦right s u φ)
      (tangent (rightY s u) (θ s u) φ (-yvel s u) (θvel s u)) u:=
    actual_tangent ((y_D S U).neg.const_add _) (theta_D S U) φ
theorem right_area {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1)(φ:ℝ):
    sqrt (induced (rightY s u) (θ s u) φ (-yvel s u) (θvel s u)).det=area s u:=by
  have T:=angles S U
  rw [density T.1 T.2,neg_sq,f_exact S U,speed S U]
  unfold area;field_simp [S.1.ne',U.1.ne',(sqrt_pos.2 (Bpos S ⟨U.1.le,U.2⟩)).ne'] <;>ring
def turnRatio(s u:ℝ):ℝ:=sqrt (B s u)/(sqrt (1-s^2)*u^2)
theorem ratio_actual {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    θvel s u/yvel s u=turnRatio s u:=by
  have P:=sqrt_pos.2 (A_closed (Ioo_subset_Icc_self S) U)
  have Q:=sqrt_pos.2 (B_closed (Ioo_subset_Icc_self S) U)
  have D:=sqrt_pos.2 (sub_pos.mpr (pow_lt_one₀ S.1.le S.2 (by decide : 2≠0)))
  unfold θvel yvel turnRatio
  field_simp [P.ne',Q.ne',D.ne',U.1.ne',S.1.ne'] <;>ring
theorem turn_limit {s:ℝ}(S:s∈Ioo (0:ℝ) 1):
    Tendsto (fun u ↦θvel s u/yvel s u) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have D:=sqrt_pos.2 (sub_pos.mpr (pow_lt_one₀ S.1.le S.2 (by decide : 2≠0)))
  have C:ContinuousAt (turnRatio s) 1:=by unfold turnRatio B;fun_prop (disch:=simpa using D.ne')
  have T:Tendsto (turnRatio s) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:turnRatio s 1=0:=by simp [turnRatio,B]
    simpa only [E] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u U P
  exact (ratio_actual S ⟨P,U.out⟩).symm
theorem two_spans {s w:ℝ}(S:s∈Ioo (0:ℝ) 1)(W:0 < w)(H:w < halfSpan s):
    ∃a b:ℝ,0 < a ∧ a < s ∧ s < b ∧ b < 1 ∧ halfSpan a=w ∧ halfSpan b=w:=by
  have C:=span_cont.mono (Icc_subset_Icc le_rfl S.2.le)
  have D:=span_cont.mono (Icc_subset_Icc S.1.le le_rfl)
  obtain ⟨a,A,EA⟩:=intermediate_value_Icc S.1.le C (show w∈Icc (halfSpan 0) (halfSpan s) from ⟨by rw [span_ends.1];exact W.le,H.le⟩)
  obtain ⟨b,B,EB⟩:=intermediate_value_Icc' S.2.le D (show w∈Icc (halfSpan 1) (halfSpan s) from ⟨by rw [span_ends.2];exact W.le,H.le⟩)
  have a0:a≠0:=by intro Z;rw [Z,span_ends.1] at EA;linarith
  have as:a≠s:=by intro Z;rw [Z] at EA;linarith
  have bs:b≠s:=by intro Z;rw [Z] at EB;linarith
  have b1:b≠1:=by intro Z;rw [Z,span_ends.2] at EB;linarith
  exact ⟨a,b,lt_of_le_of_ne A.1 a0.symm,lt_of_le_of_ne A.2 as,lt_of_le_of_ne B.1 bs.symm,lt_of_le_of_ne B.2 b1,EA,EB⟩
#print axioms joined
#print axioms turn_limit
#print axioms two_spans
end AdS5CFT4.Localization.AnnulusGlue
