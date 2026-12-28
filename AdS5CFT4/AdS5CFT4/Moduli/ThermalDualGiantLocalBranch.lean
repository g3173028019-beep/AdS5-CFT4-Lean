import AdS5CFT4.Moduli.ThermalDualGiantForce
import Mathlib.Analysis.Calculus.DerivativeTest
/-! A true nondegenerate local stationary branch of the
expanded thermal dual giant for sufficiently small positive
black mass. This is not a global thermal phase diagram.
No assumption that the unperturbed BPS radius remains extremal
is used; the exact force at y=p moves the branch inward. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalDualGiant
open Real Set Filter
open scoped Topology
open GlobalBlackNull

theorem lapse_pair_cont{μ y:ℝ}(yp:0<y):ContinuousAt (fun xy:ℝ×ℝ=>lapse xy.1 xy.2) (μ,y):=by
  unfold lapse
  fun_prop (disch:=exact yp.ne')
theorem force_pair_cont{μ y p:ℝ}(yp:0<y)(Fp:0<lapse μ y):
    ContinuousAt (fun xy:ℝ×ℝ=>force xy.1 xy.2 p) (μ,y):=by
  have D:ContinuousAt (fun xy:ℝ×ℝ=>radD xy.1 xy.2 p) (μ,y):=by
    unfold radD lapseD lapse
    fun_prop (disch:=first | exact yp.ne' | exact pow_ne_zero _ yp.ne')
  have R:ContinuousAt (fun xy:ℝ×ℝ=>rad xy.1 xy.2 p) (μ,y):=by
    unfold rad lapse
    fun_prop (disch:=exact yp.ne')
  have S:0<sqrt (rad μ y p):=sqrt_pos.mpr (by unfold rad;positivity)
  unfold force
  fun_prop (disch:=first | exact S.ne' | positivity)
theorem curv_pair_cont{μ y p:ℝ}(yp:0<y)(Fp:0<lapse μ y):
    ContinuousAt (fun xy:ℝ×ℝ=>curv xy.1 xy.2 p) (μ,y):=by
  have D:ContinuousAt (fun xy:ℝ×ℝ=>radD xy.1 xy.2 p) (μ,y):=by
    unfold radD lapseD lapse
    fun_prop (disch:=first | exact yp.ne' | exact pow_ne_zero _ yp.ne')
  have R:ContinuousAt (fun xy:ℝ×ℝ=>rad xy.1 xy.2 p) (μ,y):=by
    unfold rad lapse
    fun_prop (disch:=exact yp.ne')
  have DD:ContinuousAt (fun xy:ℝ×ℝ=>radDD xy.1 xy.2 p) (μ,y):=by
    unfold radDD lapseD lapse
    fun_prop (disch:=first | exact yp.ne' | exact pow_ne_zero _ yp.ne')
  have S:0<sqrt (rad μ y p):=sqrt_pos.mpr (by unfold rad;positivity)
  have R1:=R.sqrt
  have A:=DD.div (R1.const_mul 2) (show 2*sqrt (rad μ y p)≠0 by positivity)
  have B:=(D.pow 2).div ((R1.pow 3).const_mul 4) (show 4*(sqrt (rad μ y p))^3≠0 by positivity)
  exact (A.sub B).sub_const 2

theorem positive_box{p δmax:ℝ}(pp:0<p)(dm:0<δmax):
    ∃ δ>0,δ<p ∧ δ<δmax ∧ ∀ μ y:ℝ, |μ|≤ δ → y∈Icc (p-δ) p →
      0<y ∧ 0<lapse μ y ∧ 0<curv μ y p:=by
  have F:0<lapse 0 p:=by simp [lapse];positivity
  have C:0<curv 0 p p:=by rw [BPS_curv pp];positivity
  have A:∀ᶠ xy:ℝ×ℝ in 𝓝 ((0:ℝ),p),0 < xy.2:=by
    have C:ContinuousAt (Prod.snd:ℝ×ℝ→ℝ) ((0:ℝ),p):=continuous_snd.continuousAt
    exact C (Ioi_mem_nhds pp)
  have B:∀ᶠ xy:ℝ×ℝ in 𝓝 ((0:ℝ),p),0<lapse xy.1 xy.2:=lapse_pair_cont pp (Ioi_mem_nhds F)
  have E:∀ᶠ xy:ℝ×ℝ in 𝓝 ((0:ℝ),p),0<curv xy.1 xy.2 p:=curv_pair_cont pp F (Ioi_mem_nhds C)
  have T:{xy:ℝ×ℝ|0 < xy.2 ∧ 0<lapse xy.1 xy.2 ∧ 0<curv xy.1 xy.2 p}∈𝓝 ((0:ℝ),p):=A.and (B.and E)
  obtain ⟨e,ep,G⟩:=Metric.mem_nhds_iff.mp T
  let δ:=min (e/2) (min (p/2) (δmax/2))
  have dp:0<δ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have dl:δ<p:= ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have dd:δ<δmax:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have de:δ<e:=(min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ,dp,dl,dd,?_⟩
  intro μ y hμ hy
  have H:(μ,y)∈Metric.ball (0,p) e:=by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨hμ.trans_lt de,by rw [abs_of_nonpos (sub_nonpos.mpr hy.2)];linarith [hy.1,de]⟩
  exact G H


theorem force_cont_interval{μ p a b:ℝ}
    (E:∀z∈Icc a b,0<z ∧ 0<lapse μ z ∧ 0<curv μ z p):
    ContinuousOn (fun z=>force μ z p) (Icc a b):=by
  intro z hz
  have D:=E z hz
  exact (actual_curvature D.1 D.2.1).continuousAt.continuousWithinAt

theorem force_mono_interval{μ p a b:ℝ}
    (E:∀z∈Icc a b,0<z ∧ 0<lapse μ z ∧ 0<curv μ z p):
    StrictMonoOn (fun z=>force μ z p) (Icc a b):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (force_cont_interval E)
  intro z hz
  rw [interior_Icc] at hz
  have D:=E z (Ioo_subset_Icc_self hz)
  rw [(actual_curvature D.1 D.2.1).deriv]
  exact D.2.2

theorem left_force_neg_near{p a:ℝ}(ap:0<a)(Fp:0<lapse 0 a)(neg:force 0 a p<0):
    ∃η>0,∀ μ:ℝ, |μ|<η → force μ a p<0:=by
  have F:ContinuousAt (fun μ:ℝ=>lapse μ a) 0:=by unfold lapse;fun_prop
  have FD:ContinuousAt (fun μ:ℝ=>lapseD μ a) 0:=by unfold lapseD;fun_prop
  have R:ContinuousAt (fun μ:ℝ=>rad μ a p) 0:=F.mul_const (a^3+p^2)
  have D:ContinuousAt (fun μ:ℝ=>radD μ a p) 0:=(FD.mul_const (a^3+p^2)).add (F.mul_const (3*a^2))
  have S:0<sqrt (rad 0 a p):=sqrt_pos.mpr (by unfold rad;positivity)
  have C:ContinuousAt (fun μ:ℝ=>force μ a p) 0:=(D.div (R.sqrt.const_mul 2) (show 2*sqrt (rad 0 a p)≠0 by positivity)).sub_const (2*a)
  have N:{μ:ℝ|force μ a p<0}∈𝓝 0:=C (Iio_mem_nhds neg)
  obtain ⟨η,ep,G⟩:=Metric.mem_nhds_iff.mp N
  refine ⟨η,ep,?_⟩
  intro μ hm
  have H:μ∈Metric.ball 0 η:=by simpa [Metric.mem_ball,Real.dist_eq] using hm
  exact G H

theorem interior_root_min{μ p yh a b y:ℝ}(hy:y∈Ioo a b)
    (E:∀z∈Icc a b,0<z ∧ 0<lapse μ z ∧ 0<curv μ z p)(Y0:force μ y p=0):
    0<y ∧ 0<lapse μ y ∧
      deriv (fun u=>energyStatic μ u yh p) y=0 ∧
      0<deriv (deriv (fun u=>energyStatic μ u yh p)) y ∧
      IsLocalMin (fun u=>energyStatic μ u yh p) y:=by
  have P:=E y (Ioo_subset_Icc_self hy)
  have D:=actual_force P.1 P.2.1 (p:=p) (yh:=yh)
  have D0:deriv (fun u=>energyStatic μ u yh p) y=0:=D.deriv.trans Y0
  have H:HasDerivAt (fun u=>deriv (fun t=>energyStatic μ t yh p) u) (curv μ y p) y:=by
    apply (actual_curvature P.1 P.2.1).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    have Q:=E z (Ioo_subset_Icc_self hz)
    exact (actual_force Q.1 Q.2.1 (p:=p) (yh:=yh)).deriv
  have pos:0<deriv (deriv (fun u=>energyStatic μ u yh p)) y:=by rw [H.deriv];exact P.2.2
  exact ⟨P.1,P.2.1,D0,pos,isLocalMin_of_deriv_deriv_pos pos D0 D.continuousAt⟩

theorem root_between{μ p a b:ℝ}(ab:a<b)
    (E:∀z∈Icc a b,0<z ∧ 0<lapse μ z ∧ 0<curv μ z p)
    (neg:force μ a p<0)(pos:0<force μ b p):
    ∃ y∈Ioo a b,force μ y p=0:=by
  obtain ⟨y,hy,Y⟩:=intermediate_value_Icc ab.le (force_cont_interval E) ⟨neg.le,pos.le⟩
  have y1:a<y:=lt_of_le_of_ne hy.1 (by intro e;rw [←e] at Y;exact neg.ne Y)
  have y2:y<b:=lt_of_le_of_ne hy.2 (by intro e;rw [e] at Y;exact pos.ne' Y)
  exact ⟨y,⟨y1,y2⟩,Y⟩

theorem small_mu_local_minimum{p δmax:ℝ}(pp:0<p)(dm:0<δmax):
    ∃δ∈Ioo (0:ℝ) δmax, ∃ε>0, ∀ μ∈Ioo (0:ℝ) ε,∀ yh:ℝ,∃ y∈Ioo (p-δ) p,
      0<y ∧ 0<lapse μ y ∧
      deriv (fun u=>energyStatic μ u yh p) y=0 ∧
      0<deriv (deriv (fun u=>energyStatic μ u yh p)) y ∧
      IsLocalMin (fun u=>energyStatic μ u yh p) y:=by
  obtain ⟨δ,dp,dl,DD,Box⟩:=positive_box pp dm
  have strict:p-δ<p:=by linarith
  have Left: p-δ∈Icc (p-δ) p:=⟨le_rfl,strict.le⟩
  have Right: p∈Icc (p-δ) p:=⟨strict.le,le_rfl⟩
  have E0(z:ℝ)(hz:z∈Icc (p-δ) p):0<z ∧ 0<lapse 0 z ∧ 0<curv 0 z p:=Box 0 z (by simpa using dp.le) hz
  have Neg:force 0 (p-δ) p<0:=by
    have H:=force_mono_interval E0 Left Right strict
    change force 0 (p-δ) p<force 0 p p at H
    rwa [BPS_force pp] at H
  obtain ⟨η,ep,Good⟩:=left_force_neg_near (E0 _ Left).1 (E0 _ Left).2.1 Neg
  let ε:=min δ η
  have ee:0<ε:=lt_min dp ep
  refine ⟨δ,⟨dp,DD⟩,ε,ee,?_⟩
  intro μ hm yh
  have mq:|μ|≤δ:=by rw [abs_of_pos hm.1];exact hm.2.le.trans (min_le_left _ _)
  have mη:|μ|<η:=by rw [abs_of_pos hm.1];exact hm.2.trans_le (min_le_right _ _)
  have E(z:ℝ)(hz:z∈Icc (p-δ) p):0<z ∧ 0<lapse μ z ∧ 0<curv μ z p:=Box μ z mq hz
  have L:=Good μ mη
  have R:=positive_T_moves_BPS hm.1 pp (E p Right).2.1
  obtain ⟨y,hy,Y⟩:=root_between strict E L R
  exact ⟨y,hy,interior_root_min (yh:=yh) hy E Y⟩

#print axioms small_mu_local_minimum
end AdS5CFT4.Moduli.ThermalDualGiant
