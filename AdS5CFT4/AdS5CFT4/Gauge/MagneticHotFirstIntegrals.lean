import AdS5CFT4.Gauge.MagneticHotGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # Conserved thermal flux and sourced anisotropy
These are differences of the actual temporal, longitudinal and transverse
Einstein equations. The polynomial expressions in metric one-jets remain
well-defined at the nonextremal horizon, where n'/n does not. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticHot
open MagneticWall Real Set Filter
open scoped ContDiff Topology
def volume4 (m:Warp) (r:ℝ):=m.n r*m.z r*(m.w r)^2
def heat (m:Warp) (r:ℝ):=(m.w r)^2*(m.z r*deriv m.n r-m.n r*deriv m.z r)
def anis (m:Warp) (r:ℝ):=m.n r*m.w r*(m.w r*deriv m.z r-m.z r*deriv m.w r)
theorem volume_jet {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    HasDerivAt (volume4 m) (volume4 m r*theta m r) r:=by
  obtain ⟨n,z,w⟩:=h.positive r p;obtain ⟨N,Z,W⟩:=h.jets r p
  apply (((jet n N).mul (jet z Z)).mul ((jet w W).pow 2)).congr_deriv
  simp [volume4,theta];ring
theorem geometric_fluxes {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    heat m r=volume4 m r*(lnD m.n r-lnD m.z r) ∧
    anis m r=volume4 m r*(lnD m.z r-lnD m.w r):=by
  obtain ⟨n,z,w⟩:=h.positive r p
  simp only [heat,anis,volume4,lnD];constructor <;>field_simp [n.ne',z.ne',w.ne'] <;>ring
theorem flux_jets {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    HasDerivAt (heat m) 0 r ∧ HasDerivAt (anis m) (volume4 m r*properMass m B r/2) r:=by
  obtain ⟨n,z,w⟩:=h.positive r p;obtain ⟨N,Z,W⟩:=h.jets r p
  have F:=((volume_jet h p).mul ((dj n N).hasDerivAt.sub (dj z Z).hasDerivAt))
  have S:=((volume_jet h p).mul ((dj z Z).hasDerivAt.sub (dj w W).hasDerivAt))
  have e:=shear_rows h p;constructor
  · apply (F.congr_deriv ?_).congr_of_eventuallyEq
    · exact (eventually_gt_nhds p).mono (fun t ht=>(geometric_fluxes h ht).1)
    · change volume4 m r*theta m r*(lnD m.n r-lnD m.z r)+volume4 m r*(deriv (lnD m.n) r-deriv (lnD m.z) r)=0
      rw [e.1];ring
  · apply (S.congr_deriv ?_).congr_of_eventuallyEq
    · exact (eventually_gt_nhds p).mono (fun t ht=>(geometric_fluxes h ht).2)
    · change volume4 m r*theta m r*(lnD m.z r-lnD m.w r)+volume4 m r*(deriv (lnD m.z) r-deriv (lnD m.w) r)=_
      rw [e.2];ring

structure Horizon (m:Warp):Prop where
  zero:m.n 0=0
  positive:0<m.z 0 ∧ 0<m.w 0 ∧ 0<deriv m.n 0
  regular:ContDiffAt ℝ 1 m.n 0 ∧ ContDiffAt ℝ 1 m.z 0 ∧ ContDiffAt ℝ 1 m.w 0

private lemma derivatives0 {f:ℝ→ℝ} (F:ContDiffAt ℝ 1 f 0):ContinuousAt (deriv f) 0:=by
  have s:ContDiffAt ℝ 0 (deriv f) 0:=(F.fderiv_right (by decide)).clm_apply (g:=fun _=>(1:ℝ)) contDiffAt_const
  exact s.continuousAt
theorem horizon_continuity {m:Warp} (H:Horizon m):ContinuousAt (heat m) 0 ∧ ContinuousAt (anis m) 0:=by
  obtain ⟨n,z,w⟩:=H.regular
  have N:=derivatives0 n;have Z:=derivatives0 z;have W:=derivatives0 w
  constructor
  · exact (w.continuousAt.pow 2).mul ((z.continuousAt.mul N).sub (n.continuousAt.mul Z))
  · exact ((n.continuousAt.mul w.continuousAt).mul ((w.continuousAt.mul Z).sub (z.continuousAt.mul W)))

theorem conserved {m:Warp} {B:ℝ} (h:OnShell m B) (H:Horizon m) {r:ℝ} (p:0≤r):
    heat m r=deriv m.n 0*m.z 0*(m.w 0)^2:=by
  have C {s t:ℝ} (ps:0<s) (pt:0<t):heat m s=heat m t:=
    isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Ioi 0) isPreconnected_Ioi
      (fun y hy=>(flux_jets h hy).1.differentiableAt.differentiableWithinAt)
      (fun y hy=>(flux_jets h hy).1.deriv) ps pt
  have H1:Tendsto (heat m) (𝓝[>] 0) (𝓝 (heat m 1)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht;exact (C (t:=1) ht zero_lt_one).symm
  have H0:=tendsto_nhds_unique ((horizon_continuity H).1.tendsto.mono_left nhdsWithin_le_nhds) H1
  have er:heat m r=heat m 0:=by rcases p.eq_or_lt with e|e;rw [←e];exact (C e zero_lt_one).trans H0.symm
  rw [er,heat,H.zero];ring

theorem anis_strict {m:Warp} {B:ℝ} (h:OnShell m B) (H:Horizon m) (b:B≠0):
    StrictMonoOn (anis m) (Ici 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro t ht;change 0≤t at ht;rcases ht.eq_or_lt with E|p
    · subst t;exact (horizon_continuity H).2.continuousWithinAt
    · exact (flux_jets h p).2.continuousAt.continuousWithinAt
  · intro t ht;rw [interior_Ici] at ht;rw [(flux_jets h ht).2.deriv]
    obtain ⟨N,Z,W⟩:=h.positive t ht
    exact div_pos (mul_pos (mul_pos (mul_pos N Z) (sq_pos_of_pos W)) (sq_pos_of_ne_zero (div_ne_zero b (pow_ne_zero 2 W.ne')))) (by norm_num)
theorem anis_pos {m:Warp} {B r:ℝ} (h:OnShell m B) (H:Horizon m) (b:B≠0) (p:0<r):0<anis m r:=by
  have E:=anis_strict h H b (show (0:ℝ)≤0 from le_rfl) (show r∈Ici 0 from p.le) p
  simpa [anis,H.zero] using E

#print axioms flux_jets
#print axioms conserved
#print axioms anis_strict
end AdS5CFT4.Gauge.MagneticHot
