import AdS5CFT4.Moduli.LocalizedTTUV
/-! Indicial roots of the actual selected radial equation, with an
explicit controlled power-law assumption (function and its first two
derivatives). No unproved Frobenius completeness or convergent series
assertion. The required exponents are B~r^(-1) or B~r^(-7); the actual
TT-eliminated time component scales as r^(p+2). -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Filter Real
open scoped Topology

theorem necessary_UV_power {L H:ℝ}(lp:0<L)(hp:0<H)
    {B Bp Bpp:ℝ→ℝ}{p b:ℝ}(bn:b≠0)
    (rate:Tendsto (fun u=>B u/u^p) atTop (𝓝 b))
    (rateD:Tendsto (fun u=>u*Bp u/u^p) atTop (𝓝 (b*p)))
    (rateDD:Tendsto (fun u=>u^2*Bpp u/u^p) atTop (𝓝 (b*p*(p-1))))
    (row:∀u>H,polynomializedMaster (physicalBg L H u) (massSquared1 L) (B u) (Bp u) (Bpp u)=0∧
      HasDerivAt B (Bp u) u∧HasDerivAt Bp (Bpp u) u):
    p= -1∨p= -7:=by
  obtain ⟨q1,q2,q3⟩:=actual_UV_limits lp hp (massSquared1 L)
  have Llim:= (q1.mul rateDD).add (q2.mul rateD) |>.add (q3.mul rate)
  have L0:Tendsto (fun u=>masterPrincipal (physicalBg L H u)/u^2*(u^2*Bpp u/u^p)+
        masterFirst (physicalBg L H u)/u*(u*Bp u/u^p)+
        masterZero (physicalBg L H u) (massSquared1 L)*(B u/u^p)) atTop (𝓝 (0:ℝ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    have up:=hp.trans hu
    have eq:masterPrincipal (physicalBg L H u)/u^2*(u^2*Bpp u/u^p)+
        masterFirst (physicalBg L H u)/u*(u*Bp u/u^p)+
        masterZero (physicalBg L H u) (massSquared1 L)*(B u/u^p)=
        polynomializedMaster (physicalBg L H u) (massSquared1 L) (B u) (Bp u) (Bpp u)/u^p:=by
      unfold polynomializedMaster
      field_simp [up.ne',(rpow_pos_of_pos up p).ne']
    rw [eq,(row u hu).1,zero_div]
  have z:=tendsto_nhds_unique Llim L0
  unfold massSquared1 at z
  field_simp [lp.ne'] at z
  have zz:b*((p+1)*(p+7))=0:=by linear_combination z/2
  have h:=(mul_eq_zero.mp zz).resolve_left bn
  rcases mul_eq_zero.mp h with e|e
  · left;linarith
  · right;linarith

theorem UV_background_limits {L H:ℝ}(lp:0<L)(hp:0<H):
    Tendsto (fun u=>(physicalBg L H u).f/u^2) atTop (𝓝 (1/L^2))∧
    Tendsto (fun u=>(physicalBg L H u).fp/u) atTop (𝓝 (2/L^2))∧
    Tendsto (fun u=>masterD (physicalBg L H u)) atTop (𝓝 (-2)):=by
  let m:=Global.mass L H
  have cf:Continuous (Fbar L m):=by unfold Fbar;fun_prop
  have cp:Continuous (Pbar L m):=by unfold Pbar;fun_prop
  have cd:Continuous (Dbar m):=by unfold Dbar;fun_prop
  have v1:Fbar L m 0=1/L^2:=by simp [Fbar]
  have v2:Pbar L m 0=2/L^2:=by simp [Pbar]
  have v3:Dbar m 0= -2:=by simp [Dbar]
  have l1:=cf.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have l2:=cp.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have l3:=cd.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [v1] at l1;rw [v2] at l2;rw [v3] at l3
  refine ⟨?_,?_,?_⟩
  · apply l1.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    exact (compactified_background lp hp hu).1.symm
  · apply l2.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    exact (compactified_background lp hp hu).2.1.symm
  · apply l3.congr'
    filter_upwards [eventually_gt_atTop H] with u hu
    exact (compactified_background lp hp hu).2.2.symm

theorem reconstructed_time_power {L H:ℝ}(lp:0<L)(hp:0<H)
    {A B Bp:ℝ→ℝ}{p b:ℝ}
    (rate:Tendsto (fun u=>B u/u^p) atTop (𝓝 b))
    (rateD:Tendsto (fun u=>u*Bp u/u^p) atTop (𝓝 (b*p)))
    (equation:∀u>H,masterD (physicalBg L H u)*A u=
      eliminationNumer (physicalBg L H u).f (physicalBg L H u).fp u (B u) (Bp u)):
    Tendsto (fun u=>A u/u^(p+2)) atTop (𝓝 (-(p+5)*b/L^2)):=by
  obtain ⟨f,fp,d⟩:=UV_background_limits lp hp
  have q:=((((f.mul rateD).const_mul 2).add ((fp.add (f.const_mul 8)).mul rate)).div d (by norm_num))
  have l: (2*(1/L^2*(b*p))+(2/L^2+8*(1/L^2))*b)/(-2)=-(p+5)*b/L^2:=by ring
  rw [l] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (eliminationRadius L H)] with u hu
  have he:=eliminationRadius_exterior lp hp
  have hu':H<u:=he.trans hu
  have up:=hp.trans hu'
  have dn:masterD (physicalBg L H u)≠0:=by
    intro h
    have e:eliminationDenom (Global.F L (Global.mass L H) u) (Global.FD L (Global.mass L H) u) u=0:=h
    exact (ne_of_gt hu) ((uniform_pole_iff lp hp hu').mp e)
  have eq:=equation u hu'
  have a:(A u)=eliminationNumer (physicalBg L H u).f (physicalBg L H u).fp u (B u) (Bp u)/
      masterD (physicalBg L H u):=by
    apply (eq_div_iff dn).mpr
    rw [mul_comm];exact eq
  rw [a,rpow_add up]
  simp only [Pi.div_apply,rpow_two]
  unfold eliminationNumer
  field_simp [dn,up.ne',(rpow_pos_of_pos up p).ne'] <;>ring
#print axioms necessary_UV_power
#print axioms reconstructed_time_power
end AdS5CFT4.Moduli.Localized.GL
