import AdS5CFT4.Moduli.RGDiskWallSolution
import AdS5CFT4.Moduli.RGDiskSL6
import AdS5CFT4.Moduli.RGDiskCartGreen
/-! The actual Coulomb disk moment and the canonical 20' scalar
normalizable boundary coefficients. Independent measured Green
distribution/trace moments match the canonical uplift scalar
normalization at every polarization. The comparison is of the
continuum (large-N) Coulomb branch, not the full interacting
finite-N operator algebra. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Set Filter
open scoped Topology BigOperators
theorem flowX_UV {L:ℝ}(lp:0<L):Tendsto (flowX L) atTop (𝓝[<] (1:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_order.2
    constructor
    · intro a al
      let b:ℝ:=(max a 0+1)/2
      have m:max a 0<1:=max_lt_iff.mpr ⟨al,zero_lt_one⟩
      have bp:0<b:=by dsimp [b];linarith [le_max_right a 0]
      have bl:b<1:=by dsimp [b];linarith
      have ab:a<b:=by dsimp [b];linarith [le_max_left a 0]
      filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (proper L b)] with u up hu
      have h:=flowX_spec lp up
      have e:b<flowX L u:=((proper_strict lp).lt_iff_lt ⟨bp.le,bl⟩ ⟨h.1.1.le,h.1.2⟩).mp (by rw [h.2];exact hu)
      exact ab.trans e
    · intro b bb
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
      exact (flowX_spec lp up).1.2.trans bb
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
    exact (flowX_spec lp up).1.2
def uvscale(L a x:ℝ):ℝ:=L^2/a^2*(1-x^3)/x^2
theorem scale_is_warp {L a x:ℝ}(lp:0<L)(ap:0<a)(xp:0<x)(xl:x<1):
    exp (-2*warp L a x)=uvscale L a x:=by
  have e:0<1-x^3:=by have h:=pow_lt_pow_left₀ xl xp.le (by decide:3≠0);nlinarith
  have ar:0<a/L:=by positivity
  have q: -2*warp L a x= -(log (a/L)+log (a/L))-(log x+log x)+log (1-x^3):=by unfold warp;ring
  rw [q,exp_add,exp_sub,exp_neg,exp_add,exp_log ar,exp_add,exp_log xp,exp_log e]
  unfold uvscale;field_simp [lp.ne',ap.ne',xp.ne'] <;>ring
theorem planar_uv_ratio {L a x:ℝ}(lp:0<L)(ap:0<a)(xp:0<x)(xl:x<1):
    (x^2-1)/uvscale L a x= -(a^2/L^2)*x^2*(1+x)/(1+x+x^2):=by
  have e:1-x^3≠0:=by have h:=pow_lt_pow_left₀ xl xp.le (by decide:3≠0);nlinarith
  unfold uvscale
  field_simp [lp.ne',ap.ne',xp.ne',e,show 1+x+x^2≠0 by positivity] <;>ring
theorem orthogonal_uv_ratio {L a x:ℝ}(lp:0<L)(ap:0<a)(xp:0<x)(xl:x<1):
    (x⁻¹-1)/uvscale L a x=(a^2/L^2)*x/(1+x+x^2):=by
  have e:1-x^3≠0:=by have h:=pow_lt_pow_left₀ xl xp.le (by decide:3≠0);nlinarith
  unfold uvscale
  field_simp [lp.ne',ap.ne',xp.ne',e,show 1+x+x^2≠0 by positivity] <;>ring
def uvCoeff(L a:ℝ)(i:Fin 6):ℝ:=if i.1<2 then -2*a^2/(3*L^2) else a^2/(3*L^2)
theorem eig_normalizable {L a:ℝ}(lp:0<L)(ap:0<a)(i:Fin 6):
    Tendsto (fun u=>(eig (flowX L u) i-1)/exp (-2*A L a u)) atTop (𝓝 (uvCoeff L a i)):=by
  by_cases h:i.1<2
  · have c:ContinuousAt (fun x:ℝ=> -(a^2/L^2)*x^2*(1+x)/(1+x+x^2)) 1:=by fun_prop (disch:=norm_num)
    have e:=c.tendsto.comp ((flowX_UV lp).mono_right nhdsWithin_le_nhds)
    have ee:-(a^2/L^2)*(1:ℝ)^2*(1+1)/(1+1+1^2)=uvCoeff L a i:=by simp [uvCoeff,h];ring
    rw [ee] at e
    apply e.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
    have x:=flowX_spec lp up
    unfold A eig;rw [if_pos h,scale_is_warp lp ap x.1.1 x.1.2,planar_uv_ratio lp ap x.1.1 x.1.2];rfl
  · have c:ContinuousAt (fun x:ℝ=>(a^2/L^2)*x/(1+x+x^2)) 1:=by fun_prop (disch:=norm_num)
    have e:=c.tendsto.comp ((flowX_UV lp).mono_right nhdsWithin_le_nhds)
    have ee:a^2/L^2*(1:ℝ)/(1+1+1^2)=uvCoeff L a i:=by simp [uvCoeff,h];ring
    rw [ee] at e
    apply e.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
    have x:=flowX_spec lp up
    unfold A eig;rw [if_neg h,scale_is_warp lp ap x.1.1 x.1.2,orthogonal_uv_ratio lp ap x.1.1 x.1.2];rfl
def STFmoment(a:ℝ)(v:Fin 6→ℝ):ℝ:=moment2 a (v 0) (v 1)-a^2/12*(∑i,v i^2)
theorem quadrupole_dictionary {L a:ℝ}(lp:0<L)(ap:0<a)(v:Fin 6→ℝ):
    (∑i,uvCoeff L a i*v i^2)= -4/L^2*STFmoment a v:=by
  unfold STFmoment;rw [actual_moment2 ap]
  norm_num [uvCoeff,Fin.sum_univ_succ];ring
theorem actual_normalizable_quadrupole {L a:ℝ}(lp:0<L)(ap:0<a)(v:Fin 6→ℝ):
    Tendsto (fun u=>∑i:Fin 6,(eig (flowX L u) i-1)/exp (-2*A L a u)*v i^2) atTop
      (𝓝 (-4/L^2*STFmoment a v)):=by
  have h:=tendsto_finsetSum Finset.univ (fun i _=>(eig_normalizable lp ap i).mul_const (v i^2))
  rw [quadrupole_dictionary lp ap] at h;simpa [Finset.sum_apply] using h
#print axioms eig_normalizable
#print axioms quadrupole_dictionary
#print axioms actual_normalizable_quadrupole
end AdS5CFT4.Moduli.RGWall.Disk.CB
