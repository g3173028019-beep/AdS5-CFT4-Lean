import AdS5CFT4.Protected.ShearChordBoundary
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! # The local source is a unit, not an arbitrary homogeneous propagator
The densitized flux −z⁻³ ∇G is integrated through an actual linking two-sphere
in (z,t,u). Its limit fixes the delta strength in the Einstein shear equation. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearChord
open Real MeasureTheory Metric Set Filter
open scoped Topology
abbrev Unit3:=sphere (0:E 3) 1
abbrev surf:Measure Unit3:=(volume:Measure (E 3)).toSphere
private lemma unit (n:Unit3):((n:E 3) 0)^2+((n:E 3) 1)^2+((n:E 3) 2)^2=1:=by
  have E:=congrArg (fun y:ℝ=>y^2) (mem_sphere_zero_iff_norm.mp n.2)
  rw [EuclideanSpace.real_norm_sq_eq] at E; dsimp at E; simp only [Fin.sum_univ_three,one_pow] at E;linarith
private lemma c_bound (n:Unit3):|(n:E 3) 0|≤1:=by simpa [mem_sphere_zero_iff_norm.mp n.2] using PiLp.norm_apply_le (n:E 3) 0
def path (r s:ℝ) (n:Unit3):=K (r+s*(n:E 3) 0) r (s*(n:E 3) 1) (s*(n:E 3) 2)
private def Z (r s c:ℝ):=max (r/2) (r+s*c)
private def A (r s c:ℝ):=2*r*Z r s c+s^2
private def R (r s c:ℝ):=√(4*r*Z r s c+s^2)
private def P (r s c:ℝ):=(A r s c-s*R r s c)^2/(8*π*R r s c)
private def Rp (r s c:ℝ):=(2*r*c+s)/R r s c
private def Pp (r s c:ℝ):=(2*(A r s c-s*R r s c)*(2*r*c+2*s-R r s c-s*Rp r s c)/R r s c-
   (A r s c-s*R r s c)^2*Rp r s c/(R r s c)^2)/(8*π)
private def fluxReg (r s c:ℝ):=(P r s c-s*Pp r s c)/(Z r s c)^3
private lemma Zp {r:ℝ} (hr:0<r) (s c:ℝ):0<Z r s c:=(half_pos hr).trans_le (le_max_left ..)
private lemma Rp0 {r:ℝ} (hr:0<r) (s c:ℝ):0<R r s c:=by unfold R;have:=Zp hr s c;positivity
private lemma inball {r s c:ℝ} (hs:0<s) (h:s<r/2) (cc:|c|≤1):r/2<r+s*c:=by
  have lb: -1≤c:=(abs_le.mp cc).1;nlinarith only [mul_le_mul_of_nonneg_left lb hs.le,h]
private lemma zz {r s c:ℝ} (hs:0<s) (h:s<r/2) (cc:|c|≤1):Z r s c=r+s*c:=max_eq_right (inball hs h cc).le
private lemma on_ray {r s:ℝ} (hr:0<r) (hs:0<s) (h:s<r/2) (n:Unit3):path r s n=P r s ((n:E 3) 0)/s:=by
  let c:=(n:E 3) 0;let x:=(n:E 3) 1;let y:=(n:E 3) 2
  let z:=r+s*c;have U:c^2+x^2+y^2=1:=unit n
  have zpos:0<z:=(half_pos hr).trans (inball hs h (c_bound n))
  have rm:(z-r)^2+(s*x)^2+(s*y)^2=s^2:=by unfold z;nlinarith only [congrArg (fun u:ℝ=>s^2*u) U]
  have Az:aa z r (s*x) (s*y)=A r s c:=by unfold aa A;rw [zz hs h (c_bound n)];unfold z;nlinarith only [congrArg (fun u:ℝ=>s^2*u) U]
  have rad:radicand z r (s*x) (s*y)=(s*R r s c)^2:=by
    rw [rad_factor,rm,mul_pow s (R r s c)];unfold R;rw [sq_sqrt (by have:=Zp hr s c;positivity),zz hs h (c_bound n)]
    unfold z;nlinarith only [congrArg (fun u:ℝ=>s^4*u) U]
  have Dz:delta z r (s*x) (s*y)=s*R r s c:=by rw [delta,rad,sqrt_sq (mul_nonneg hs.le (Rp0 hr s c).le)]
  have Azpos:0<A r s c:=by unfold A;have:=Zp hr s c;positivity
  have Rpos:=Rp0 hr s c
  have rect:(A r s c-s*R r s c)*(A r s c+s*R r s c)=(2*z*r)^2:=by
    have e:=rad;unfold radicand at e;rw [Az] at e;unfold bb at e;nlinarith only [e]
  change K z r (s*x) (s*y)=P r s c/s
  rw [rationalized zpos hr (rm ▸ sq_pos_of_pos hs),cap,Az,Dz,P]
  field_simp [hs.ne',Rpos.ne',pi_ne_zero,(add_pos Azpos (mul_pos hs Rpos)).ne']
  nlinarith only [congrArg (fun t:ℝ=>t^2) rect]
private lemma Pder {r s c:ℝ} (hr:0<r) (hs:0<s) (h:s<r/2) (cc:|c|≤1):
    HasDerivAt (fun w=>P r w c) (Pp r s c) s:=by
  have E:(fun w=>Z r w c)=ᶠ[𝓝 s] fun w=>r+w*c:=by filter_upwards [Ioo_mem_nhds hs h] with w hw using zz hw.1 hw.2 cc
  have ZD:HasDerivAt (fun w=>Z r w c) c s:=by simpa using ((((hasDerivAt_id s).mul_const c).const_add r).congr_of_eventuallyEq E)
  have AD:HasDerivAt (fun w=>A r w c) (2*r*c+2*s) s:=by simpa [A] using (ZD.const_mul (2*r)).fun_add (hasDerivAt_pow 2 s)
  have RR:HasDerivAt (fun w=>R r w c) (Rp r s c) s:=by
    have H:=((ZD.const_mul (4*r)).add (hasDerivAt_pow 2 s)).sqrt (by change 4*r*Z r s c+s^2≠0;have:=Zp hr s c;positivity)
    apply H.congr_deriv;unfold Rp R;simp only [Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
  have D:=Rp0 hr s c
  have H:=((AD.sub ((hasDerivAt_id s).mul RR)).pow 2).div (RR.const_mul (8*π)) (by change 8*π*R r s c≠0;positivity)
  apply H.congr_deriv;unfold Pp;simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one];field_simp [D.ne',pi_ne_zero] <;> ring

def solidFlux (r s:ℝ):=∫ n:Unit3,-s^2*deriv (fun w=>path r w n) s/(r+s*(n:E 3) 0)^3 ∂surf
theorem unit_source {r:ℝ} (hr:0<r):Tendsto (solidFlux r) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:Continuous (fun x:ℝ×Unit3=>fluxReg r x.1 ((x.2:E 3) 0)):=by
    unfold fluxReg P Pp Rp
    have z:Continuous (fun x:ℝ×Unit3=>Z r x.1 ((x.2:E 3) 0)):=by unfold Z;fun_prop
    have rd:Continuous (fun x:ℝ×Unit3=>R r x.1 ((x.2:E 3) 0)):=by unfold R;fun_prop
    have ad:Continuous (fun x:ℝ×Unit3=>A r x.1 ((x.2:E 3) 0)):=by unfold A;fun_prop
    fun_prop (disch:=intro x;first | exact (Zp hr ..).ne' | exact (Rp0 hr ..).ne' | (have z0:=Zp hr x.1 ((x.2:E 3) 0);have r0:=Rp0 hr x.1 ((x.2:E 3) 0);positivity))
  have C₁:Continuous (fun s=>∫ n:Unit3,fluxReg r s ((n:E 3) 0) ∂surf):=by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous (μ:=surf) (f:=fun s n=>fluxReg r s ((n:E 3) 0)) C (s:=univ) isCompact_univ
  have at0 (n:Unit3):fluxReg r 0 ((n:E 3) 0)=1/(4*π):=by
    have hZ:Z r 0 ((n:E 3) 0)=r:=by simp [Z,max_eq_right (show r/2≤r by linarith)]
    have S:R r 0 ((n:E 3) 0)=2*r:=by unfold R;rw [hZ];simp only [zero_pow (by decide:(2:ℕ)≠0),add_zero];rw [show 4*r*r=(2*r)^2 by ring,sqrt_sq (by positivity)]
    unfold fluxReg P A;rw [hZ,S];field_simp [hr.ne',pi_ne_zero] <;> ring
  have area:surf.real univ=4*π:=by
    rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ (E 3)=3 by simp [E],Measure.real,EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)];ring
  have value:(∫ n:Unit3,fluxReg r 0 ((n:E 3) 0) ∂surf)=1:=by simp_rw [at0];rw [integral_const,area,smul_eq_mul];field_simp [pi_ne_zero]
  rw [←value];apply (C₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds] with s hs sm
  change 0<s at hs
  unfold solidFlux;apply integral_congr_ae;filter_upwards with n
  let c:=(n:E 3) 0
  have cc:|c|≤1:=c_bound n
  have E:(fun w=>path r w n)=ᶠ[𝓝 s] fun w=>P r w c/w:=by filter_upwards [Ioo_mem_nhds hs sm] with w hw using on_ray hr hw.1 hw.2 n
  rw [E.deriv_eq,show deriv (fun w=>P r w c/w) s=_ from ((Pder hr hs sm cc).div (hasDerivAt_id s) (show s≠0 from hs.ne')).deriv]
  change fluxReg r s c= -s^2*((Pp r s c*s-P r s c*1)/s^2)/(r+s*c)^3
  unfold fluxReg;rw [zz hs sm cc];field_simp [(show 0<s from hs).ne'] <;> ring
end AdS5CFT4.Protected.Witten.ShearChord
#print axioms AdS5CFT4.Protected.Witten.ShearChord.unit_source
