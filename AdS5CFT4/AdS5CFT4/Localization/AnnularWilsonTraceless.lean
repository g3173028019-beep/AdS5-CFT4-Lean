import AdS5CFT4.Localization.DoubleWilsonCenter
import AdS5CFT4.Localization.AnnularWilsonBessel
import AdS5CFT4.Localization.Planar
/-! # True connected SU(N) cylinder in fixed 't Hooft scaling
The literal center Gaussian is removed from the finite-rank moments.
Its order-one connected contribution is exactly the first Fourier
mode of the U(N) cylinder, not an arbitrary normalization subtraction. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Annular
open JointHermite DoubleWilsonCenter

def wilsonConnectedSU(n:ℕ)(u v:ℝ):ℝ:=
  connectedSU (n+2) (u*scale (n+2)) (v*scale (n+2))

private theorem invRank_sq:
    Tendsto (fun N:ℕ↦1/(N:ℝ)^2) atTop (𝓝[>] 0):=by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa only [div_pow,one_pow,zero_pow (by decide:2≠0)] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
  · filter_upwards [eventually_ge_atTop 1] with N H
    exact one_div_pos.mpr (by positivity : (0:ℝ)<(N:ℝ)^2)

private theorem center_slope(c:ℝ):
    Tendsto (fun N:ℕ↦(N:ℝ)^2*(exp (-c/(2*N^2))-1)) atTop (𝓝 (-c/2)):=by
  have hi:HasDerivAt (fun x:ℝ↦(-c/2)*x) (-c/2) 0:=by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul (-c/2)
  have he:HasDerivAt (fun x:ℝ↦exp ((-c/2)*x)) (-c/2) 0:=by
    simpa only [mul_zero,exp_zero,one_mul,Function.comp_def] using
      (Real.hasDerivAt_exp ((-c/2)*0)).comp 0 hi
  have T:=he.tendsto_slope_zero_right.comp invRank_sq
  apply T.congr
  intro N
  change (1/(N:ℝ)^2)⁻¹*(exp ((-c/2)*(0+1/(N:ℝ)^2))-exp ((-c/2)*0))=_
  rw [zero_add,mul_zero,exp_zero,show (1/(N:ℝ)^2)⁻¹=(N:ℝ)^2 by simp,
    show (-c/2)*(1/(N:ℝ)^2)=-c/(2*N^2) by ring]

private theorem center_factor_lim(c:ℝ):
    Tendsto (fun N:ℕ↦exp (-c/(2*N^2))) atTop (𝓝 1):=by
  have H:=((tendsto_nhds_of_tendsto_nhdsWithin invRank_sq).const_mul (-c/2)).rexp
  simp only [mul_zero,exp_zero] at H
  exact H.congr (fun N↦congrArg exp (by ring))

private theorem scale_sq (N:ℕ):scale N^2=1/(N:ℝ):=by
  unfold scale
  rw [inv_pow,sq_sqrt (Nat.cast_nonneg N),one_div]

private theorem exact_exp{N:ℕ}(H:0<N)(u v:ℝ):
    exp (-((u*scale N+v*scale N)^2)/(2*N))=exp (-(u+v)^2/(2*(N:ℝ)^2)):=by
  congr 1
  rw [←add_mul,mul_pow,scale_sq]
  ring
private theorem exact_exp_sep{N:ℕ}(H:0<N)(u v:ℝ):
    exp (-((u*scale N)^2+(v*scale N)^2)/(2*N))=exp (-(u^2+v^2)/(2*(N:ℝ)^2)):=by
  congr 1
  rw [mul_pow,mul_pow,scale_sq]
  ring

theorem exact_scaled(n:ℕ)(u v:ℝ):
    wilsonConnectedSU n u v=exp (-(u+v)^2/(2*(n+2:ℝ)^2))*wilsonConnected n u v+
      ((n+2:ℝ)^2*(exp (-(u+v)^2/(2*(n+2:ℝ)^2))-exp (-(u^2+v^2)/(2*(n+2:ℝ)^2))))*
        wilson (n+2) (u*scale (n+2))*wilson (n+2) (v*scale (n+2)):=by
  unfold wilsonConnectedSU wilsonConnected
  rw [covariance_center_factor (by omega : 0<n+2),exact_exp (by omega),exact_exp_sep (by omega)]
  push_cast;ring

private theorem scale_single (u:ℝ)(U:0≤u)(N:ℕ):
    u*scale N=sqrt (u^2/(N:ℝ)):=by
  rw [scale,Real.sqrt_div (sq_nonneg u),sqrt_sq U,div_eq_mul_inv]

private theorem one_lim(u:ℝ)(U:0≤u):
    Tendsto (fun n:ℕ↦wilson (n+2) (u*scale (n+2))) atTop (𝓝 (besselRatio (u^2))):=by
  simpa only [Function.comp_def,scale_single u U] using
    (wilson_planar_limit (u^2) (sq_nonneg u)).comp (tendsto_add_atTop_nat 2)

theorem center_diff_limit(u v:ℝ):
    Tendsto (fun N:ℕ↦(N:ℝ)^2*(exp (-(u+v)^2/(2*N^2))-exp (-(u^2+v^2)/(2*N^2))))
      atTop (𝓝 (-u*v)):=by
  convert (center_slope ((u+v)^2)).sub (center_slope (u^2+v^2)) using 1
  · funext N;ring
  · ring

theorem bessel_first(u:ℝ):besselI u 1=u*besselRatio (u^2):=by
  unfold besselI besselRatio
  rw [←tsum_mul_left]
  apply tsum_congr;intro j
  unfold besselTerm
  rw [show 1+2*j=2*j+1 by omega,pow_succ,pow_mul,show 1+j=j+1 by omega];ring

theorem actual_SU_cylinder{u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (fun n:ℕ↦wilsonConnectedSU n u v) atTop
      (𝓝 (∑'k:ℕ,((k:ℝ)+2)*besselI u (k+2)*besselI v (k+2))):=by
  have A:=(center_factor_lim ((u+v)^2)).comp (tendsto_add_atTop_nat 2)
  have B:=(center_diff_limit u v).comp (tendsto_add_atTop_nat 2)
  have H:=(A.mul (actual_wilson_bessel_series U V)).add ((B.mul (one_lim u U)).mul (one_lim v V))
  have E: (fun n:ℕ↦exp (-(u+v)^2/(2*(n+2:ℝ)^2))*wilsonConnected n u v+
      ((n+2:ℝ)^2*(exp (-(u+v)^2/(2*(n+2:ℝ)^2))-exp (-(u^2+v^2)/(2*(n+2:ℝ)^2))))*
        wilson (n+2) (u*scale (n+2))*wilson (n+2) (v*scale (n+2)))= (fun n↦wilsonConnectedSU n u v):=by
    funext n;exact (exact_scaled n u v).symm
  have S:=cylinder_mode_summable U V
  change Summable (fun k:ℕ↦((k:ℝ)+1)*angularMode u (k+1:ℕ)*angularMode v (k+1:ℕ)) at S
  simp_rw [angular_bessel] at S
  have K:1*(∑'k:ℕ,((k:ℝ)+1)*besselI u (k+1)*besselI v (k+1))+
      (-u*v)*besselRatio (u^2)*besselRatio (v^2)=
      ∑'k:ℕ,((k:ℝ)+2)*besselI u (k+2)*besselI v (k+2):=by
    rw [one_mul,S.tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_add,one_mul]
    rw [bessel_first u,bessel_first v]
    have J:(∑'k:ℕ,((↑(k+1):ℝ)+1)*besselI u (k+1+1)*besselI v (k+1+1))=
      ∑'k:ℕ,((k:ℝ)+2)*besselI u (k+2)*besselI v (k+2):=by
      apply tsum_congr;intro k;push_cast;ring
    rw [J];ring
  rw [←K,←E]
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using H
#print axioms exact_scaled
#print axioms actual_SU_cylinder
end AdS5CFT4.Localization.Annular
