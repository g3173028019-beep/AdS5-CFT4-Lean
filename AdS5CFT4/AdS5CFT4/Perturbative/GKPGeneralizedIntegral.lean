import AdS5CFT4.Perturbative.GKPGeneralizedUVPrimitive
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Actual common-cutoff graded GKP continuum integral for 0<ν/κ<1.
The source quadratic gauge-fixed GS spectrum and replacing the
cylinder sum by its homogeneous long-string continuum are inputs.
No subtraction of separately divergent mode integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Generalized
open Real Set Filter MeasureTheory
open scoped Topology

def gradedPrim(u p:ℝ):ℝ:=mixedPrim u p+2*ordinaryPrim (2-u^2) p+
  4*ordinaryPrim (u^2) p-8*ordinaryPrim 1 p

theorem gradedPrim_jet(u p:ℝ)(P:0≤p)(U:0<u)(V:u<1):
    HasDerivAt (gradedPrim u) (graded u p) p:=by
  have H: u^2<1:=by nlinarith
  have A:=mixedPrim_jet u p P U V
  have B:=ordinaryPrim_jet (2-u^2) p (by linarith) P
  have C:=ordinaryPrim_jet (u^2) p (by positivity) P
  have D:=ordinaryPrim_jet 1 p zero_lt_one P
  convert ((A.add (B.const_mul 2)).add (C.const_mul 4)).sub (D.const_mul 8) using 1
  · rfl
  · unfold graded adS sphere fermion massRoot
    have E:p^2+(2-u^2)=p^2+2-u^2:=by ring
    rw [E]

theorem gradedPrim_tail(u p:ℝ)(P:0<p):
    gradedPrim u p=mixedTail u p+2*ordinaryTail (2-u^2) p+
      4*ordinaryTail (u^2) p-8*ordinaryTail 1 p+(2-u^2)*log 2:=by
  have L:log (4*p)=log (2*p)+log 2:=by
    rw [←log_mul (by positivity:2*p≠0) (by norm_num: (2:ℝ)≠0)]
    congr 1;ring
  unfold gradedPrim mixedTail ordinaryTail
  rw [L];ring

theorem gradedPrim_limit(u:ℝ)(U:0<u)(V:u<1):
    Tendsto (gradedPrim u) atTop (𝓝 (u^2-1+(2-u^2)*log 2)):=by
  have H:u^2<1:=by nlinarith
  have A:=mixedTail_limit u U V
  have B:=ordinaryTail_limit (2-u^2) (by linarith)
  have C:=ordinaryTail_limit (u^2) (by positivity)
  have D:=ordinaryTail_limit 1 zero_lt_one
  have L:=(((A.add (B.const_mul 2)).add (C.const_mul 4)).sub
      (D.const_mul 8)).add_const ((2-u^2)*log 2)
  rw [show u^2/2+2*((2-u^2)/4)+4*(u^2/4)-8*(1/4)+(2-u^2)*log 2=
    u^2-1+(2-u^2)*log 2 by ring] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p P
  exact (gradedPrim_tail u p P).symm

def vRoot(u:ℝ):ℝ:=√(1-u^2)

theorem mixedPrim_zero(u:ℝ)(U:0<u)(V:u<1):
    mixedPrim u 0 = -vRoot u+(2-u^2)*log (2*(1+vRoot u)):=by
  have V2:u^2<1:=by nlinarith
  have R:0<vRoot u:=sqrt_pos.mpr (by linarith)
  have Q:(vRoot u)^2=1-u^2:=sq_sqrt (by linarith)
  have E: mixedX u 0=2*vRoot u:=by
    unfold mixedX rad
    simp only [zero_pow (by decide: (2:ℕ)≠0),zero_add]
    rw [show 4-4*u^2 = 4*(1-u^2) by ring, sqrt_mul (by norm_num:0≤(4:ℝ))]
    norm_num [vRoot]
  have B:massRoot (massB u) (2*vRoot u)=2:=by
    have H:=massRoot_sq (massB u) (2*vRoot u) (by unfold massB;positivity)
    have B0:0≤massRoot (massB u) (2*vRoot u):=(massRoot_pos _ _ (by unfold massB;positivity)).le
    have B2:(massRoot (massB u) (2*vRoot u))^2=2^2:=by rw [H];unfold massB;nlinarith only [Q]
    exact le_antisymm ((sq_le_sq₀ B0 (by norm_num)).mp B2.le) ((sq_le_sq₀ (by norm_num) B0).mp B2.ge)
  unfold mixedPrim mixedPrimX
  rw [E,B,show massB u/4+massA u/2=2-u^2 by unfold massB massA;ring,
    show 2*vRoot u+2=2*(1+vRoot u) by ring]
  have A:massA u=4*(vRoot u)^2:=by unfold massA;nlinarith only [Q]
  rw [A]
  field_simp [R.ne'] <;> ring

theorem ordinaryPrim_zero(m:ℝ)(M:0<m):
    ordinaryPrim m 0=m/2*log (√m):=by
  unfold ordinaryPrim massRoot
  norm_num
  ring

theorem gradedPrim_zero(u:ℝ)(U:0<u)(V:u<1):
    gradedPrim u 0 = -vRoot u+(2-u^2)*log (2*(1+vRoot u))+
      (2-u^2)*log (√(2-u^2))+2*u^2*log u:=by
  have H:u^2<1:=by nlinarith
  unfold gradedPrim
  rw [mixedPrim_zero u U V,ordinaryPrim_zero _ (by linarith),
    ordinaryPrim_zero _ (by positivity),ordinaryPrim_zero 1 zero_lt_one,
    sqrt_sq U.le,sqrt_one,log_one]
  ring

/-- One-loop frequency integral in the normalization p=n/κ. -/
theorem generalized_frequency_integral(u:ℝ)(U:0<u)(V:u<1):
    (∫ p in Ioi 0,graded u p)= u^2-1+vRoot u-
      (2-u^2)*log (√(2-u^2)*(1+vRoot u))-2*u^2*log u:=by
  have H:u^2<1:=by nlinarith
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun p P=>gradedPrim_jet u p P U V)
    (graded_L1 u H.le) (gradedPrim_limit u U V),gradedPrim_zero u U V]
  have R:0<vRoot u:=sqrt_pos.mpr (by linarith)
  rw [log_mul (by positivity:2≠(0:ℝ)) (by positivity:1+vRoot u≠0),
    log_mul ((sqrt_pos.mpr (by linarith:0<2-u^2)).ne') (by positivity:1+vRoot u≠0)]
  ring

#print axioms generalized_frequency_integral
end AdS5CFT4.Perturbative.GKP.Generalized
