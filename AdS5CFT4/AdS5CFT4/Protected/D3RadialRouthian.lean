import AdS5CFT4.Protected.D3GiantBranches

/-! # Restore the radial velocity before eliminating the azimuth
τ=t/L, s=R²/L². The lower-dimensional variational problem is the Routhian
at fixed p=J/N, *not* a Lagrangian obtained by setting φ'=1 before varying.
Only the common spherical breathing ansatz, with no higher angular harmonics,
worldvolume gauge or fermionic modes, is varied. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real Finset

def movingSphere (y ν : ℝ) (x : Four) : Tangent := {liftSphere ν x with theta:=y*x 0}
def movingAdS (v ν : ℝ) (x : Four) : Tangent := {liftAdS ν x with radial:=v*x 0}

theorem moving_sphere_pull (s y ν a b : ℝ) (x z : Four) :
    background 0 s a b (movingSphere y ν x) (movingSphere y ν z) =
    ∑ i, induced (1-y^2-(1-s)*ν^2) s a b i i *x i*z i := by
  simp [background,movingSphere,liftSphere,unit3,induced,Fin.sum_univ_succ];ring

theorem moving_ads_pull (s v ν a b : ℝ) (x z : Four) :
    background s 0 a b (movingAdS v ν x) (movingAdS v ν z) =
    ∑ i, induced (1+s-v^2/(1+s)-ν^2) s a b i i*x i*z i := by
  simp [background,movingAdS,liftAdS,unit3,induced,Fin.sum_univ_succ];ring

/-- σ=ds/dτ on the sphere where s=sin²θ. The radial tangent is dθ/dτ=y. -/
theorem sphere_speed (θ y : ℝ) :
    (2*sin θ*cos θ*y)^2=4*(sin θ)^2*(1-(sin θ)^2)*y^2 := by
  linear_combination 4*(sin θ)^2*y^2 * Real.sin_sq_add_cos_sq θ
theorem ads_speed (r v : ℝ) : (2*r*v)^2=4*(r^2)*v^2 := by ring

def chiS (s : ℝ) := 1/(4*s*(1-s))
def chiA (s : ℝ) := 1/(4*s*(1+s)^2)
def movingAS (s σ : ℝ) := 1-chiS s*σ^2
def movingAA (s σ : ℝ) := (1+s)*(1-chiA s*σ^2)

theorem radial_conversion_sphere {θ : ℝ} (y : ℝ) (hs : 0<(sin θ)^2) (h1 : (sin θ)^2<1) :
    movingAS ((sin θ)^2) (2*sin θ*cos θ*y) = 1-y^2 := by
  have hn : sin θ≠0 := by intro h; rw [h] at hs; norm_num at hs
  rw [movingAS,chiS,sphere_speed];field_simp [hs.ne',hn,show 1-(sin θ)^2≠0 by linarith]
theorem radial_conversion_ads {r : ℝ} (v : ℝ) (hr : 0<r) :
    movingAA (r^2) (2*r*v)=1+r^2-v^2/(1+r^2) := by
  rw [movingAA,chiA,ads_speed];field_simp <;> ring

def sphereR (s p σ : ℝ) := -sphereH s p * sqrt (1-chiS s*σ^2)
def adsR (s p σ : ℝ) := -(adsH s p+s^2)*sqrt (1-chiA s*σ^2)+s^2

/-- General Legendre elimination leaves −√A√(M²+(p−w)²/B)+v,
valid on the timelike branch including actual canonical momentum. -/
theorem routhian {M A B w v ν : ℝ} (hm : 0≤M) (ha : 0<A) (hb : 0<B) (ht : 0<A-B*ν^2) :
    genericL M A B w v ν - ν*momentum M A B w ν =
      -sqrt A*sqrt (M^2+(momentum M A B w ν-w)^2/B)+v := by
  have e := mass_shell M A B w v ν hb.ne' ht
  have ee : 0≤energy M A B w v ν+v := by rw [energy_velocity _ _ _ _ _ _ ht];positivity
  have root := congrArg sqrt e
  rw [Real.sqrt_sq ee,Real.sqrt_mul ha.le] at root
  unfold energy at root
  linarith

theorem sphere_moving_legendre {s σ ν : ℝ} (hs : 0<s) (h1 : s<1)
    (ha : 0<movingAS s σ) (ht : 0<movingAS s σ-(1-s)*ν^2) :
    genericL (volume s) (movingAS s σ) (1-s) (s^2) 0 ν -
      ν*momentum (volume s) (movingAS s σ) (1-s) (s^2) ν =
    sphereR s (momentum (volume s) (movingAS s σ) (1-s) (s^2) ν) σ := by
  let p := momentum (volume s) (movingAS s σ) (1-s) (s^2) ν
  have id : (volume s)^2+(p-s^2)^2/(1-s)=p^2+s/(1-s)*(p-s)^2 := by
    rw [volume_sq hs.le];field_simp [show 1-s≠0 by linarith];ring
  rw [routhian (by unfold volume;positivity) ha (sub_pos.mpr h1) ht]
  change -sqrt (movingAS s σ)*sqrt ((volume s)^2+(p-s^2)^2/(1-s))+0 = _
  rw [id];simp [sphereR,sphereH,movingAS,p,mul_comm]

theorem ads_moving_legendre {s σ ν : ℝ} (hs : 0<s) (ha : 0<movingAA s σ)
    (ht : 0<movingAA s σ-ν^2) :
    genericL (volume s) (movingAA s σ) 1 0 (s^2) ν -
      ν*momentum (volume s) (movingAA s σ) 1 0 ν =
    adsR s (momentum (volume s) (movingAA s σ) 1 0 ν) σ := by
  rw [routhian (by unfold volume;positivity) ha one_pos (by simpa using ht)]
  unfold adsR adsH movingAA
  simp only [sub_add_cancel,sub_zero,div_one,volume_sq hs.le,Real.sqrt_mul (show 0≤1+s by positivity)]
  rw [add_comm (s^3)];ring

end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.sphere_moving_legendre
#print axioms AdS5CFT4.Protected.D3.ads_moving_legendre
