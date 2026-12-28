import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Local D3 pullback on a prescribed global AdS₅×S⁵ background
Units L=1 in the dimensionless metric, τ=t/L. The spatial normalization of the
action is T₃L⁴ times the unit S³ volume. Source: Grisaru–Myers–Tafjord,
hep-th/0008015 §§2.1–2.2, eqs. (8)–(15),(24)–(29). The positive WZ coupling
is specified separately for the two oriented embeddings; the AdS brane is the
opposite RR charge in that paper's orientation convention. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real Matrix Finset

abbrev Three := Fin 3 → ℝ
abbrev Four := Fin 4 → ℝ
structure Tangent where
  time : ℝ
  radial : ℝ
  theta : ℝ
  phi : ℝ
  ads : Three
  sphere : Three

def unit3 (a b : ℝ) (x y : Three) : ℝ :=
  x 0*y 0+(sin a)^2*x 1*y 1+(sin a)^2*(sin b)^2*x 2*y 2

/-- u=r²/L², s=sin²θ denote the *point*, not replacement radial coordinates:
the tangent entry radial is the original δ(r/L). -/
def background (u s a b : ℝ) (x y : Tangent) : ℝ :=
  -(1+u)*x.time*y.time + x.radial*y.radial/(1+u) + u*unit3 a b x.ads y.ads +
  x.theta*y.theta + (1-s)*x.phi*y.phi + s*unit3 a b x.sphere y.sphere

def liftSphere (ν : ℝ) (x : Four) : Tangent := ⟨x 0,0,0,ν*x 0,0,fun i=>x i.succ⟩
def liftAdS (ν : ℝ) (x : Four) : Tangent := ⟨x 0,0,0,ν*x 0,fun i=>x i.succ,0⟩

def induced (q s a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-q,s,s*(sin a)^2,s*(sin a)^2*(sin b)^2]

theorem pull_sphere (s ν a b : ℝ) (x y : Four) :
    background 0 s a b (liftSphere ν x) (liftSphere ν y) =
      ∑ i, induced (1-(1-s)*ν^2) s a b i i * x i * y i := by
  simp [background,liftSphere,unit3,induced,Fin.sum_univ_succ];ring

theorem pull_ads (s ν a b : ℝ) (x y : Four) :
    background s 0 a b (liftAdS ν x) (liftAdS ν y) =
      ∑ i, induced (1+s-ν^2) s a b i i * x i * y i := by
  simp [background,liftAdS,unit3,induced,Fin.sum_univ_succ];ring

def density (a b : ℝ) : ℝ := (sin a)^2*sin b
theorem induced_det (q s a b : ℝ) :
    -(induced q s a b).det = q*s^3*(density a b)^2 := by
  simp [induced,Matrix.det_diagonal,Fin.prod_univ_succ,density];ring

def volume (s : ℝ) : ℝ := s*sqrt s
theorem volume_sq {s : ℝ} (hs : 0≤s) : (volume s)^2=s^3 := by
  rw [volume,mul_pow,Real.sq_sqrt hs];ring

theorem DBI_density {q s a b : ℝ} (hq : 0≤q) (hs : 0≤s) (hb : 0≤sin b) :
    sqrt (-(induced q s a b).det) = volume s * sqrt q * density a b := by
  rw [induced_det,←volume_sq hs,Real.sqrt_mul (mul_nonneg hq (sq_nonneg _)),
    Real.sqrt_mul hq,Real.sqrt_sq (by unfold volume;positivity),Real.sqrt_sq (by unfold density;positivity)]
  ring

def frameBasis (i : Fin 4) : Four := fun j => if i=j then 1 else 0
/-- The oriented C₄ pullback evaluated on an ordered frame: the angular factor
is the determinant of the four covectors dφ,dχ₁,dχ₂,dχ₃ (or dt,dα₁,dα₂,dα₃). -/
def wedge (cs : Tangent→Four) (emb : Four→Tangent) : ℝ :=
  (Matrix.of (fun (i j : Fin 4) => cs (emb (frameBasis j)) i)).det
def sphereCoframe (v : Tangent) : Four := ![v.phi,v.sphere 0,v.sphere 1,v.sphere 2]
def adsCoframe (v : Tangent) : Four := ![v.time,v.ads 0,v.ads 1,v.ads 2]

private theorem pull_frame (ν : ℝ) :
    Matrix.of (fun i j : Fin 4 => sphereCoframe (liftSphere ν (frameBasis j)) i) =
      diagonal ![ν,1,1,1] := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [sphereCoframe,liftSphere,frameBasis,diagonal_apply]
private theorem pull_frame_ads (ν : ℝ) :
    Matrix.of (fun i j : Fin 4 => adsCoframe (liftAdS ν (frameBasis j)) i) = 1 := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [adsCoframe,liftAdS,frameBasis,one_apply]

theorem WZ_sphere (s ν a b : ℝ) :
    s^2*density a b*wedge sphereCoframe (liftSphere ν) = density a b*s^2*ν := by
  simp [wedge,pull_frame,Matrix.det_diagonal,Fin.prod_univ_succ,mul_comm,mul_left_comm,mul_assoc]
theorem WZ_ads (s ν a b : ℝ) :
    s^2*density a b*wedge adsCoframe (liftAdS ν) = density a b*s^2 := by
  simp [wedge,pull_frame_ads,mul_comm]

/-- S³ angular coordinate integral; independent of the flux quantization input. -/
theorem S3_area :
    (∫ a in 0..π, (sin a)^2)*(∫ b in 0..π,sin b)*(∫ _ : ℝ in 0..2*π,1) = 2*π^2 := by
  rw [integral_sin_sq,integral_sin];simp;ring

/-- On the sphere gauge patch C₄/L⁴ = sin⁴θ dφ ∧ vol(S³). Its derivative
and full angular integral compute the five-form flux before charge quantization. -/
theorem flux_potential (θ : ℝ) :
    HasDerivAt (fun t => (sin t)^4) (4*(sin θ)^3*cos θ) θ := by
  simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply] using
    (hasDerivAt_pow 4 (sin θ)).comp θ (Real.hasDerivAt_sin θ)

theorem sphere_flux (L : ℝ) :
    L^4 * (∫ θ in 0..π/2, 4*(sin θ)^3*cos θ) *
      (∫ _ : ℝ in 0..2*π,1) * (2*π^2) = 4*π^3*L^4 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=π/2) (fun x _=>flux_potential x)
    (f':=fun θ => 4*(sin θ)^3*cos θ) (by apply Continuous.intervalIntegrable;fun_prop)
  rw [h];simp;ring

/-- Weak-coupling string normalization with the tension/charge included in C₄'s
units: T₃∫F₅/(2π)=N implies the action coefficient 2π²T₃L⁴=N. -/
theorem flux_normalization (T L : ℝ) (N : ℕ)
    (quantized : T*(4*π^3*L^4)/(2*π)=(N:ℝ)) : 2*π^2*T*L^4 = (N:ℝ) := by
  rw [div_eq_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)] at quantized
  apply mul_right_cancel₀ (show 2*π≠0 by positivity)
  linear_combination quantized

def sphereL (s ν : ℝ) := -(volume s)*sqrt (1-(1-s)*ν^2)+s^2*ν
def adsL (s ν : ℝ) := -(volume s)*sqrt (1+s-ν^2)+s^2

/-- With dimensionless time τ=t/L, physical action per unit τ is N times
these reduced Lagrangians, once 2π²T₃L⁴=N is supplied by five-form quantization. -/
theorem normalized_action (T L : ℝ) (N : ℕ) (flux : 2*π^2*T*L^4=(N:ℝ)) (s ν : ℝ) :
    2*π^2*T*L^4*sphereL s ν=N*sphereL s ν ∧
    2*π^2*T*L^4*adsL s ν=N*adsL s ν := by simp [flux]

theorem lagrangian_pullbacks {s ν a b : ℝ} (hs : 0≤s) (hb : 0≤sin b)
    (hS : 0≤1-(1-s)*ν^2) (hA : 0≤1+s-ν^2) :
    -sqrt (-(induced (1-(1-s)*ν^2) s a b).det)+s^2*density a b*wedge sphereCoframe (liftSphere ν)
       = density a b*sphereL s ν ∧
    -sqrt (-(induced (1+s-ν^2) s a b).det)+s^2*density a b*wedge adsCoframe (liftAdS ν)
       = density a b*adsL s ν := by
  rw [DBI_density hS hs hb,DBI_density hA hs hb,WZ_sphere,WZ_ads];constructor <;> simp only [sphereL,adsL] <;> ring

end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.pull_sphere
#print axioms AdS5CFT4.Protected.D3.S3_area
#print axioms AdS5CFT4.Protected.D3.lagrangian_pullbacks
