import Mathlib

/-! The actual selected rotating S³ open-string embedding
between two nonmaximal giant D3 branes. The co-rotating
Z coordinate is x+iy, the second complex plane is
sqrt(1−x²−y²) exp(i(ωt+χ)); target time is global AdS
time at the center. Derivation in Cartesian variables
does not assume the reduced Nambu–Goto chord energy.
Radius set to one, tension includes L²/α′. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real Finset
abbrev Four:=Fin 4→ℝ

def r2(x y:ℝ):ℝ:=1-x^2-y^2
def rotate(t φ x y z w:ℝ):Four:=
  ![cos t*x-sin t*y,sin t*x+cos t*y,cos φ*z-sin φ*w,sin φ*z+cos φ*w]
def dot(X Y:Four):ℝ:=∑i,X i*Y i
def point(x y χ:ℝ→ℝ)(ω t σ:ℝ):Four:=
  rotate t (ω*t+χ σ) (x σ) (y σ) (sqrt (r2 (x σ) (y σ))) 0

theorem actual_dot(t φ x y z w X Y Z W:ℝ):
    dot (rotate t φ x y z w) (rotate t φ X Y Z W)=x*X+y*Y+z*Z+w*W:=by
  simp [dot,rotate,Fin.sum_univ_four]
  linear_combination (x*X+y*Y)*Real.sin_sq_add_cos_sq t+
    (z*Z+w*W)*Real.sin_sq_add_cos_sq φ

theorem actual_unit(x y χ:ℝ→ℝ)(ω t σ:ℝ)(A:0≤r2 (x σ) (y σ)):
    dot (point x y χ ω t σ) (point x y χ ω t σ)=1:=by
  rw [point,actual_dot]
  simp only [zero_mul,add_zero,←pow_two,Real.sq_sqrt A]
  unfold r2;ring

theorem temporal_jet (x y χ:ℝ→ℝ)(ω t σ:ℝ)(i:Fin 4):
    HasDerivAt (fun z=>point x y χ ω z σ i)
      (rotate t (ω*t+χ σ) (-y σ) (x σ) 0 (ω*sqrt (r2 (x σ) (y σ))) i) t:=by
  have O:HasDerivAt (fun z:ℝ=>ω*z+χ σ) ω t:=by
    convert ((hasDerivAt_id t).const_mul ω).add_const (χ σ) using 1 <;>simp
  fin_cases i
  · simp [point,rotate]
    convert (((hasDerivAt_cos t).mul_const (x σ)).sub ((hasDerivAt_sin t).mul_const (y σ))) using 1 <;>ring
  · simp [point,rotate]
    convert (((hasDerivAt_sin t).mul_const (x σ)).add ((hasDerivAt_cos t).mul_const (y σ))) using 1 <;>ring
  · simp [point,rotate]
    convert (((hasDerivAt_cos _).comp t O).mul_const (sqrt (r2 (x σ) (y σ)))) using 1 <;>first | rfl | (funext s; rfl) | ring | (simp only [Function.comp_apply];ring)
  · simp [point,rotate]
    convert (((hasDerivAt_sin _).comp t O).mul_const (sqrt (r2 (x σ) (y σ)))) using 1 <;>first | rfl | (funext s; rfl) | ring | (simp only [Function.comp_apply];ring)

theorem radial_jet {x y:ℝ→ℝ}{σ u v:ℝ}
    (X:HasDerivAt x u σ)(Y:HasDerivAt y v σ)(A:0<r2 (x σ) (y σ)):
    HasDerivAt (fun s=>sqrt (r2 (x s) (y s)))
      (-(x σ*u+y σ*v)/sqrt (r2 (x σ) (y σ))) σ:=by
  have B:HasDerivAt (fun s=>r2 (x s) (y s)) (-2*(x σ*u+y σ*v)) σ:=by
    convert (((hasDerivAt_const σ (1:ℝ)).sub (X.pow 2)).sub (Y.pow 2)) using 1
    · rfl
    · simp;ring
  convert B.sqrt A.ne' using 1
  field_simp [(Real.sqrt_pos.2 A).ne']
  <;>ring

theorem spatial_jet {x y χ:ℝ→ℝ}{σ u v h:ℝ}
    (X:HasDerivAt x u σ)(Y:HasDerivAt y v σ)(C:HasDerivAt χ h σ)
    (A:0<r2 (x σ) (y σ))(ω t:ℝ)(i:Fin 4):
    HasDerivAt (fun z=>point x y χ ω t z i)
      (rotate t (ω*t+χ σ) u v (-(x σ*u+y σ*v)/sqrt (r2 (x σ) (y σ)))
         (h*sqrt (r2 (x σ) (y σ))) i) σ:=by
  have R:=radial_jet X Y A
  have P:HasDerivAt (fun s=>ω*t+χ s) h σ:=by simpa using C.const_add (ω*t)
  fin_cases i
  · simp [point,rotate]
    exact (X.const_mul (cos t)).sub (Y.const_mul (sin t))
  · simp [point,rotate]
    exact (X.const_mul (sin t)).add (Y.const_mul (cos t))
  · simp [point,rotate]
    convert (((hasDerivAt_cos _).comp σ P).mul R) using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  · simp [point,rotate]
    convert (((hasDerivAt_sin _).comp σ P).mul R) using 1
    · rfl
    · simp only [Function.comp_apply]
      ring

def timeTangent(x y χ:ℝ→ℝ)(ω t σ:ℝ):Four:=fun i=>deriv (fun z=>point x y χ ω z σ i) t
def spaceTangent(x y χ:ℝ→ℝ)(ω t σ:ℝ):Four:=fun i=>deriv (fun z=>point x y χ ω t z i) σ

theorem lorentz_gram {x y χ:ℝ→ℝ}{σ u v h:ℝ}
    (X:HasDerivAt x u σ)(Y:HasDerivAt y v σ)(C:HasDerivAt χ h σ)
    (A:0<r2 (x σ) (y σ))(ω t:ℝ):
    let T:=timeTangent x y χ ω t σ
    let S:=spaceTangent x y χ ω t σ
    let a:=r2 (x σ) (y σ)
    (-1:ℝ)+dot T T=-(1-ω^2)*a ∧
    dot T S=x σ*v-y σ*u+ω*a*h ∧
    dot S S=u^2+v^2+(x σ*u+y σ*v)^2/a+a*h^2 := by
  dsimp only
  have L:timeTangent x y χ ω t σ=
      rotate t (ω*t+χ σ) (-y σ) (x σ) 0 (ω*sqrt (r2 (x σ) (y σ))):=
    funext fun i=>(temporal_jet x y χ ω t σ i).deriv
  have M:spaceTangent x y χ ω t σ=
      rotate t (ω*t+χ σ) u v (-(x σ*u+y σ*v)/sqrt (r2 (x σ) (y σ)))
        (h*sqrt (r2 (x σ) (y σ))):=
    funext fun i=>(spatial_jet X Y C A ω t i).deriv
  rw [L,M,actual_dot,actual_dot,actual_dot]
  have B:=Real.sq_sqrt A.le
  refine ⟨?_,?_,?_⟩
  · unfold r2 at *
    linear_combination ω^2*B
  · linear_combination ω*h*B
  · have N:(sqrt (r2 (x σ) (y σ)))≠0:=(sqrt_pos.2 A).ne'
    field_simp [N,A.ne']
    rw [show (sqrt (r2 (x σ) (y σ)))^4=((sqrt (r2 (x σ) (y σ)))^2)^2 by ring,B]
    ring

#print axioms actual_unit
#print axioms temporal_jet
#print axioms spatial_jet
#print axioms lorentz_gram
end AdS5CFT4.Perturbative.GiantChord
