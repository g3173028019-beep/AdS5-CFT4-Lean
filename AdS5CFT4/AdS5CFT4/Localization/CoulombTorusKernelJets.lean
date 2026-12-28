import Mathlib
/-! The actual continuum radial and two compact-coordinate
second derivatives of the Coulomb-branch image kernel.
The selected rank-four angular polarization on R⁶ contributes
2ℓ=8 to the radial friction 5/r; p=7 then gives the radial
harmonic equation with effective coefficient 13/r. This is the
single-image identity, not yet the derivative interchange. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.CoulombTorus

def powerKernel(p:ℕ)(c x:ℝ):ℝ:=1/(c+x^2)^p
def jet(p:ℕ)(c x:ℝ):ℝ:= -2*(p:ℝ)*x/(c+x^2)^(p+1)
def jet2(p:ℕ)(c x:ℝ):ℝ:=
  -2*(p:ℝ)/(c+x^2)^(p+1)+4*(p:ℝ)*((p:ℝ)+1)*x^2/(c+x^2)^(p+2)

theorem kernel_jet{c x:ℝ}(H:0 < c+x^2):
    HasDerivAt (powerKernel 7 c) (jet 7 c x) x:=by
  have A:HasDerivAt (fun t:ℝ=>c+t^2) (2*x) x:=by
    convert ((hasDerivAt_id' x).pow 2).const_add c using 1 <;>ring
  have B:=((hasDerivAt_const x (1:ℝ)).div (A.pow 7) (pow_ne_zero 7 H.ne'))
  apply B.congr_deriv
  unfold jet
  norm_num
  field_simp [H.ne']
  <;>ring

theorem kernel_jet2{c x:ℝ}(H:0 < c+x^2):
    HasDerivAt (jet 7 c) (jet2 7 c x) x:=by
  have A:HasDerivAt (fun t:ℝ=>c+t^2) (2*x) x:=by
    convert ((hasDerivAt_id' x).pow 2).const_add c using 1 <;>ring
  have B:=(((hasDerivAt_id' x).const_mul (-14:ℝ)).div (A.pow 8) (pow_ne_zero 8 H.ne'))
  have F:(jet 7 c)=(fun t:ℝ=>(-14)*t/(c+t^2)^8):=by ext t;norm_num [jet]
  rw [F]
  apply B.congr_deriv
  unfold jet2
  norm_num
  field_simp [H.ne']
  <;>ring

def image(p:ℕ)(r x y:ℝ):ℝ:=1/(r^2+x^2+y^2)^p
def firstR(p:ℕ)(r x y:ℝ):ℝ:=jet p (x^2+y^2) r
def secondR(p:ℕ)(r x y:ℝ):ℝ:=jet2 p (x^2+y^2) r
def firstX(p:ℕ)(r x y:ℝ):ℝ:=jet p (r^2+y^2) x
def secondX(p:ℕ)(r x y:ℝ):ℝ:=jet2 p (r^2+y^2) x
def firstY(p:ℕ)(r x y:ℝ):ℝ:=jet p (r^2+x^2) y
def secondY(p:ℕ)(r x y:ℝ):ℝ:=jet2 p (r^2+x^2) y

theorem image_r_jet{r:ℝ}(R:0 < r)(x y:ℝ):
    HasDerivAt (fun z=>image 7 z x y) (firstR 7 r x y) r ∧
    HasDerivAt (fun z=>firstR 7 z x y) (secondR 7 r x y) r:=by
  constructor
  · have E:(fun z=>image 7 z x y)=powerKernel 7 (x^2+y^2):=by ext z;unfold image powerKernel;congr 2;ring
    rw [E]
    exact kernel_jet (by positivity)
  · exact kernel_jet2 (by positivity)
theorem image_x_jet{r:ℝ}(R:0 < r)(x y:ℝ):
    HasDerivAt (fun z=>image 7 r z y) (firstX 7 r x y) x ∧
    HasDerivAt (fun z=>firstX 7 r z y) (secondX 7 r x y) x:=by
  constructor
  · have E:(fun z=>image 7 r z y)=powerKernel 7 (r^2+y^2):=by ext z;unfold image powerKernel;congr 2;ring
    rw [E]
    exact kernel_jet (by positivity)
  · exact kernel_jet2 (by positivity)
theorem image_y_jet{r:ℝ}(R:0 < r)(x y:ℝ):
    HasDerivAt (fun z=>image 7 r x z) (firstY 7 r x y) y ∧
    HasDerivAt (fun z=>firstY 7 r x z) (secondY 7 r x y) y:=by
  constructor
  · exact kernel_jet (by positivity)
  · exact kernel_jet2 (by positivity)

theorem single_harmonic{r:ℝ}(R:0 < r)(x y:ℝ):
    secondR 7 r x y+13/r*firstR 7 r x y+secondX 7 r x y+secondY 7 r x y=0:=by
  have D:0 < r^2+x^2+y^2:=by positivity
  unfold secondR firstR secondX secondY jet2 jet
  rw [show x^2+y^2+r^2=r^2+x^2+y^2 by ring,
    show r^2+y^2+x^2=r^2+x^2+y^2 by ring]
  norm_num
  field_simp [R.ne',D.ne']
  <;>ring

#print axioms kernel_jet
#print axioms kernel_jet2
#print axioms single_harmonic
end AdS5CFT4.Localization.CoulombTorus
