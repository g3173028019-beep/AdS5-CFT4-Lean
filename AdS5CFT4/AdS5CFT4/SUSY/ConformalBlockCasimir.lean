import AdS5CFT4.SUSY.ConformalJets

/-! # Four-dimensional scalar four-point conformal blocks
The two-variable Casimir is the differential operator on independently
complexified cross-ratios (x,y). For arbitrary external difference parameters
a,b the four-dimensional conjugation exactly decouples two collinear Casimirs.
The antisymmetrized Dolan–Osborn seed product has the required eigenvalue.
No OPE data, convergence of an OPE, or analytic continuation is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks

def col (a b x F Fx Fxx : ℂ) := x^2*(1-x)*Fxx-(a+b+1)*x^2*Fx-a*b*x*F
def halfCasimir (a b : ℂ) (F : ℂ→ℂ→ℂ) (x y : ℂ) :=
  col a b x (F x y) (deriv (fun t ↦ F t y) x) (deriv (deriv (fun t ↦ F t y)) x) +
  col a b y (F x y) (deriv (F x) y) (deriv (deriv (F x)) y) +
  2*x*y/(x-y)*((1-x)*deriv (fun t ↦ F t y) x-(1-y)*deriv (F x) y)

def alternating (f g : ℂ→ℂ) (x y : ℂ) := f x*g y-g x*f y
def block (f g : ℂ→ℂ) (x y : ℂ) := pref x y*alternating f g x y

theorem symmetric_block (f g : ℂ→ℂ) (x y : ℂ) : block f g y x=block f g x y := by
  by_cases ne:x=y
  · subst y; rfl
  · unfold block pref alternating; field_simp [sub_ne_zero.mpr ne,sub_ne_zero.mpr (Ne.symm ne)]; ring

/-- The curvature shift is exactly −2; it is not a fitted eigenvalue. The
derivative expressions are actual first and second derivatives of pref*H. -/
theorem conjugacy (a b : ℂ) {H : ℂ→ℂ→ℂ} {x y hx hxx hy hyy : ℂ} (ne : x≠y)
    (jx : Jet (fun t ↦ H t y) x hx hxx) (jy : Jet (H x) y hy hyy) :
    halfCasimir a b (fun s t ↦ pref s t*H s t) x y =
      pref x y*(col a b x (H x y) hx hxx+col a b y (H x y) hy hyy-2*H x y) := by
  have X:=(pref_jet_x ne).mul jx
  have Y:=(pref_jet_y ne).mul jy
  unfold halfCasimir
  rw [X.first.deriv,X.second.deriv,Y.first.deriv,Y.second.deriv]
  unfold col px py pxx pyy pref
  field_simp [sub_ne_zero.mpr ne]; ring

/-- Pointwise regular eigenfunction statement, independent of a choice of
actual hypergeometric series below. Nothing is postulated about CFT states. -/
structure SeedAt (a b eig : ℂ) (f : ℂ→ℂ) (x : ℂ) : Prop where
  jet : Jet f x (deriv f x) (deriv (deriv f) x)
  ode : col a b x (f x) (deriv f x) (deriv (deriv f) x)=eig*f x

theorem compiled_eigenfunction {a b m n x y : ℂ} {f g : ℂ→ℂ} (ne : x≠y)
    (Fx : SeedAt a b m f x) (Fy : SeedAt a b m f y)
    (Gx : SeedAt a b n g x) (Gy : SeedAt a b n g y) :
    halfCasimir a b (block f g) x y=(m+n-2)*block f g x y := by
  have X:= (Fx.jet.mul (Jet.const (g y) x)).sub (Gx.jet.mul (Jet.const (f y) x))
  have Y:= ((Jet.const (f x) y).mul Gy.jet).sub ((Jet.const (g x) y).mul Fy.jet)
  change halfCasimir a b (fun s t ↦ pref s t*alternating f g s t) x y=_
  rw [conjugacy a b (H:=alternating f g) ne X Y]
  unfold block alternating col
  have p:=Fx.ode; have q:=Gx.ode; have r:=Fy.ode; have s:=Gy.ode
  unfold col at p q r s
  linear_combination (pref x y*g y)*p-(pref x y*f y)*q-(pref x y*g x)*r+(pref x y*f x)*s

def high (Δ ℓ:ℂ) := (Δ+ℓ)/2
def low (Δ ℓ:ℂ) := (Δ-ℓ-2)/2
def weight (h : ℂ) := h*(h-1)
def C2 (Δ ℓ : ℂ) := Δ*(Δ-4)+ℓ*(ℓ+2)

theorem physical_eigenvalue (Δ ℓ : ℂ) : 2*(weight (high Δ ℓ)+weight (low Δ ℓ)-2)=C2 Δ ℓ := by
  unfold weight high low C2; ring

/-- Spin is an integer label, dimension may be nonintegral or continued. -/
theorem physical_block {a b Δ x y : ℂ} {ℓ : ℕ} {f g : ℂ→ℂ} (ne : x≠y)
    (Fx : SeedAt a b (weight (high Δ ℓ)) f x) (Fy : SeedAt a b (weight (high Δ ℓ)) f y)
    (Gx : SeedAt a b (weight (low Δ ℓ)) g x) (Gy : SeedAt a b (weight (low Δ ℓ)) g y) :
    2*halfCasimir a b (block f g) x y=C2 Δ ℓ*block f g x y := by
  rw [compiled_eigenfunction ne Fx Fy Gx Gy,← mul_assoc,physical_eigenvalue]

#print axioms conjugacy
#print axioms physical_block
end AdS5CFT4.SUSY.Blocks
