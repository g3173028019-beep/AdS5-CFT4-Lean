import AdS5CFT4.SUSY.GaussEquation
import AdS5CFT4.SUSY.ConformalBlockCasimir
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Four-dimensional Dolan–Osborn block with literal ₂F₁ seeds
The theorem applies to arbitrary complex dimension and upper parameters where
both lower Pochhammer parameters avoid poles, the two cross-ratios lie inside
the convergence disk and the principal powers are regular. It supplies the
actual conformal-block Casimir equation, not a postulated ODE for the seeds. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open Filter
open scoped Topology ENNReal

def seed (a b h : ℂ) (x : ℂ) := x^h*(gauss (h+a) (h+b) (2*h)).sum x
def dolanOsborn (a b Δ : ℂ) (ℓ : ℕ) : ℂ→ℂ→ℂ := block (seed a b (high Δ ℓ)) (seed a b (low Δ ℓ))

def InPatch (x : ℂ) := ‖x‖ₑ<1 ∧ x∈Complex.slitPlane

theorem cpow_jet (h : ℂ) {x : ℂ} (xs : x∈Complex.slitPlane) :
    Jet (fun z:ℂ ↦ z^h) x (h*x^h/x) (h*(h-1)*x^h/x^2) := by
  have nz:=Complex.slitPlane_ne_zero xs
  have first (z : ℂ) (hz:z∈Complex.slitPlane) := (Complex.hasStrictDerivAt_cpow_const (c:=h) hz).hasDerivAt
  have near : ∀ᶠ z in 𝓝 x, z∈Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds xs
  refine ⟨(first x xs).congr_deriv ?_,?_,near.mono (fun z hz ↦ (first z hz).differentiableAt)⟩
  · rw [Complex.cpow_sub _ _ nz,Complex.cpow_one]; ring
  · have two:=((Complex.hasStrictDerivAt_cpow_const (c:=h-1) xs).hasDerivAt.const_mul h)
    apply (two.congr_of_eventuallyEq (near.mono (fun z hz ↦ (first z hz).deriv))).congr_deriv
    rw [Complex.cpow_sub _ _ nz,Complex.cpow_sub _ _ nz,Complex.cpow_one]
    field_simp [nz]

/-- The normalized ₂F₁ is one at the origin even for a terminating upper
parameter. Thus seed/x^h approaches one from within its chosen branch. -/
theorem seed_normalized (a b h : ℂ) (reg : Regular (2*h)) :
    Tendsto (fun z:ℂ ↦ seed a b h z/z^h) (𝓝[≠] 0) (𝓝 1) := by
  let p:=gauss (h+a) (h+b) (2*h)
  have hp : ‖(0:ℂ)‖ₑ<p.radius := by simp only [eNorm_zero]; exact zero_lt_one.trans_le (gauss_radius _ _ _ reg)
  have t : Tendsto p.sum (𝓝[≠] 0) (𝓝 (p.sum 0)) := (slope_deriv p hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show p.sum 0=1 from gauss_normalization ..] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have zn : z≠0 := hz
  change p.sum z=z^h*p.sum z/z^h
  exact (mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl zn))).symm

theorem explicit_seed (a b h : ℂ) (reg : Regular (2*h)) {x : ℂ} (hx : InPatch x) :
    SeedAt a b (weight h) (seed a b h) x := by
  let p:=gauss (h+a) (h+b) (2*h)
  have rx : ‖x‖ₑ<p.radius := hx.1.trans_le (gauss_radius _ _ _ reg)
  have H := (cpow_jet h hx.2).mul (disk_jet p rx)
  have f1:=H.first.deriv
  have f2:=H.second.deriv
  change deriv (seed a b h) x=_ at f1
  change deriv (deriv (seed a b h)) x=_ at f2
  constructor
  · rw [f1,f2]; exact H
  · rw [f1,f2]
    dsimp only [seed,weight,col]
    change x^2*(1-x)*((h*(h-1)*x^h/x^2)*p.sum x+2*(h*x^h/x)*(slope p).sum x+
      x^h*(slope (slope p)).sum x) -
      (a+b+1)*x^2*((h*x^h/x)*p.sum x+x^h*(slope p).sum x) -
      a*b*x*(x^h*p.sum x) = h*(h-1)*(x^h*p.sum x)
    have eqn := gauss_ode (h+a) (h+b) (2*h) reg hx.1
    change x*(1-x)*(slope (slope p)).sum x+
      (2*h-(h+a+(h+b)+1)*x)*(slope p).sum x-(h+a)*(h+b)*p.sum x=0 at eqn
    linear_combination (norm := (field_simp [Complex.slitPlane_ne_zero hx.2] <;> ring)) (x^h*x)*eqn

theorem dolan_osborn_C2 {a b Δ x y : ℂ} {ℓ : ℕ} (ne : x≠y) (X : InPatch x) (Y : InPatch y)
    (highOK : Regular (2*high Δ ℓ)) (lowOK : Regular (2*low Δ ℓ)) :
    2*halfCasimir a b (dolanOsborn a b Δ ℓ) x y =
      C2 Δ ℓ*dolanOsborn a b Δ ℓ x y :=
  physical_block ne (explicit_seed _ _ _ highOK X) (explicit_seed _ _ _ highOK Y)
    (explicit_seed _ _ _ lowOK X) (explicit_seed _ _ _ lowOK Y)

#print axioms seed_normalized
#print axioms explicit_seed
#print axioms dolan_osborn_C2
end AdS5CFT4.SUSY.Blocks
