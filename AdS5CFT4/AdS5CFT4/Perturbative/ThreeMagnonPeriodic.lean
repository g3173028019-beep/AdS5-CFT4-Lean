import AdS5CFT4.Perturbative.ThreeMagnonScattering

/-! # Going around the third seam of the actual periodic chain

Periodic consistency places three explicit polynomial Bethe equations on the
three (possibly complex) wave numbers. They imply cyclic transport of the
six-wave expression even at direct contact of the last and first occupied
sites. Zero total momentum implements a further single-trace constraint,
distinct from periodicity of a labeled chain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon
set_option linter.unusedSimpArgs false
def quant (L : ℕ) (u v w : ℂ) := u^L*D v u*D w u=D u v*D u w

theorem quant_swap (L : ℕ) (u v w : ℂ) (h : quant L u v w) : quant L u w v := by
  unfold quant at h ⊢
  linear_combination h

theorem amp_cycle (L : ℕ) (u v w : ℂ) (h : quant L u v w) :
    u^L*B v w u=B u v w := by
  unfold B
  unfold quant at h
  linear_combination D v w*h

theorem wave_periodic (L : ℕ) (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (au : quant L u v w) (av : quant L v w u) (aw : quant L w u v) (x y z : ℤ) :
    wave u v w y z (x+L)=wave u v w x y z := by
  simp only [wave,alt,mono,zpow_add₀ hu,zpow_add₀ hv,zpow_add₀ hw,zpow_natCast]
  linear_combination
    u^x*v^y*w^z*(amp_cycle L u v w au)
    -v^x*u^y*w^z*(amp_cycle L v u w (quant_swap L v w u av))
    -u^x*w^y*v^z*(amp_cycle L u w v (quant_swap L u v w au))
    +w^x*u^y*v^z*(amp_cycle L w u v aw)
    +v^x*w^y*u^z*(amp_cycle L v w u av)
    -w^x*v^y*u^z*(amp_cycle L w v u (quant_swap L w u v aw))

theorem wave_translate (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (x y z h : ℤ) : wave u v w (x+h) (y+h) (z+h)=(u*v*w)^h*wave u v w x y z := by
  simp only [wave,alt,mono,zpow_add₀ hu,zpow_add₀ hv,zpow_add₀ hw,mul_zpow]
  ring

def ringH (L : ℕ) (f : Wv) (x y z : ℤ) : ℂ :=
  (if x+1<y then 2*f x y z-f (x+1) y z-f x (y-1) z else 0) +
  (if y+1<z then 2*f x y z-f x (y+1) z-f x y (z-1) else 0) +
  (if z+1<x+L then 2*f x y z-f (x-1) y z-f x y (z+1) else 0)

theorem wrap_reduction (L : ℕ) (f : Wv) (periodic : ∀ x y z, f y z (x+L)=f x y z)
    (contact : ∀ x y,rightC f x y=0) {x y z : ℤ} (hwrap : z<x+L) :
    ringH L f x y z=lineH f x y z := by
  unfold ringH lineH
  by_cases h : z+1<x+L
  · simp only [h,ite_true];ring
  · have e : z+1=x+L := by omega
    have e' : (x-1)+L=z := by omega
    have R := contact y z
    unfold rightC at R
    have a := periodic x y z
    have b := periodic (x-1) y z
    have c := periodic x y (z+1)
    rw [←e] at a c
    rw [e'] at b
    simp only [h,ite_false]
    linear_combination R+2*a-b-c

theorem periodic_three_scattering (L : ℕ) (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (au : quant L u v w) (av : quant L v w u) (aw : quant L w u v)
    {x y z : ℤ} (hxy : x<y) (hyz : y<z) (hwrap : z<x+L) :
    ringH L (wave u v w) x y z=en u v w*wave u v w x y z := by
  rw [wrap_reduction _ _ (wave_periodic L u v w hu hv hw au av aw) (right_cancel u v w hu hv hw) hwrap]
  exact three_particle_scattering u v w hu hv hw hxy hyz

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.wave_periodic
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.periodic_three_scattering
