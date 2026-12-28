import AdS5CFT4.Perturbative.NarainCircleMomentum

/-! The actual Lorentzian string zero-mode on the covering line,
with worldsheet σ of period 2π. The momentum n/R is independently
quantized by NarainCircleMomentum. Compute the original Noether
energy and momentum before identifying the chiral weights. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Real MeasureTheory

def zeroMap(R α x0:ℝ)(n w:ℤ)(t s:ℝ):ℝ:=x0+α*((n:ℝ)/R)*t+(w:ℝ)*R*s

theorem zeroWinding(R α x0:ℝ)(n w:ℤ)(t s:ℝ):
    zeroMap R α x0 n w t (s+2*Real.pi)-zeroMap R α x0 n w t s=period R*w:=by
  unfold zeroMap period
  ring

theorem zeroTimeJet(R α x0:ℝ)(n w:ℤ)(t s:ℝ):
    HasDerivAt (fun u=>zeroMap R α x0 n w u s) (α*((n:ℝ)/R)) t:=by
  unfold zeroMap
  convert ((((hasDerivAt_id' t).const_mul (α*((n:ℝ)/R))).const_add x0).add_const ((w:ℝ)*R*s)) using 1 <;>ring

theorem zeroSpaceJet(R α x0:ℝ)(n w:ℤ)(t s:ℝ):
    HasDerivAt (fun u=>zeroMap R α x0 n w t u) ((w:ℝ)*R) s:=by
  unfold zeroMap
  simpa using ((hasDerivAt_id' s).const_mul ((w:ℝ)*R)).const_add (x0+α*((n:ℝ)/R)*t)

def dt(R α x0:ℝ)(n w:ℤ)(t s:ℝ):ℝ:=deriv (fun u=>zeroMap R α x0 n w u s) t
def dx(R α x0:ℝ)(n w:ℤ)(t s:ℝ):ℝ:=deriv (fun u=>zeroMap R α x0 n w t u) s

theorem dt_eq (R α x0:ℝ)(n w:ℤ)(t s:ℝ):dt R α x0 n w t s=α*((n:ℝ)/R):=
  (zeroTimeJet R α x0 n w t s).deriv
theorem dx_eq (R α x0:ℝ)(n w:ℤ)(t s:ℝ):dx R α x0 n w t s=(w:ℝ)*R:=
  (zeroSpaceJet R α x0 n w t s).deriv

def targetMomentum(R α x0:ℝ)(n w:ℤ)(t:ℝ):ℝ:=
  (∫s in (0:ℝ)..2*Real.pi,dt R α x0 n w t s)/(2*Real.pi*α)

def worldEnergy(R α x0:ℝ)(n w:ℤ)(t:ℝ):ℝ:=
  (∫s in (0:ℝ)..2*Real.pi,(dt R α x0 n w t s)^2+(dx R α x0 n w t s)^2)/(4*Real.pi*α)

def worldMomentum(R α x0:ℝ)(n w:ℤ)(t:ℝ):ℝ:=
  (∫s in (0:ℝ)..2*Real.pi,dt R α x0 n w t s*dx R α x0 n w t s)/(2*Real.pi*α)

theorem target_quantized(R x0:ℝ){α:ℝ}(hα:α≠0)(n w:ℤ)(t:ℝ):
    targetMomentum R α x0 n w t=(n:ℝ)/R:=by
  unfold targetMomentum
  simp_rw [dt_eq]
  simp
  field_simp [hα,Real.pi_ne_zero]
  <;>ring

theorem physical_energy(R x0:ℝ){α:ℝ}(hα:α≠0)(n w:ℤ)(t:ℝ):
    worldEnergy R α x0 n w t=α*((n:ℝ)/R)^2/2+((w:ℝ)*R)^2/(2*α):=by
  unfold worldEnergy
  simp_rw [dt_eq,dx_eq]
  simp
  field_simp [hα,Real.pi_ne_zero]
  <;>ring

theorem level_momentum {R α:ℝ}(hR:R≠0)(hα:α≠0)(x0:ℝ)(n w:ℤ)(t:ℝ):
    worldMomentum R α x0 n w t=(n:ℝ)*w:=by
  unfold worldMomentum
  simp_rw [dt_eq,dx_eq]
  simp
  field_simp [hR,hα,Real.pi_ne_zero]
  <;>ring

def pLeft(R α:ℝ)(n w:ℤ):ℝ:=(n:ℝ)/R+(w:ℝ)*R/α
def pRight(R α:ℝ)(n w:ℤ):ℝ:=(n:ℝ)/R-(w:ℝ)*R/α
def hLeft(R α:ℝ)(n w:ℤ):ℝ:=α*pLeft R α n w^2/4
def hRight(R α:ℝ)(n w:ℤ):ℝ:=α*pRight R α n w^2/4

theorem zero_mode_chiral(R α:ℝ)(hR:R≠0)(hα:α≠0)(x0:ℝ)(n w:ℤ)(t s:ℝ):
    zeroMap R α x0 n w t s=x0+α/2*pLeft R α n w*(t+s)+α/2*pRight R α n w*(t-s):=by
  unfold zeroMap pLeft pRight
  field_simp [hR,hα]
  ring

theorem chiral_energy {R α:ℝ}(hR:R≠0)(hα:α≠0)(x0:ℝ)(n w:ℤ)(t:ℝ):
    worldEnergy R α x0 n w t=hLeft R α n w+hRight R α n w ∧
    worldMomentum R α x0 n w t=hLeft R α n w-hRight R α n w:=by
  rw [physical_energy R x0 hα,level_momentum hR hα]
  unfold hLeft hRight pLeft pRight
  constructor <;>field_simp [hR,hα] <;>ring

#print axioms target_quantized
#print axioms chiral_energy
end AdS5CFT4.Perturbative.Narain
