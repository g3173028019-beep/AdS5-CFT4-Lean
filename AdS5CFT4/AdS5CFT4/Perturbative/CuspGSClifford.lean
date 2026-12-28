import AdS5CFT4.SUSY.SharedFock
import AdS5CFT4.Moduli.D3IIBBackground
import AdS5CFT4.Perturbative.CuspNormalJets

/-! # Physical κ-fixed cusp Dirac operator on an explicit 16-component module

Input: the type-IIB quadratic Green–Schwarz action in θ¹=θ² gauge, including
the RR term L F₅ εⁱʲ γᵢΓ⋆γⱼ/8 in the Euclidean tangent conventions below.
This is *not* a derivation or path-integral quantization of the full GS action.
The internal 16-component (complexified Majorana–Weyl) spin block uses the real
archived four-oscillator Clifford representation, not eight prescribed masses.
The radial AdS generator is timelike iE₂. Multiplication of all five generators
determines Γ⋆; the two spin connection terms cancel; the measured D3 five-form
fixes the mass. No ABJM dynamics or Hopf projection is transferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q.GS
open AdS4CFT3.HopfClifford AdS5CFT4.Moduli
set_option linter.unusedSimpArgs false

def axis : Fin 5→Axis := ![(0,false),(0,true),(1,false),(2,false),(3,false)]
theorem axis_inj : Function.Injective axis := by decide
def E (i : Fin 5) := gamma (axis i)
theorem sq (i : Fin 5) (v : Spinor) : E i (E i v)=v:=gamma_square _ _
theorem swap (i j : Fin 5) (h : j < i) (v : Spinor) : E i (E j v)= -E j (E i v) :=
  gamma_anticommute _ _ (fun e=>h.ne (axis_inj e).symm) v

def tri : EndSpin := (E 2).comp ((E 3).comp (E 4))
theorem tri_eval (v : Spinor) : tri v=E 2 (E 3 (E 4 v)):=rfl

def timeGamma : EndSpin := Complex.I • E 2
def gammaStar : EndSpin :=
  Complex.I • (E 0).comp ((E 1).comp (timeGamma.comp ((E 3).comp (E 4))))

theorem star_eval (v : Spinor) : gammaStar v= -E 0 (E 1 (tri v)) :=by
  simp [gammaStar,timeGamma,tri,LinearMap.comp_apply,smul_smul,Complex.I_mul_I]

theorem star_sq (v : Spinor) : gammaStar (gammaStar v)=v :=by
  simp (disch:=decide) only [star_eval,tri_eval,map_neg,neg_neg,swap,sq]
theorem tri_sq (v : Spinor) : tri (tri v)= -v :=by
  simp (disch:=decide) only [tri_eval,swap,sq,map_neg,neg_neg]

/-- The Gauss–Weingarten connection in the two orthonormal tangent directions
has opposite equal boosts into the *same* timelike normal. -/
def spinConnection (v : Spinor) := E 0 (E 0 (timeGamma v)) - E 1 (E 1 (timeGamma v))
theorem connection_cancels (v : Spinor) : spinConnection v=0 :=by simp [spinConnection,sq]

def antisymmetricRR (v : Spinor) := E 0 (gammaStar (E 1 v))-E 1 (gammaStar (E 0 v))
theorem rr_contraction (v : Spinor) : antisymmetricRR v=2 • tri v :=by
  simp (disch:=decide) only [antisymmetricRR,star_eval,tri_eval,swap,sq,map_neg,neg_neg,sub_neg_eq_add,two_smul]

def fluxMass (L flux : ℝ) (v : Spinor) := (((L*flux/8:ℝ):ℂ)) • antisymmetricRR v
theorem d3_flux_mass {gs L r : ℝ} (g : 0<gs) (R : 0<L) (Z : 0<r) (v : Spinor) :
   fluxMass L (IIB.magneticDensity gs L r) v=tri v :=by
  rw [fluxMass,IIB.magnetic_density g R Z,rr_contraction]
  have w : L*(4/L)/8=(1/2:ℝ):=by field_simp <;>norm_num
  rw [w,two_smul,←two_smul ℂ (tri v),smul_smul];norm_num

def D (p q m : ℝ) : EndSpin :=
  (Complex.I*(p:ℂ)) • E 0+(Complex.I*(q:ℂ)) • E 1+(m:ℂ) • tri

theorem dirac_square (p q m : ℝ) (v : Spinor) :
    D p q m (D p q m v)= -(((p^2+q^2+m^2:ℝ):ℂ) • v) :=by
  simp only [D,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add]
  simp (disch:=decide) only [tri_eval,swap,sq,map_neg,neg_neg]
  ext s
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_pow]
  ring_nf
  rw [Complex.I_sq];ring

theorem dim_block : Module.finrank ℂ Spinor=16 :=by simp [Spinor,State,Slot]

end AdS5CFT4.Perturbative.NullCusp.Q.GS
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.GS.d3_flux_mass
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.GS.dirac_square
