import AdS5CFT4.Gauge.RNHelicalFrame
import AdS5CFT4.Gauge.STURCurrentModeMetric
/-! Unequal STU transverse Maxwell–metric helix, arbitrary positive
exterior f,c,R,Z_i. The orthonormal coframe has scales √f,c/√f,R,R,R.
We reuse the actual Maxwell contraction in the real triangular
KK frame, now with these physical scales and actual nonconstant
radial coefficients. EH vector KK kinetic (the usual spacelike
isometry reduction, as in NOP Eq.4.7) and the consistent STU action
are external physics inputs. No arbitrary mode stability yet. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Finset
open scoped BigOperators
abbrev V:=Fin 3→ℝ
structure Data where
  R : ℝ
  c : ℝ
  f : ℝ
  Z : V
  Q : V
  E : V
  Rpos : 0<R
  cpos : 0<c
  fpos : 0<f
  Zpos : ∀i,0<Z i
  charge : ∀i,Q i=R^3*Z i*E i
def p(D:Data)(i:Fin 3):ℝ:=D.R*D.Z i*D.f/D.c
def w(D:Data)(i:Fin 3):ℝ:=D.R*D.Z i*D.c/D.f
def gmass(D:Data)(k:ℝ)(i:Fin 3):ℝ:=D.c*D.Z i*k^2/D.R
def frameT(D:Data)(ht hr θ:ℝ):RNHelical.Base:=
  ![D.R*ht/Real.sqrt D.f*Real.cos θ,D.R*hr*Real.sqrt D.f/D.c*Real.cos θ,0]
def frameR(D:Data)(ht hr θ:ℝ):RNHelical.Base:=
  ![-D.R*ht/Real.sqrt D.f*Real.sin θ,-D.R*hr*Real.sqrt D.f/D.c*Real.sin θ,0]
def pertY(D:Data)(k a dtA ar θ:ℝ):RNHelical.Base:=
  ![dtA/(Real.sqrt D.f*D.R)*Real.cos θ,ar*Real.sqrt D.f/(D.c*D.R)*Real.cos θ,
    -k*a/D.R^2*Real.sin θ]
def pertZ(D:Data)(k a dtA ar θ:ℝ):RNHelical.Base:=
  ![-dtA/(Real.sqrt D.f*D.R)*Real.sin θ,-ar*Real.sqrt D.f/(D.c*D.R)*Real.sin θ,
    -k*a/D.R^2*Real.cos θ]
def maxwellQuad(D:Data)(k:ℝ)(i:Fin 3)(a dtA ar ht hr:ℝ):ℝ:=
  w D i*dtA^2/2-p D i*ar^2/2-gmass D k i*a^2/2-D.Q i*(dtA*hr-ar*ht)
theorem physical_quad(D:Data)(k:ℝ)(i:Fin 3)(a dtA ar ht hr θ:ℝ):
    D.c*D.R^3*D.Z i*
      RNHelical.quadMix (D.E i) (frameT D ht hr θ) (frameR D ht hr θ)
        (pertY D k a dtA ar θ) (pertZ D k a dtA ar θ)
      = maxwellQuad D k i a dtA ar ht hr:=by
  have F:Real.sqrt D.f≠0:=(Real.sqrt_pos.mpr D.fpos).ne'
  have Fs:=Real.sq_sqrt D.fpos.le
  have C:=D.cpos.ne'
  have R:=D.Rpos.ne'
  calc
    _=maxwellQuad D k i a dtA ar ht hr*(Real.sin θ^2+Real.cos θ^2):=by
      unfold RNHelical.quadMix RNHelical.mixing frameT frameR pertY pertZ maxwellQuad p w gmass
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
      rw [D.charge i,←Fs,Real.sqrt_sq (Real.sqrt_nonneg D.f)]
      field_simp [F,C,R] <;>ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,mul_one]
theorem actual_original_density(D:Data)(k:ℝ)(i:Fin 3)(a dtA ar ht hr θ ε:ℝ):
    D.c*D.R^3*D.Z i*
      RNHelical.originalKinetic (D.E i) ε (frameT D ht hr θ) (frameR D ht hr θ)
        (pertY D k a dtA ar θ) (pertZ D k a dtA ar θ)=
    D.c*D.R^3*D.Z i*(D.E i)^2/2+ε^2*maxwellQuad D k i a dtA ar ht hr+
      ε^4*(D.c*D.R^3*D.Z i*RNHelical.fourthMix (frameT D ht hr θ) (frameR D ht hr θ)
        (pertY D k a dtA ar θ) (pertZ D k a dtA ar θ)):=by
  rw [RNHelical.original_Maxwell_quadratic]
  linear_combination ε^2*physical_quad D k i a dtA ar ht hr θ
#print axioms physical_quad
#print axioms actual_original_density
end AdS5CFT4.Gauge.STUHelicalExterior
