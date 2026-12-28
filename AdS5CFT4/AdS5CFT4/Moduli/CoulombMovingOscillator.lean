import AdS5CFT4.Moduli.CoulombMovingSpectator
/-! Actual homogeneous Lorentzian spectator W oscillator on a
fixed affine two-color Coulomb background. Subtract the true
background kinetic energy. A nonzero impact parameter gives the
literal time-dependent mass b²+u²t² in the original scalar action.
Quantization and in/out particle production are not supplied. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingSpectator
open Matrix Finset CoulombKinetic
open scoped Matrix BigOperators ComplexConjugate

def sampleVelocity(u:ℝ)(wd:ℂ):Scalars 2:=fun I=>diagonalScalars (velPosition u) I+spectator 2 (rootPair wd) I
def trueKinetic(g:ℝ)(V:Scalars 2):ℝ:=(∑I,((V I)ᴴ*V I).trace.re)/(2*g^2)
def spectatorLag(g b u t:ℝ)(w wd:ℂ):ℝ:=trueKinetic g (sampleVelocity u wd)-flatEnergy g (velPosition u)-
  scalarPotential g (sampleFields b u t w)

theorem rootPair_jet {w:ℝ→ℂ}{t:ℝ}{wd:ℂ}(D:HasDerivAt w wd t)(a b:Fin 2):
    HasDerivAt (fun s=>rootPair (w s) a b) (rootPair wd a b) t:=by
  fin_cases a <;>fin_cases b <;>simp [rootPair] <;>
    first | exact hasDerivAt_const t _ | exact D | simpa [Complex.star_def] using D.star

theorem true_field_jet(B u:ℝ){w:ℝ→ℂ}{t:ℝ}{wd:ℂ}(D:HasDerivAt w wd t)(I:Fin 6)(a b:Fin 2):
    HasDerivAt (fun s=>sampleFields B u s (w s) I a b) (sampleVelocity u wd I a b) t:=by
  have P:HasDerivAt (fun s=>diagonalScalars (position B u s) I a b)
      (diagonalScalars (velPosition u) I a b) t:=by
    by_cases e:a=b
    · subst b;simpa [diagonalScalars] using (sample_position_jet B u t a I).ofReal_comp
    · simpa [diagonalScalars,Matrix.diagonal_apply_ne _ e] using hasDerivAt_const t (0:ℂ)
  have R:HasDerivAt (fun s=>spectator 2 (rootPair (w s)) I a b) (spectator 2 (rootPair wd) I a b) t:=by
    by_cases e:I=2
    · simpa [spectator,e] using rootPair_jet D a b
    · simpa [spectator,e] using hasDerivAt_const t (0:ℂ)
  simpa [sampleFields,shiftedScalars,sampleVelocity] using P.fun_add R

theorem actual_kinetic_split(g u:ℝ)(wd:ℂ):
    trueKinetic g (sampleVelocity u wd)=flatEnergy g (velPosition u)+Complex.normSq wd/g^2:=by
  unfold trueKinetic flatEnergy flatNumerator
  simp only [trace_adjoint_mul_self,Complex.ofReal_re]
  have E(I:Fin 6):frobeniusSq (sampleVelocity u wd I)=
      (∑a,(velPosition u a I)^2)+(if I=2 then 2*Complex.normSq wd else 0):=by
    by_cases h:I=2 <;>simp [frobeniusSq,sampleVelocity,spectator,h,Fin.sum_univ_two,rootPair,
      diagonalScalars,Complex.normSq_ofReal,Complex.normSq_conj,pow_two] <;>ring
  simp_rw [E,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  by_cases hg:g=0
  · simp [hg]
  · field_simp [hg] <;>ring

theorem actual_oscillator_lag(g b u t:ℝ)(w wd:ℂ):
    spectatorLag g b u t w wd=(Complex.normSq wd-(b^2+u^2*t^2)*Complex.normSq w)/g^2:=by
  rw [spectatorLag,actual_kinetic_split,sample_potential,sub_div]
  ring

theorem actual_momentum(g b u t w p:ℝ):
    HasDerivAt (fun v:ℝ=>spectatorLag g b u t (w:ℂ) (v:ℂ)) (2*p/g^2) p:=by
  simp_rw [actual_oscillator_lag,Complex.normSq_ofReal,←pow_two]
  simpa using ((hasDerivAt_pow 2 p).sub_const ((b^2+u^2*t^2)*w^2)).div_const (g^2)

theorem actual_force(g b u t w p:ℝ):
    HasDerivAt (fun v:ℝ=>spectatorLag g b u t (v:ℂ) (p:ℂ)) (-2*(b^2+u^2*t^2)*w/g^2) w:=by
  simp_rw [actual_oscillator_lag,Complex.normSq_ofReal,←pow_two]
  apply ((hasDerivAt_const w (p^2)).sub ((hasDerivAt_pow 2 w).const_mul (b^2+u^2*t^2))).div_const (g^2) |>.congr_deriv
  ring

theorem actual_EL_iff {g:ℝ}(hg:g≠0)(b u t w acceleration:ℝ):
    2*acceleration/g^2= -2*(b^2+u^2*t^2)*w/g^2 ↔ acceleration+(b^2+u^2*t^2)*w=0:=by
  rw [div_left_inj' (pow_ne_zero _ hg)]
  constructor <;>intro H <;>linarith

#print axioms true_field_jet
#print axioms actual_oscillator_lag
#print axioms actual_EL_iff
end AdS5CFT4.Moduli.MovingSpectator
