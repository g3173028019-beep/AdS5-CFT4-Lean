import AdS5CFT4.Moduli.CoulombWeberConnection
import AdS5CFT4.Moduli.CoulombWeberConnectionNorm
/-! Unique normalized two-mode Bogoliubov coefficients and
the actual finite-dimensional vacuum readout. The oscillator
Fock identification is the usual selected free-mode quantum
input; no quantization of the complete constrained SYM system. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWeber
open Real Complex Matrix
open scoped Matrix ComplexConjugate

theorem nonzero_mode_determinant {v m2:ℝ}(F:Mode v m2)(h:current F 0=1):
    F.Y 0*conj (F.D 0)-conj (F.Y 0)*F.D 0≠0:=by
  intro E
  have J:=congrArg Complex.im E
  simp [Complex.mul_im] at J
  unfold current at h
  simp [Complex.mul_im] at h
  linarith

theorem unique_bogoliubov {v m2:ℝ}(F:Mode v m2)(norm:current F 0=1)(a b a' b':ℂ)
    (e:∀t,a*F.Y t+b*conj (F.Y t)=a'*F.Y t+b'*conj (F.Y t)):
    a=a' ∧ b=b':=by
  have D:∀t,a*F.D t+b*conj (F.D t)=a'*F.D t+b'*conj (F.D t):=by
    intro t
    have J:HasDerivAt (fun s=>conj (F.Y s)) (conj (F.D t)) t:=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (F.first t)
    have L:=((F.first t).const_mul a).fun_add (J.const_mul b)
    have R:=((F.first t).const_mul a').fun_add (J.const_mul b')
    have K:=congrArg (fun f:ℝ→ℂ=>deriv f t) (funext e)
    rw [L.deriv,R.deriv] at K
    exact K
  have E:=(e 0)
  have H:=D 0
  have K1:(a-a')*(F.Y 0*conj (F.D 0)-conj (F.Y 0)*F.D 0)=0:=by
    linear_combination conj (F.D 0)*E-conj (F.Y 0)*H
  have K2:(b-b')*(F.Y 0*conj (F.D 0)-conj (F.Y 0)*F.D 0)=0:=by
    linear_combination F.Y 0*H-F.D 0*E
  have nz:=nonzero_mode_determinant F norm
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp K1).resolve_right nz),sub_eq_zero.mp ((mul_eq_zero.mp K2).resolve_right nz)⟩

def BogoliubovMat(a b:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=!![a,conj b;b,conj a]
def indefiniteMetric:Matrix (Fin 2) (Fin 2) ℂ:=!![1,0;0,-1]

theorem true_canonical_matrix(a b:ℂ)(h:Complex.normSq a-Complex.normSq b=1):
    (BogoliubovMat a b)ᴴ*indefiniteMetric*BogoliubovMat a b=indefiniteMetric:=by
  have Q:conj a*a-conj b*b=1:=by
    rw [←Complex.normSq_eq_conj_mul_self,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_sub,h]
    norm_num
  have Q2:a*conj a-b*conj b=1:=by rw [mul_comm a,mul_comm b,Q]
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [BogoliubovMat,indefiniteMetric,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
  all_goals first | linear_combination Q | linear_combination Q2 | linear_combination -Q | linear_combination -Q2 | ring

theorem actual_selected_canonical(v m2:ℝ):
    (BogoliubovMat (alpha v m2) (beta v m2))ᴴ*indefiniteMetric*
      BogoliubovMat (alpha v m2) (beta v m2)=indefiniteMetric:=by
  apply true_canonical_matrix
  rw [alpha_normSq]
  ring

-- Selected oscillator vacuum and one-particle sector only.
-- The usual annihilator of the initial vacuum and its normalized
-- creation vector are exact; no finite-dimensional CCR asserted.
def vacuum:Fin 2→ℂ:=![1,0]
def destroyVac:Matrix (Fin 2) (Fin 2) ℂ:=!![0,1;0,0]
def createVac:Matrix (Fin 2) (Fin 2) ℂ:=!![0,0;1,0]
def transformedVac(a b:ℂ):Fin 2→ℂ:=(a • destroyVac+(conj b) • createVac)*ᵥ vacuum

theorem actual_vacuum_image(a b:ℂ):
    transformedVac a b=![0,conj b]:=by
  ext i
  fin_cases i <;> simp [transformedVac,destroyVac,createVac,vacuum,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

def vacuumNumber(a b:ℂ):ℝ:=∑i:Fin 2,Complex.normSq (transformedVac a b i)

theorem actual_vacuum_number(a b:ℂ):vacuumNumber a b=Complex.normSq b:=by
  unfold vacuumNumber
  rw [actual_vacuum_image]
  simp [Fin.sum_univ_two,Complex.normSq_conj]

theorem actual_selected_mode_number {v:ℝ}(vp:0<v)(m2:ℝ):
    vacuumNumber (alpha v m2) (beta v m2)=Real.exp (-Real.pi*m2/v):=by
  rw [actual_vacuum_number,actual_selected_particle_coefficient vp]

#print axioms unique_bogoliubov
#print axioms actual_selected_canonical
#print axioms actual_selected_mode_number
end AdS5CFT4.Moduli.CoulombWeber
