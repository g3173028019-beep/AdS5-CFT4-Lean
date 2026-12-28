import AdS5CFT4.Perturbative.SpinLoopHolonomy
import Mathlib.LinearAlgebra.CrossProduct

/-! # Curvature of the *actual* spinor Berry one-form

For tangent variations the differentiated Hopf connection is one-half the
oriented area form on the Bloch sphere. Conversely every real tangent
vector on the Bloch sphere has an explicit horizontal spinor lift, given
by half the corresponding Pauli matrix acting on the normalized spinor.
These two statements allow testing all physical variations, not merely
particular families of classical spins.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

abbrev SpinVector := Fin 3→ℝ
def dp (a b : SpinVector) := ∑ i,a i*b i
def trp (a b c : SpinVector) := dp a (b ⨯₃ c)

theorem lift_length (u : Spinor) : dp (bloch u) (bloch u)=(mag u)^2 := by
  simp [dp,bloch,mag,Fin.sum_univ_three,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring

theorem tangent_radius (u v : Spinor) :
    dp (bloch u) (dbloch u v)=2*mag u*(sip u v).re := by
  simp [dp,bloch,dbloch,mag,sip,Fin.sum_univ_three,Fintype.sum_bool,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring

theorem raw_curvature (u v w : Spinor) :
    trp (bloch u) (dbloch u v) (dbloch u w)=
    4*(mag u)^2*(sip v w).im-4*mag u*(conj (sip u v)*sip u w).im := by
  simp [trp,dp,bloch,dbloch,mag,sip,cross_apply,Fin.sum_univ_three,Fintype.sum_bool,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem curvature (u v w : Spinor) (hu : mag u=1) (hv : (sip u v).re=0) (hw : (sip u w).re=0) :
    trp (bloch u) (dbloch u v) (dbloch u w)/2=2*(sip v w).im := by
  rw [raw_curvature,hu];simp [Complex.mul_im,hv,hw];ring

/-- ν↦½(ν·σ)u, with the 2×2 Pauli matrices acting on the actual two spinor components. -/
def pauliLift (u : Spinor) (ν : SpinVector) : Spinor
  | false => ((ν 2:ℂ)*u false+((ν 0:ℂ)-I*ν 1)*u true)/2
  | true => (((ν 0:ℂ)+I*ν 1)*u false-(ν 2:ℂ)*u true)/2

theorem lift_frame (u : Spinor) (ν : SpinVector) :
    dbloch u (pauliLift u ν)=fun j=>mag u*ν j := by
  funext j
  fin_cases j <;> simp [dbloch,pauliLift,mag,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,div_eq_mul_inv] <;>ring

theorem lift_horizontal_pair (u : Spinor) (ν : SpinVector) :
    sip u (pauliLift u ν)=((dp (bloch u) ν / 2:ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [sip,pauliLift,dp,bloch,Fin.sum_univ_three,Fintype.sum_bool,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,div_eq_mul_inv] <;> ring

theorem all_tangents (u : Spinor) (hu : mag u=1) (ν : SpinVector) (ht : dp (bloch u) ν=0) :
    ∃ w : Spinor, sip u w=0 ∧ dbloch u w=ν := by
  refine ⟨pauliLift u ν,?_,?_⟩
  · simp [lift_horizontal_pair,ht]
  · simp [lift_frame,hu]

theorem pair_deriv {u v : ℝ→Spinor} {x : ℝ} {du dv : Spinor}
    (a : ∀ b,HasDerivAt (fun t=>u t b) (du b) x)
    (b : ∀ i,HasDerivAt (fun t=>v t i) (dv i) x) :
    HasDerivAt (fun t=>sip (u t) (v t)) (sip du (v x)+sip (u x) dv) x := by
  have c (i : Bool) : HasDerivAt (fun t=>conj (u t i)) (conj (du i)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (a i)
  convert ((c true).mul (b true)).add ((c false).mul (b false)) using 1
  · funext t;simp [sip,Fintype.sum_bool]
  · simp [sip,Fintype.sum_bool];ring

/-- On a smooth two-parameter variation, the two mixed spinor jets are the
same. All mixed derivatives cancel from dA(δ,∂t), leaving the area form. -/
theorem cartan (u v w mixed : Spinor) (hu : mag u=1) (hv : (sip u v).re=0) (hw : (sip u w).re=0) :
    (sip v w+sip u mixed).im-(sip w v+sip u mixed).im=
      trp (bloch u) (dbloch u v) (dbloch u w)/2 := by
  rw [curvature u v w hu hv hw,sip_swap v w];simp;ring

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.curvature
#print axioms AdS5CFT4.Perturbative.LongWave.all_tangents
