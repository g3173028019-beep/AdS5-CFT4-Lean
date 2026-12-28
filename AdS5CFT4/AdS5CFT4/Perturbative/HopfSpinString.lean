import AdS5CFT4.Perturbative.SpinBlochBond
import AdS5CFT4.Perturbative.CircularStringGeometry

/-! # The Hopf metric and uniform-spin Cauchy data of a fast extended string

Both the two complex string coordinates and the corresponding Bloch tangent
are explicit. A fast common phase carries the conserved diagonal SO(2) charge.
The off-diagonal Virasoro constraint demands a horizontal lift on this
time slice, not an arbitrary loop with neglected fiber holonomy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Real Penrose
open scoped ComplexConjugate BigOperators
set_option linter.unusedSimpArgs false

def spinFour (u : Spinor) : Four := ![(u false).re,(u false).im,(u true).re,(u true).im]
def s5 (u : Spinor) := sixEucl 0 0 (spinFour u)

theorem s5_induced (u v : Spinor) : inner ℝ (s5 u) (s5 v)=(sip u v).re := by
  simp [s5,sixEucl_pair,d4,spinFour,sip,Fin.sum_univ_four,Fintype.sum_bool,Complex.mul_re]
  ring

theorem s5_unit (u : Spinor) (hu : mag u=1) : inner ℝ (s5 u) (s5 u)=1 := by rw [s5_induced,sip_self,hu];rfl

def dbloch (u v : Spinor) : Fin 3→ℝ :=
  ![2*(conj (v false)*u true+conj (u false)*v true).re,
    2*(conj (v false)*u true+conj (u false)*v true).im,
    2*(conj (u false)*v false-conj (u true)*v true).re]

theorem hopf_tangent (u v : Spinor) :
    (∑ q : Fin 3,(dbloch u v q)^2)=4*mag u*mag v-4*(sip u v).im^2 := by
  simp [dbloch,mag,sip,Fin.sum_univ_three,Fintype.sum_bool,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem dbloch_deriv {u : ℝ→Spinor} {v : Spinor} {x : ℝ}
    (D : ∀ b,HasDerivAt (fun t=>u t b) (v b) x) (q : Fin 3) :
    HasDerivAt (fun t=>bloch (u t) q) (dbloch (u x) v q) x := by
  have star (b : Bool) : HasDerivAt (fun t=>conj (u t b)) (conj (v b)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (D b)
  have cross := (star false).mul (D true)
  have reC : HasDerivAt (fun t=>(conj (u t false)*u t true).re)
      (conj (v false)*u x true+conj (u x false)*v true).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x cross
  have imC : HasDerivAt (fun t=>(conj (u t false)*u t true).im)
      (conj (v false)*u x true+conj (u x false)*v true).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x cross
  have S (b : Bool) : HasDerivAt (fun t=>normSq (u t b)) (2*(conj (u x b)*v b).re) x := by
    have r : HasDerivAt (fun t=>(u t b).re) (v b).re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (D b)
    have i : HasDerivAt (fun t=>(u t b).im) (v b).im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D b)
    convert (r.mul r).add (i.mul i) using 1
    · rfl
    · simp [Complex.mul_re];ring
  fin_cases q
  · exact reC.const_mul 2
  · exact imC.const_mul 2
  · convert (S false).sub (S true) using 1
    · rfl
    · simp [dbloch];ring

def phaseV (ω : ℝ) (u : Spinor) : Spinor := fun b=>((ω:ℂ)*I)*u b

theorem phase_pair (ω : ℝ) (u v : Spinor) :
    inner ℝ (s5 (phaseV ω u)) (s5 v)=ω*(sip u v).im := by
  rw [s5_induced];simp [phaseV,sip,Fintype.sum_bool,Complex.mul_re,Complex.mul_im];ring

theorem phase_speed (ω : ℝ) (u : Spinor) :
    inner ℝ (s5 (phaseV ω u)) (s5 (phaseV ω u))=ω^2*mag u := by
  rw [s5_induced,sip_self];simp [mag,phaseV,map_mul,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring

theorem spin_noether (T ω : ℝ) (u : Spinor) (hu : mag u=1) :
    T*inner ℝ (s5 (phaseV 1 u)) (s5 (phaseV ω u))=T*ω := by
  rw [phase_pair]
  have H := hu
  simp [mag,Complex.normSq_apply] at H
  congr 1
  simp [phaseV,sip,Fintype.sum_bool,Complex.mul_re,Complex.mul_im]
  linear_combination ω*H

/-- The metric measures spatial extent with σ=2πx, hence d/dσ=(2π)⁻¹d/dx. -/
theorem initial_virasoro {ω et : ℝ} (u v : Spinor) (hu : mag u=1) (ωpos : ω≠0) :
    (inner ℝ (s5 (phaseV ω u)) (s5 v)=0 ∧
      et^2=inner ℝ (s5 (phaseV ω u)) (s5 (phaseV ω u))+
        inner ℝ (s5 v) (s5 v)/(2*π)^2) ↔
    ((sip u v).im=0 ∧ et^2=ω^2+(∑ q : Fin 3,(dbloch u v q)^2)/(16*π^2)) := by
  rw [phase_pair,phase_speed,s5_induced,sip_self,Complex.ofReal_re,hu,mul_one,mul_eq_zero]
  simp only [ωpos,false_or]
  constructor <;> rintro ⟨h,e⟩ <;> refine ⟨h,?_⟩ <;> rw [hopf_tangent,hu,h] at * <;>
    convert e using 1 <;> ring

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.dbloch_deriv
#print axioms AdS5CFT4.Perturbative.LongWave.initial_virasoro
