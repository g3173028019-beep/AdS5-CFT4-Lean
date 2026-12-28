import AdS5CFT4.Perturbative.TorusGSOHadamard
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Original theta charge sums on the upper half-plane with absolute
convergence, literal quartic product and parity splitting. No theta
identity or modular field-theory relation is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex

def chargeSign (n:ℤ):ℂ:=if n%2=0 then 1 else -1

theorem chargeSign_add (a b:ℤ):chargeSign (a+b)=chargeSign a*chargeSign b:=by
  by_cases A:a%2=0 <;>by_cases B:b%2=0
  · have h:(a+b)%2=0:=by omega
    simp [chargeSign,A,B,h]
  · have h:(a+b)%2≠0:=by omega
    simp [chargeSign,A,B,h]
  · have h:(a+b)%2≠0:=by omega
    simp [chargeSign,A,B,h]
  · have h:(a+b)%2=0:=by omega
    simp [chargeSign,A,B,h]

theorem chargeSign_norm (n:ℤ):‖chargeSign n‖=1:=by
  unfold chargeSign
  split <;>simp

def one3 (τ:ℂ)(n:ℤ):ℂ:=cexp ((Real.pi:ℂ)*I*τ*(n:ℂ)^2)
def one4 (τ:ℂ)(n:ℤ):ℂ:=chargeSign n * one3 τ n
def one2 (τ:ℂ)(n:ℤ):ℂ:=cexp ((Real.pi:ℂ)*I*τ*((n:ℂ)+1/2)^2)

def theta3 (τ:ℂ):ℂ:=∑' n:ℤ,one3 τ n
def theta4 (τ:ℂ):ℂ:=∑' n:ℤ,one4 τ n
def theta2 (τ:ℂ):ℂ:=∑' n:ℤ,one2 τ n

theorem one3_mathlib (τ:ℂ)(n:ℤ):one3 τ n=jacobiTheta₂_term n 0 τ:=by
  unfold one3 jacobiTheta₂_term
  congr 1
  ring

theorem one2_mathlib (τ:ℂ)(n:ℤ):
    one2 τ n=cexp ((Real.pi:ℂ)*I*τ/4)*jacobiTheta₂_term n (τ/2) τ:=by
  unfold one2 jacobiTheta₂_term
  rw [←Complex.exp_add]
  congr 1
  ring

theorem one3_abs {τ:ℂ}(h:0<τ.im):Summable (fun n:ℤ=>‖one3 τ n‖):=by
  simp_rw [one3_mathlib]
  exact summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff 0 τ).mpr h)

theorem one4_abs {τ:ℂ}(h:0<τ.im):Summable (fun n:ℤ=>‖one4 τ n‖):=by
  simp_rw [one4,norm_mul,chargeSign_norm,one_mul]
  exact one3_abs h

theorem one2_abs {τ:ℂ}(h:0<τ.im):Summable (fun n:ℤ=>‖one2 τ n‖):=by
  simp_rw [one2_mathlib,norm_mul]
  exact (summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff (τ/2) τ).mpr h)).mul_left _

def fourWeight (f:ℤ→ℂ)(z:Z4):ℂ:=
  (f z.1.1*f z.1.2)*(f z.2.1*f z.2.2)

theorem four_abs {f:ℤ→ℂ}(hf:Summable (fun n:ℤ=>‖f n‖)):
    Summable (fun z:Z4=>‖fourWeight f z‖):=by
  let g : ℤ×ℤ → ℂ := fun z => f z.1*f z.2
  have hp : Summable (fun z:ℤ×ℤ => ‖g z‖) :=
    Summable.mul_norm (f:=f) (g:=f) hf hf
  exact Summable.mul_norm (f:=g) (g:=g) hp hp

theorem theta_quartic {f:ℤ→ℂ}(hf:Summable fun n=>‖f n‖):
    (∑' n,f n)^4=∑' z,fourWeight f z:=by
  rw [show (∑' n,f n)^4=((∑' n,f n)*(∑' n,f n))*((∑' n,f n)*(∑' n,f n)) by ring]
  rw [tsum_mul_tsum_of_summable_norm hf hf]
  exact tsum_mul_tsum_of_summable_norm (hf.mul_norm hf) (hf.mul_norm hf)

def weightInteger (τ:ℂ)(z:Z4):ℂ:=cexp ((Real.pi:ℂ)*I*τ*(energyInteger z:ℂ))
def weightSigned (τ:ℂ)(z:Z4):ℂ:=chargeSign (sum4 z)*weightInteger τ z
def weightHalf (τ:ℂ)(z:Z4):ℂ:=cexp ((Real.pi:ℂ)*I*τ*(energyHalf4 z:ℂ)/4)

theorem four3_eq (τ:ℂ)(z:Z4):fourWeight (one3 τ) z=weightInteger τ z:=by
  unfold fourWeight one3 weightInteger energyInteger
  simp only [←Complex.exp_add,Int.cast_add,Int.cast_pow]
  congr 1
  ring

theorem four4_eq (τ:ℂ)(z:Z4):fourWeight (one4 τ) z=weightSigned τ z:=by
  unfold weightSigned sum4
  rw [←four3_eq]
  simp only [fourWeight,one4,chargeSign_add]
  ring

theorem four2_eq (τ:ℂ)(z:Z4):fourWeight (one2 τ) z=weightHalf τ z:=by
  unfold fourWeight one2 weightHalf energyHalf4
  simp only [←Complex.exp_add,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
  congr 1
  ring

theorem weightInteger_abs {τ:ℂ}(h:0<τ.im):Summable (fun z=>‖weightInteger τ z‖):=by
  simp_rw [←four3_eq]
  exact four_abs (one3_abs h)

theorem weightSigned_abs {τ:ℂ}(h:0<τ.im):Summable (fun z=>‖weightSigned τ z‖):=by
  simp_rw [←four4_eq]
  exact four_abs (one4_abs h)

theorem weightHalf_abs {τ:ℂ}(h:0<τ.im):Summable (fun z=>‖weightHalf τ z‖):=by
  simp_rw [←four2_eq]
  exact four_abs (one2_abs h)

theorem theta3_quartic {τ:ℂ}(h:0<τ.im):theta3 τ^4=∑' z,weightInteger τ z:=by
  unfold theta3
  rw [theta_quartic (one3_abs h)]
  simp_rw [four3_eq]

theorem theta4_quartic {τ:ℂ}(h:0<τ.im):theta4 τ^4=∑' z,weightSigned τ z:=by
  unfold theta4
  rw [theta_quartic (one4_abs h)]
  simp_rw [four4_eq]

theorem theta2_quartic {τ:ℂ}(h:0<τ.im):theta2 τ^4=∑' z,weightHalf τ z:=by
  unfold theta2
  rw [theta_quartic (one2_abs h)]
  simp_rw [four2_eq]

#print axioms theta3_quartic
#print axioms theta4_quartic
#print axioms theta2_quartic
#print axioms weightHalf_abs
end AdS5CFT4.Perturbative.GSO
