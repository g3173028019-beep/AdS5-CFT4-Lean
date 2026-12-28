import AdS5CFT4.Perturbative.CuspNormalSpectrum
import AdS5CFT4.Perturbative.CuspGSClifford
import AdS5CFT4.Perturbative.CuspLoopIntegral

/-! # The bosonic and fermionic Fourier determinants come from the physical channels

The normal coordinates are indexed by the interior normal, the two transverse
AdS boosts, and the five sphere tangent fields. Their mass form is exactly the
one selected by the real Nambu–Goto second variation and the single timelike
rotation. For the κ-fixed Majorana–Weyl sector use the Pfaffian half of the
Dirac determinant: −¼ log det(−D²). These Gaussian-measure and contour choices
are inputs; all multiplicities, D², both determinants, and their ratio follow. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Matrix Finset AdS4CFT3.HopfClifford
open scoped BigOperators
set_option linter.unusedSimpArgs false

abbrev Channels := Unit ⊕ (Fin 2 ⊕ Fin 5)
def field (d : Data) : Channels→ℝ :=Sum.elim (fun _=>d.f) (Sum.elim d.h d.w)
def m2 : Channels→ℝ :=Sum.elim (fun _=>4) (Sum.elim (fun _=>2) (fun _=>0))
def boson (p q : ℝ) : Matrix Channels Channels ℝ :=Matrix.diagonal (fun i=>p^2+q^2+m2 i)

theorem physical_boson (d : Data) :
    ∑ i : Channels, m2 i*(field d i)^2=positiveMass d ∧
    ∑ i : Channels, (field d i)^2=positiveKin d :=by
  simp [Fintype.sum_sum_type,field,m2,positiveMass,positiveKin,dot,Finset.mul_sum,←sq]
  constructor <;>ring

theorem boson_det (p q : ℝ) :
    (boson p q).det=(p^2+q^2+4)*(p^2+q^2+2)^2*(p^2+q^2)^5 :=by
  simp [boson,Matrix.det_diagonal,Fintype.prod_sum_type,m2];ring

def fermion (p q : ℝ) : EndSpin := -((GS.D p q 1).comp (GS.D p q 1))

theorem fermion_det (p q : ℝ) :
    LinearMap.det (fermion p q)=(↑(p^2+q^2+1:ℝ):ℂ)^16 :=by
  have E : fermion p q=((↑(p^2+q^2+1:ℝ):ℂ)) • (LinearMap.id : EndSpin) :=by
    ext v s
    simp [fermion,GS.dirac_square]
  simp [E,LinearMap.det_smul,GS.dim_block]

def traceLog (p q : ℝ) :=
  (1/2:ℝ)*log (boson p q).det-(1/4:ℝ)*log (LinearMap.det (fermion p q)).re

theorem symbol (p q : ℝ) (H : 0<p^2+q^2) : traceLog p q=logs (p^2+q^2)/2 :=by
  rw [traceLog,boson_det,fermion_det,←Complex.ofReal_pow,Complex.ofReal_re]
  let x:=p^2+q^2
  change (1/2:ℝ)*log ((x+4)*(x+2)^2*x^5)-(1/4:ℝ)*log ((x+1)^16)=logs x/2
  have X : 0<x:=H
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  unfold logs;push_cast;ring

theorem radial_symbol (p a : ℝ) (P : 0<p) : traceLog (p*cos a) (p*sin a)=logs (p^2)/2 :=by
  have e : (p*cos a)^2+(p*sin a)^2=p^2 :=by linear_combination p^2*(Real.sin_sq_add_cos_sq a)
  rw [symbol _ _ (by rw [e];positivity),e]

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.fermion_det
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.symbol
