import AdS5CFT4.SUSY.HooftLineColor
import AdS5CFT4.SUSY.HooftLineFlatMetric
/-! Coupled monopole gauge-field and active Higgs Hessian.
Primary Kristjansen--Zarembo arXiv:2305.03649 Eq.(4.45)--(4.48),(4.61).
Use background Feynman gauge, Hermitian D=∂−i ad A,
Higgs fluctuation K=−δΦ (reflection of reduced H coordinate).
Then the original curvature mixing is +2i ad F_IJ and
the scalar row is −i p rhat·A/r^2, vector row
+i p rhat K/r^2 −i p rhat×A/r^2. Actual color brackets and
BPS radial derivative below, not a postulated finite Hessian.
The background-gauge kinetic prescription is physical input;
no nonperturbative BRST/dressed spectrum asserted. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HooftLine
open AdS5CFT4.Gauge
variable {N:ℕ}
abbrev HardSlot:=Unit⊕Fin 3
def crossMat(n:Fin 3→ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
 !![0,-n 2,n 1;n 2,0,-n 0;-n 1,n 0,0]
def hardF(b:Fin N→ℤ)(r:ℝ)(n:Fin 3→ℝ):HardSlot→HardSlot→CMat N
 | .inl _,.inl _=>0
 | .inl _,.inr j=>((-(n j)/(2*r^2):ℝ):ℂ) • B b
 | .inr i,.inl _=>((n i/(2*r^2):ℝ):ℂ) • B b
 | .inr i,.inr j=>((-crossMat n i j/(2*r^2):ℝ):ℂ) • B b
def rootK(n:Fin 3→ℝ)(k:ℂ)(A:Fin 3→ℂ):HardSlot→ℂ
 | .inl _=> -Complex.I*∑j:Fin 3,(n j:ℂ)*A j
 | .inr i=>Complex.I*(n i:ℂ)*k-Complex.I*∑j:Fin 3,(crossMat n i j:ℂ)*A j
def trueMix(b:Fin N→ℤ)(r:ℝ)(n:Fin 3→ℝ)(A:HardSlot→CMat N)(i:HardSlot):CMat N:=
 (2*Complex.I:ℂ) • ∑j:HardSlot,bracket (hardF b r n i j) (A j)
set_option backward.isDefEq.respectTransparency false in
theorem source_root_mix(b:Fin N→ℤ){r:ℝ}(hr:0<r)(n:Fin 3→ℝ)
 (A:HardSlot→CMat N)(i:HardSlot)(a c:Fin N):
 trueMix b r n A i a c=((p b a c:ℂ)/(r:ℂ)^2)*rootK n
  (A (.inl ()) a c) (fun j=>A (.inr j) a c) i:=by
 have hz:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
 unfold trueMix
 simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Fintype.sum_sum_type,Fintype.sum_unique,Matrix.add_apply,Matrix.sum_apply]
 cases i with
 | inl i=>
   cases i
   simp only [hardF,rootK,show ∀ X:CMat N,bracket 0 X=0 by intro X;simp [bracket],zero_add,Matrix.zero_apply]
   simp_rw [comm_smul_left,Matrix.smul_apply,smul_eq_mul,actual_root]
   push_cast
   simp only [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro j _
   field_simp [hz] <;>ring
 | inr i=>
   simp only [hardF,rootK]
   simp_rw [comm_smul_left,Matrix.smul_apply,smul_eq_mul,actual_root]
   push_cast
   simp only [mul_add,mul_sub,Finset.mul_sum]
   rw [sub_eq_add_neg,←Finset.sum_neg_distrib]
   apply congrArg₂ (·+·)
   · field_simp [hz] <;>ring
   · apply Finset.sum_congr rfl;intro j _
     field_simp [hz] <;>ring
theorem actual_Hrow_gradient(p:ℤ){r:ℝ}(hr:0<r)(n:Fin 3→ℝ)(i:Fin 3):
 deriv (scalarEigen p) r*n i=-(p:ℝ)*n i/(2*r^2):=by
 rw [(actual_radial_derivative p hr.ne').deriv]
 ring
theorem actual_ghost_mass(b:Fin N→ℤ)(r:ℝ)(X:CMat N)(i j:Fin N):
 -(((Complex.I:ℂ) • bracket (Phi b r) ((Complex.I:ℂ) • bracket (Phi b r) X)) i j)=
 ((p b i j:ℂ)^2/(4*(r:ℂ)^2))*X i j:=by
 rw [Matrix.smul_apply,smul_eq_mul,phi_root,Matrix.smul_apply,smul_eq_mul,phi_root]
 by_cases h:r=0
 · simp [h]
 · have E:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h
   field_simp [E]
   ring_nf
   rw [Complex.I_sq]
   ring
#print axioms source_root_mix
#print axioms actual_Hrow_gradient
#print axioms actual_ghost_mass
end AdS5CFT4.SUSY.HooftLine
