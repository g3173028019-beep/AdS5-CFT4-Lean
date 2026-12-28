import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
/-! # Timelike N=4 three-species Mellin projection
Reconstruction of the original degree-resolved splitting moment. The
tree collinear superamplitude has two branches: assign each occupied
R-index to either daughter with weights x,1−x, or assign its complementary
holes (conjugate branch). State probabilities are squared and then summed,
not amplitudes added across distinct outgoing R labels. The common
colour/phase prefactor a/2 is external here and is not the spacelike UV
spin-chain kernel. The virtual subtraction is fixed by inclusive energy. -/
open Real Finset Matrix
noncomputable section
namespace AdS5CFT4.SUSY.Timelike
/-- Squared weights in an individual branch, after fixing the subset size. -/
def branch(k r:ℕ)(x:ℝ):=if r≤k then (k.choose r:ℝ)*x^r*(1-x)^(k-r) else 0
theorem occupied(I:Finset (Fin 4))(r:ℕ)(x:ℝ):
    (∑S∈I.powersetCard r,x^S.card*(1-x)^(I.card-S.card))=branch I.card r x:=by
  classical
  by_cases H:r≤I.card
  · rw [branch,if_pos H]
    have E:∀S∈I.powersetCard r,x^S.card*(1-x)^(I.card-S.card)=x^r*(1-x)^(I.card-r):=by
      intro S h;rw [(Finset.mem_powersetCard.mp h).2]
    rw [Finset.sum_congr rfl E,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]
    ring
  · have E:I.powersetCard r=∅:=Finset.card_eq_zero.mp (by rw [Finset.card_powersetCard];exact Nat.choose_eq_zero_of_lt (lt_of_not_ge H))
    simp [E,branch,H]
def pair(k r:Fin 5)(x:ℝ):=branch k r x+branch (4-k) (4-r) x
def channel(k:Fin 3)(c:Fin 3)(x:ℝ):ℝ:=
  match c with
  | 0=>pair (Fin.castLE (by decide) k) 0 x+pair (Fin.castLE (by decide) k) 4 x
  | 1=>pair (Fin.castLE (by decide) k) 1 x+pair (Fin.castLE (by decide) k) 3 x
  | _=>pair (Fin.castLE (by decide) k) 2 x
def realKernel(k c:Fin 3)(x:ℝ):ℝ:=
  !![2-4*x+6*x^2-4*x^3+2*x^4,4*x-12*x^2+16*x^3-8*x^4,6*x^2-12*x^3+6*x^4;
     2-4*x+3*x^2-x^3,4*x-6*x^2+4*x^3,3*x^2-3*x^3;
     2-4*x+2*x^2,4*x-4*x^2,2*x^2] k c
theorem all_channels(k c:Fin 3)(x:ℝ):channel k c x=realKernel k c x:=by
  fin_cases k <;>fin_cases c <;>norm_num [channel,pair,branch,realKernel,Nat.choose] <;>ring
theorem inclusive(k:Fin 3)(x:ℝ):∑c,channel k c x=2:=by
  simp_rw [all_channels];fin_cases k <;>simp [Fin.sum_univ_three,realKernel] <;>ring
def virtual(k c:Fin 3):ℝ:=if k=c then 2 else 0
/-- Numerator divided by 1−x after the energy-moment subtraction at J=3. -/
def regular(k c:Fin 3)(x:ℝ):ℝ:=
  !![-2-4*x^2+2*x^3-2*x^4,4*x^2-8*x^3+8*x^4,6*x^3-6*x^4;
     2*x-2*x^2+x^3,-2-2*x+2*x^2-4*x^3,3*x^3;
     2*x-2*x^2,4*x^2,-2-2*x-2*x^2] k c
theorem cancellation(k c:Fin 3)(x:ℝ):(1-x)*regular k c x=x*channel k c x-virtual k c:=by
  rw [all_channels];fin_cases k <;>fin_cases c <;>norm_num [regular,realKernel,virtual] <;>ring
theorem moment_integrand(k c:Fin 3){x:ℝ}(h:0<x)(h1:x<1):
    (x^2*channel k c x-x*virtual k c)/(x*(1-x))=regular k c x:=by
  rw [div_eq_iff (mul_ne_zero h.ne' (sub_pos.mpr h1).ne')]
  linear_combination -x*cancellation k c x
def m3 : Matrix (Fin 3) (Fin 3) ℝ:=
 !![-97/30,14/15,3/10;7/12,-10/3,3/4;1/3,4/3,-11/3]
def polyCoeff(k c:Fin 3):Fin 5→ℝ:=
  !![![-2,0,-4,2,-2],![0,0,4,-8,8],![0,0,0,6,-6];
     ![0,2,-2,1,0],![-2,-2,2,-4,0],![0,0,0,3,0];
     ![0,2,-2,0,0],![0,0,4,0,0],![-2,-2,-2,0,0]] k c
theorem reg_poly(k c:Fin 3)(x:ℝ):regular k c x=∑j:Fin 5,polyCoeff k c j*x^j.val:=by
  fin_cases k <;>fin_cases c <;>norm_num [regular,polyCoeff,Fin.sum_univ_succ] <;>ring
theorem moments(k c:Fin 3):(∫x in (0:ℝ)..1,regular k c x)=m3 k c:=by
  simp_rw [reg_poly]
  rw [intervalIntegral.integral_finsetSum (fun i _↦(by fun_prop : Continuous (fun x:ℝ↦polyCoeff k c i*x^i.val)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,integral_pow]
  fin_cases k <;>fin_cases c <;>norm_num [polyCoeff,m3,Fin.sum_univ_succ]

theorem spectrum(s:ℝ):Matrix.det (m3-s • (1:Matrix (Fin 3) (Fin 3) ℝ))=
    (-2-s)*(-11/3-s)*(-137/30-s):=by
  rw [Matrix.det_fin_three];norm_num [m3,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply];ring
theorem energy_row(k:Fin 3):∑c,m3 k c= -2:=by
  fin_cases k <;>norm_num [m3,Fin.sum_univ_three]
#print axioms occupied
#print axioms all_channels
#print axioms moments
#print axioms spectrum
end AdS5CFT4.SUSY.Timelike
