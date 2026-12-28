import AdS5CFT4.Localization.SphereComplexMoment
import AdS5CFT4.Localization.SphereColorProduct
/-! # Exact finite-colour mixed local quadratic and Wilson quadratic traces
The local complex variables Y have actual vanishing YY by normal
ordering, while XY is imaginary. For a genuine positive product
of D adjoint-colour real Gaussian pairs, integrate the original
fourth product, including the distinct-colour terms, and restore
the standard fundamental trace normalization. Unlike the two
Wilson calculation, the local quadratic has zero expectation and
the two-rung correlator is negative with the chosen i*F convention.
-/
open Complex MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereComplexColor
open SphereComplexGaussian
open SphereGaussianPair (P μ mono mono_i mono_int m0 m1 m2 m3 m4)
open SphereGaussianColor (State measure independent independent_i coord_i coord_integral)

def cm(i j:ℕ)(p:P):ℂ:=(mono i j p:ℂ)
theorem cm_i(i j:ℕ):Integrable (cm i j) μ:=(mono_i i j).ofReal
theorem cm_int(i j:ℕ):(∫p,cm i j p ∂μ)=Complex.ofReal (∫u:ℝ,(u^i:ℝ) ∂stdGaussian)*Complex.ofReal (∫u:ℝ,(u^j:ℝ) ∂stdGaussian):=by
  unfold cm
  rw [integral_complex_ofReal,mono_int]
  push_cast
  rfl

theorem X_sq_eq(a:ℝ)(p:P):(X a p)^2=(a:ℂ)^2*cm 2 0 p:=by
  unfold X cm mono
  push_cast
  ring

theorem XY_sq_eq(a b:ℝ)(p:P):(X a p)^2*(Y b p)^2=
    ((a*b:ℝ):ℂ)^2*(-cm 4 0 p+cm 2 2 p+2*Complex.I*cm 3 1 p):=by
  unfold X Y cm mono
  push_cast
  simp only [pow_zero,mul_one]
  linear_combination (a:ℂ)^2*(b:ℂ)^2*(p.1:ℂ)^4*Complex.I_sq

theorem X_sq_i(a:ℝ):Integrable (fun p:P ↦(X a p)^2) μ:=by
  simp_rw [X_sq_eq]
  exact (cm_i 2 0).const_mul _

theorem Y_sq_i(b:ℝ):Integrable (fun p:P ↦(Y b p)^2) μ:=by
  simpa using SphereComplexMoment.actual_integrable 0 b 0 2

theorem Y_sq_zero(b:ℝ):(∫p:P,(Y b p)^2 ∂μ)=0:=
  SphereComplexMoment.no_self_contractions 0 b (by norm_num)

theorem XY_sq_i(a b:ℝ):Integrable (fun p:P ↦(X a p)^2*(Y b p)^2) μ:=by
  simp_rw [XY_sq_eq]
  exact ((((cm_i 4 0).neg.add (cm_i 2 2)).add ((cm_i 3 1).const_mul _))).const_mul _

theorem XY_sq(a b:ℝ):(∫p:P,(X a p)^2*(Y b p)^2 ∂μ)= -2*((a*b:ℝ):ℂ)^2:=by
  simp_rw [XY_sq_eq]
  have I:Integrable (fun p:P ↦-cm 4 0 p) μ:=(cm_i 4 0).neg
  have J:Integrable (fun p:P ↦-cm 4 0 p+cm 2 2 p) μ:=I.add (cm_i 2 2)
  have K:Integrable (fun p:P ↦2*Complex.I*cm 3 1 p) μ:=(cm_i 3 1).const_mul _
  rw [integral_const_mul,integral_add J K,integral_add I (cm_i 2 2),integral_neg,integral_const_mul]
  simp only [cm_int,m0,m1,m2,m3,m4,ofReal_zero,ofReal_one,mul_zero,mul_one,add_zero]
  norm_num
  ring

theorem colour_pair {D:ℕ}(i j:Fin D)(a b:ℝ):
    (∫p:State D,(X a (p i))^2*(Y b (p j))^2 ∂measure D)=
      if i=j then -2*((a*b:ℝ):ℂ)^2 else 0:=by
  by_cases H:i=j
  · subst j
    rw [coord_integral i (fun p ↦(X a p)^2*(Y b p)^2) (XY_sq_i a b),XY_sq]
    simp
  · rw [independent H (X_sq_i a) (Y_sq_i b),Y_sq_zero,mul_zero,if_neg H]

theorem colour_pair_i {D:ℕ}(i j:Fin D)(a b:ℝ):
    Integrable (fun p:State D ↦(X a (p i))^2*(Y b (p j))^2) (measure D):=by
  by_cases H:i=j
  · subst j
    exact coord_i i _ (XY_sq_i a b)
  · exact independent_i (L:=ℂ) (D:=D) (i:=i) (j:=j) (f:=fun p:P ↦(X a p)^2) (g:=fun p:P ↦(Y b p)^2) H (X_sq_i a) (Y_sq_i b)

def qX {D:ℕ}(a:ℝ)(p:State D):ℂ:=∑i,(X a (p i))^2
def qY {D:ℕ}(b:ℝ)(p:State D):ℂ:=∑i,(Y b (p i))^2

theorem local_zero(D:ℕ)(b:ℝ):(∫p:State D,qY b p ∂measure D)=0:=by
  unfold qY
  rw [integral_finsetSum _ (fun i _ ↦coord_i i _ (Y_sq_i b))]
  simp_rw [coord_integral _ (fun p ↦(Y b p)^2) (Y_sq_i b),Y_sq_zero]
  simp

theorem colour_exact(D:ℕ)(a b:ℝ):
    (∫p:State D,qX a p*qY b p ∂measure D)= -2*(D:ℂ)*((a*b:ℝ):ℂ)^2:=by
  unfold qX qY
  simp_rw [sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦colour_pair_i i j a b))]
  simp only [integral_finsetSum _ (fun j _ ↦colour_pair_i _ j a b)]
  simp_rw [colour_pair,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def wilson2(N:ℕ)(a:ℝ)(p:State (N^2-1)):ℂ:=qX a p/(4*(N:ℂ))
def local2(N:ℕ)(b:ℝ)(p:State (N^2-1)):ℂ:=qY b p/2
def leading(N:ℕ)(a b:ℝ):ℂ:=∫p,wilson2 N a p*local2 N b p ∂measure (N^2-1)

theorem leading_colour {N:ℕ}(N0:0<N)(a b:ℝ):
    leading N a b= -(((N:ℂ)^2-1)/(4*(N:ℂ)))*((a*b:ℝ):ℂ)^2:=by
  unfold leading wilson2 local2
  simp_rw [div_mul_div_comm,integral_div]
  rw [colour_exact]
  have H:((N^2-1:ℕ):ℂ)=(N:ℂ)^2-1:=by
    rw [Nat.cast_sub (by have :=pow_pos N0 2;omega : 1≤N^2)]
    push_cast
    rfl
  rw [H]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast N0.ne'] <;>ring

#print axioms XY_sq
#print axioms local_zero
#print axioms leading_colour
end AdS5CFT4.Localization.SphereComplexColor
