import Mathlib.Tactic

/-! # Killing reduction of the Einstein vector equation

In coordinates adapted to K=∂ᵧ the y derivatives vanish. The torsion-free
connection gives (dK)ᵃᵇ=−2 gᵇʲ Γᵃⱼᵧ. Expanding the density divergence
and using inverse metric compatibility gives the *actual mixed Ricci
contraction*, not an equation of motion assumed for KK vector fields.
This finite-dimensional identity is valid in every metric signature. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorKomar
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
abbrev Metric (ι : Type*) := ι→ι→ℝ
abbrev Conn (ι : Type*) := ι→ι→ι→ℝ

def mixed (g : Metric ι) (C : Conn ι) (y b a : ι) := ∑ j, g b j*C a j y
def dInv (g : Metric ι) (C : Conn ι) (a b j : ι) :=
  -(∑ k, C b a k*g k j)-(∑ k, C j a k*g b k)
def tr (C : Conn ι) (a : ι) := ∑ k,C k k a
/-- In adapted coordinates the ∂ᵧΓ trace is zero; D a a j y=∂ₐΓᵃⱼᵧ. -/
def row (C : Conn ι) (D : ι→Conn ι) (y a j : ι) :=
  D a a j y+tr C a*C a j y-(∑k,C k a j*C a k y)
def ricci (C : Conn ι) (D : ι→Conn ι) (y j : ι) := ∑a,row C D y a j
/-- Coordinate divergence divided by √|g|, with ∂ₐ√|g|/√|g|=Γᵏₖₐ. -/
def divergence (g : Metric ι) (C : Conn ι) (D : ι→Conn ι) (y b : ι) :=
  -2*∑ a,∑ j, ((dInv g C a b j+tr C a*g b j)*C a j y + g b j*D a a j y)

private theorem dgprod (g : Metric ι) (C : Conn ι) (y a b : ι) :
    (∑j,dInv g C a b j*C a j y) =
    -(∑ k,C b a k*mixed g C y k a) - ∑j,g b j*∑k,C k a j*C a k y := by
  unfold dInv mixed
  calc
    _= -(∑j,∑k,C b a k*g k j*C a j y) - ∑j,∑k,C j a k*g b k*C a j y := by
      simp_rw [sub_mul,neg_mul,Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    _ = -(∑k,∑j,C b a k*g k j*C a j y) - ∑k,∑j,C j a k*g b k*C a j y := by
      rw [Finset.sum_comm (f:=fun j k=>C b a k*g k j*C a j y),
        Finset.sum_comm (f:=fun j k=>C j a k*g b k*C a j y)]
    _ = _ := by simp_rw [Finset.mul_sum]; simp only [mul_left_comm, mul_assoc, mul_comm]

private theorem skew_trace (A B : Metric ι) (sym : ∀a k,A a k=A k a)
    (sk : ∀a k,B k a= -B a k) : (∑ a,∑ k,A a k*B k a)=0 := by
  have h : (∑ a,∑ k,A a k*B k a)= -(∑ a,∑ k,A a k*B k a) := by
    calc
      _ = ∑k,∑a,A a k*B k a := Finset.sum_comm
      _ = ∑k,∑a,-(A k a*B a k) := by
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro a ha; rw [sym a k,sk a k]; ring
      _ = _ := by simp
  linarith

/-- The hypothesis is just antisymmetry of the raised exterior derivative
of K, not an Einstein or Maxwell equation. -/
theorem killing_divergence (g : Metric ι) (C : Conn ι) (D : ι→Conn ι) (y b : ι)
    (torsion : ∀i j k,C i j k=C i k j)
    (twoform : ∀a k,mixed g C y k a= -mixed g C y a k) :
    divergence g C D y b = -2*∑j,g b j*ricci C D y j := by
  have h (a : ι) : (∑j,((dInv g C a b j+tr C a*g b j)*C a j y+g b j*D a a j y))=
      (∑j,g b j*row C D y a j)-(∑k,C b a k*mixed g C y k a) := by
    simp only [add_mul,Finset.sum_add_distrib,dgprod,row,mul_sub,mul_add,Finset.sum_sub_distrib]
    simp only [mul_left_comm,mul_assoc,mul_comm]; ring
  rw [divergence]
  simp_rw [h,Finset.sum_sub_distrib,skew_trace (fun a k=>C b a k) (mixed g C y) (torsion b) twoform,sub_zero,
    ricci,Finset.mul_sum]
  exact Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun a j=> -2*(g b j*row C D y a j))

/-- The Einstein cosmological constant term has no horizontal raised/lowered
mixed component for b ≠ y, so the source-free vector equation follows. -/
theorem vacuum_vector_equation [DecidableEq ι] (g : Metric ι) (C : Conn ι) (D : ι→Conn ι) (y b : ι) (Λ : ℝ)
    (hb : b≠y) (torsion : ∀i j k,C i j k=C i k j)
    (twoform : ∀a k,mixed g C y k a= -mixed g C y a k)
    (einstein : ∑j,g b j*ricci C D y j=if b=y then Λ else 0) : divergence g C D y b=0 := by
  classical
  simp [killing_divergence g C D y b torsion twoform,einstein,hb]

#print axioms killing_divergence
#print axioms vacuum_vector_equation
end AdS5CFT4.Gauge.VectorKomar
