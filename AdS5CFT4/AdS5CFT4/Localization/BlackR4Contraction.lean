import AdS5CFT4.Localization.BlackStringCartan
/-! # The actual two distinct eight-index Weyl contractions in IIB
All indices are in an orthonormal Euclidean frame. Factorizations below
are just finite sums; the identity W=180X⁴ is not an action input. -/
open Finset
open scoped BigOperators
namespace AdS5CFT4.Localization.BlackR4Contraction
open BlackStringCartan
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
abbrev Tensor (ι R : Type*) := ι→ι→ι→ι→R

def A (C : Tensor ι R) (a b p q : ι) := ∑ m,∑ n,C a m n b*C p m n q
def B (C : Tensor ι R) (a b p q : ι) := ∑ m,∑ n,C a b m n*C p q m n
def first (C : Tensor ι R) := ∑ a,∑ b,∑ p,∑ q,A C a b p q * A C a p q b
def second (C : Tensor ι R) := ∑ a,∑ b,∑ p,∑ q,B C a b p q * A C a p q b
def twiceW (C : Tensor ι R) := 2*first C+second C

theorem leftA (w : ι→ι→R) (T : ι→ι→R) (a b : ι) :
    (∑ m,∑ n,diagonal w a m n b*T m n)=
      w a b*T b a-(if a=b then ∑ m,w a m*T m m else 0) := by
  simp [diagonal,ite_and,sub_mul,ite_mul,sum_sub_distrib,sum_ite_irrel]
theorem leftB (w : ι→ι→R) (T : ι→ι→R) (a b : ι) :
    (∑ m,∑ n,diagonal w a b m n*T m n)=w a b*(T a b-T b a) := by
  simp [diagonal,ite_and,sub_mul,ite_mul,sum_sub_distrib,sum_ite_irrel,mul_sub]

def redA (w : ι→ι→R) (a b p q : ι) :=
  w a b*diagonal w p b a q-(if a=b then ∑ m,w a m*diagonal w p m m q else 0)
def redB (w : ι→ι→R) (a b p q : ι) :=
  w a b*(diagonal w p q a b-diagonal w p q b a)
theorem actualA (w : ι→ι→R) (a b p q : ι) :
    A (diagonal w) a b p q=redA w a b p q := leftA w (fun m n ↦diagonal w p m n q) a b
theorem actualB (w : ι→ι→R) (a b p q : ι) :
    B (diagonal w) a b p q=redB w a b p q := leftB w (fun m n ↦diagonal w p q m n) a b

/-- Extension by zero along the product five-sphere. -/
def liftC (C : Tensor ι R) : Tensor (ι⊕Fin 5) R
  | .inl a,.inl b,.inl c,.inl d => C a b c d
  | _,_,_,_ => 0

theorem liftA (C : Tensor ι R) (a b p q : ι⊕Fin 5) :
    A (liftC C) a b p q=liftC (A C) a b p q := by
  cases a <;>cases b <;>cases p <;>cases q <;>simp [A,liftC,Fintype.sum_sum_type]
theorem liftB (C : Tensor ι R) (a b p q : ι⊕Fin 5) :
    B (liftC C) a b p q=liftC (B C) a b p q := by
  cases a <;>cases b <;>cases p <;>cases q <;>simp [B,liftC,Fintype.sum_sum_type]
theorem liftW (C : Tensor ι R) : twiceW (liftC C)=twiceW C := by
  unfold twiceW first second;simp_rw [liftA,liftB];simp [Fintype.sum_sum_type,liftC]

theorem scaleA (x : R) (C : Tensor ι R) (a b p q : ι) :
    A (fun i j k l ↦x*C i j k l) a b p q=x^2*A C a b p q := by
  unfold A;simp only [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem scaleB (x : R) (C : Tensor ι R) (a b p q : ι) :
    B (fun i j k l ↦x*C i j k l) a b p q=x^2*B C a b p q := by
  unfold B;simp only [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem scaleW (x : R) (C : Tensor ι R) :
    twiceW (fun i j k l ↦x*C i j k l)=x^4*twiceW C := by
  unfold twiceW first second;simp_rw [scaleA,scaleB]
  have all (f g : Tensor ι R) :
      (∑ a,∑ b,∑ p,∑ q,x^2*f a b p q*(x^2*g a p q b))=x^4*(∑ a,∑ b,∑ p,∑ q,f a b p q*g a p q b) := by
    simp only [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;ring
  rw [all,all];ring

#print axioms liftW
#print axioms scaleW
end AdS5CFT4.Localization.BlackR4Contraction
