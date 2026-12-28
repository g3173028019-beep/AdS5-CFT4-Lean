import AdS5CFT4.Perturbative.MagnonBoundThreshold
import AdS5CFT4.Perturbative.ThreeMagnonScattering

/-! # The actual localized wave and the ordered Bethe string

The exchange scalar is inherited from the genuine two-site contact of the
color chain. In doubled rapidity its zero/pole separation is 2i. The
suffix characters of the previously constructed ℓ²-relative state are
partial products of the ordered complex-root string; the cross-multiplied
suffix identity is regular even at the exceptional antipodal momentum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster.Bethe
open Complex
set_option linter.unusedSimpArgs false

def line (u : ℂ) (k : ℤ) :=u+(k:ℂ)*I
def marker (u : ℂ) :=line u 1/line u (-1)
def charQ (u : ℂ) (n : ℕ) :=line u (n+1)/line u (-((n:ℤ)+1))
def root (u : ℂ) (n j : ℕ) :=line u ((n:ℤ)-2*j)
def S (u v : ℂ) :=line (u-v) (-2)/line (u-v) 2

theorem contact_ab (u v : ℂ) (U : line u (-1)≠0) (V : line v (-1)≠0) :
    ThreeMagnon.D (marker u) (marker v)=2*I*line (u-v) 2/(line u (-1)*line v (-1)):=by
  unfold ThreeMagnon.D marker;field_simp [U,V];simp [line];ring

theorem contact_exchange (u v : ℂ) (U : line u (-1)≠0) (V : line v (-1)≠0) (D : line (u-v) 2≠0) :
    ThreeMagnon.scatter (marker u) (marker v)=S u v:=by
  rw [ThreeMagnon.scatter,contact_ab _ _ U V,contact_ab _ _ V U,S]
  have E : line (v-u) 2= -line (u-v) (-2):=by simp [line];ring
  rw [E];field_simp [U,V,D,Complex.I_ne_zero]

theorem suffix (u : ℂ) (n j : ℕ) (D : line u (-((n:ℤ)+1))≠0) :
    weight n (charQ u n) j = line u ((n:ℤ)+1-2*j)/line u (-((n:ℤ)+1)):=by
  unfold weight charQ;field_simp [D,nonzeroQ n];simp [line];ring

theorem suffix_root (u : ℂ) (n j : ℕ) (D : line u (-((n:ℤ)+1))≠0)
    (T : line (root u n j) (-1)≠0) :
    weight n (charQ u n) j=marker (root u n j)*weight n (charQ u n) (j+1):=by
  rw [suffix _ _ _ D,suffix _ _ _ D,marker]
  have E : line (root u n j) 1=line u ((n:ℤ)+1-2*j):=by simp [line,root];ring
  have F : line (root u n j) (-1)=line u ((n:ℤ)+1-2*(j+1:ℕ)):=by simp [line,root];ring
  rw [←E,←F];field_simp [T,D]

theorem contact_selection (u : ℂ) (n j : ℕ) : S (root u n j) (root u n (j+1))=0:=by
  have E : root u n j-root u n (j+1)=2*I:=by simp [root,line];ring
  rw [S,E];norm_num [line]

theorem real_center_momentum (u : ℝ) (n : ℕ) : normSq (charQ u n)=1 ∧ charQ u n≠1:=by
  have R : line (u:ℂ) (-((n:ℤ)+1))≠0:=by
    intro E;have T:=congrArg Complex.im E
    simp [line,Complex.mul_im] at T
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have T : normSq (line (u:ℂ) (n+1))=normSq (line (u:ℂ) (-((n:ℤ)+1))):=by
    simp only [line,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    push_cast;ring
  constructor
  · rw [charQ,map_div₀,T,div_self (mt Complex.normSq_eq_zero.mp R)]
  · intro E;have V:= (div_eq_iff R).mp E;have H:=congrArg Complex.im V
    simp [line,Complex.mul_im] at H
    linarith [Nat.cast_nonneg (α:=ℝ) n]

end AdS5CFT4.Perturbative.MagnonRep.Cluster.Bethe
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.Bethe.contact_exchange
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.Bethe.suffix_root
