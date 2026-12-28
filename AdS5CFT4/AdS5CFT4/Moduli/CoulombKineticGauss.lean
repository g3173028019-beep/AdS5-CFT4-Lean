import AdS5CFT4.Moduli.CoulombKineticGauge
/-! The original color Gauss commutator at the actual moving
commuting vacuum. For every root its inertia coefficient is the
same true squared six-vector separation as the W mass. Collisions
are NOT removed or divided by; their unbroken block is the kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset
open scoped Matrix BigOperators

def gauss {N:ℕ}(x v:Positions N)(K A:Color N):Color N:=
  ∑ I,bracket (diagonalScalars x I) (dTime x v K A I)
def residualAllowed {N:ℕ}(x:Positions N)(K A:Color N):Prop:=
  ∀ a b:Fin N,x a≠x b→(K-A) a b=0

theorem mass_ne_sep {N:ℕ}(x:Positions N){a b:Fin N}(h:x a≠x b):
    massSq (displacement x a b)≠0:=by
  apply massSq_ne_of_nonzero
  intro E
  apply h
  funext I
  exact sub_eq_zero.mp (congrFun E I)

theorem mass_zero_same {N:ℕ}(x:Positions N){a b:Fin N}(h:x a=x b):
    massSq (displacement x a b)=0:=by simp [massSq,displacement,h]

theorem diagonal_gauss_entry {N:ℕ}(x v:Positions N)(K A:Color N)(I:Fin 6)(a b:Fin N):
    bracket (diagonalScalars x I) (dTime x v K A I) a b=
      (-Complex.I)*(K-A) a b*(displacement x a b I:ℂ)^2:=by
  have E:bracket (diagonalScalars x I) (dTime x v K A I) a b=
      (displacement x a b I:ℂ)*dTime x v K A I a b:=by
    simp only [bracket,diagonalScalars,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      displacement,Complex.ofReal_sub]
    ring
  rw [E,entry_jet]
  by_cases h:a=b
  · subst b;simp [displacement]
  · rw [diagonalScalars,Matrix.diagonal_apply_ne _ h,zero_add];ring

theorem gauss_actual_entry {N:ℕ}(x v:Positions N)(K A:Color N)(a b:Fin N):
    gauss x v K A a b=(-Complex.I)*(K-A) a b*(massSq (displacement x a b):ℂ):=by
  simp only [gauss,Matrix.sum_apply,diagonal_gauss_entry,massSq,Complex.ofReal_sum,
    Complex.ofReal_pow,Finset.mul_sum]

theorem gauss_iff_residual {N:ℕ}(x v:Positions N)(K A:Color N):
    gauss x v K A=0 ↔ residualAllowed x K A:=by
  constructor
  · intro h a b sep
    have T:=congrArg (fun M:Color N=>M a b) h
    rw [gauss_actual_entry,Matrix.zero_apply] at T
    have hn:(massSq (displacement x a b):ℂ)≠0:=by exact_mod_cast mass_ne_sep x sep
    rcases mul_eq_zero.mp T with z|z
    · exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    · exact False.elim (hn z)
  · intro h
    ext a b
    rw [gauss_actual_entry,Matrix.zero_apply]
    by_cases sep:x a=x b
    · rw [mass_zero_same x sep,Complex.ofReal_zero,mul_zero]
    · rw [h a b sep,mul_zero,zero_mul]

theorem gauss_horizontal_iff {N:ℕ}(x v:Positions N)(K A:Color N):
    gauss x v K A=0 ↔ dTime x v K A=diagonalScalars v:=by
  rw [gauss_iff_residual]
  constructor
  · intro h
    ext I a b
    rw [entry_jet]
    by_cases sep:x a=x b
    · simp [displacement,sep]
    · rw [h a b sep,mul_zero,zero_mul,add_zero]
  · intro h a b sep
    obtain ⟨I,hi⟩:=Function.ne_iff.mp sep
    have T:=congrArg (fun V:Scalars N=>V I a b) h
    rw [entry_jet,add_eq_left] at T
    have hn:(displacement x a b I:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hi)
    rcases mul_eq_zero.mp T with z|z
    · exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    · exact False.elim (hn z)

theorem regular_residual_diagonal {N:ℕ}(x:Positions N)(regular:Function.Injective x)(K A:Color N):
    residualAllowed x K A ↔ ∀ a b:Fin N,a≠b→(K-A) a b=0:=by
  constructor
  · intro h a b sep;exact h a b (regular.ne sep)
  · intro h a b sep;exact h a b (fun E=>sep (congrArg x E))

#print axioms gauss_actual_entry
#print axioms gauss_iff_residual
#print axioms gauss_horizontal_iff
end AdS5CFT4.Moduli.CoulombKinetic
