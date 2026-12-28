import AdS5CFT4.Perturbative.HolomorphicTracelessWick
import Mathlib.Tactic.Ring

/-! True normal-ordered free Konishi bilinear connected norm.
All three chiral species and the exact projected SU(N) covariance
are retained. Square-sum of the covariance equals the physical
rank 3(N²−1); this is derived from the actual projection rather
than inserting an adjoint multiplicity by hand. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Perturbative HolomorphicFterm HolomorphicTraceless MvPolynomial Finset
open AdS5CFT4.Protected.Gaussian (inner)
open scoped BigOperators
abbrev Coord(N:ℕ):=HolomorphicFterm.Coord (Fin 3) (Fin N)
def delta(N:ℕ)(x y:Coord N):ℂ:=if x=y then 1 else 0
def centerFlag(N:ℕ)(x y:Coord N):ℂ:=if x.1=y.1∧x.2.1=x.2.2∧y.2.1=y.2.2 then 1 else 0
def diagFlag(N:ℕ)(x:Coord N):ℂ:=if x.2.1=x.2.2 then 1 else 0
lemma delta_sum(N:ℕ):∑x:Coord N,∑y:Coord N,delta N x y=3*(N:ℂ)^2:=by
  simp [delta,Fintype.card_prod];ring
lemma flag_symm(N:ℕ)(x y:Coord N):centerFlag N x y=centerFlag N y x:=by
  unfold centerFlag
  congr 1;apply propext;constructor <;>rintro ⟨h,h₁,h₂⟩ <;>exact ⟨h.symm,h₂,h₁⟩
lemma diag_sum(N:ℕ):∑x:Coord N,diagFlag N x=3*(N:ℂ):=by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have H(a:Fin 3)(i:Fin N):∑j:Fin N,diagFlag N (a,i,j)=1:=by simp [diagFlag]
  simp_rw [H];simp
lemma center_row(N:ℕ)(x:Coord N):∑y:Coord N,centerFlag N x y=(N:ℂ)*diagFlag N x:=by
  by_cases H:x.2.1=x.2.2
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have E(a:Fin 3)(i:Fin N):∑j:Fin N,centerFlag N x (a,i,j)=(if x.1=a then 1 else 0):=by
      by_cases J:x.1=a <;>simp [centerFlag,H,J]
    simp_rw [E]
    rw [sum_eq_single x.1]
    · simp [diagFlag,H]
    · intro a ha K;simp [Ne.symm K]
    · simp
  · simp [centerFlag,diagFlag,H]
lemma center_sum(N:ℕ):∑x:Coord N,∑y:Coord N,centerFlag N x y=3*(N:ℂ)^2:=by
  simp_rw [center_row,←mul_sum,diag_sum];ring
lemma diagonal_center_sum(N:ℕ):∑x:Coord N,∑y:Coord N,delta N x y*centerFlag N x y=3*(N:ℂ):=by
  have H(x:Coord N):∑y:Coord N,delta N x y*centerFlag N x y=diagFlag N x:=by
    rw [sum_eq_single x]
    · simp [delta,centerFlag,diagFlag]
    · intro y hy E;simp [delta,Ne.symm E]
    · simp
  simp_rw [H,diag_sum]
lemma actual_cov(N:ℕ)[Nonempty (Fin N)](x y:Coord N):
    inner (P (F:=Fin 3) (ι:=Fin N) (X x)) (P (X y))=
      delta N x y-c (Fin N)*centerFlag N x y:=by
  rw [actual_SU_covariance]
  unfold projCoef delta centerFlag
  have R:(y.1=x.1∧y.2.1=y.2.2∧x.2.1=x.2.2)↔(x.1=y.1∧x.2.1=x.2.2∧y.2.1=y.2.2):=by
    constructor <;> rintro ⟨h,h₁,h₂⟩ <;>exact ⟨h.symm,h₂,h₁⟩
  by_cases H:x=y <;>by_cases E:x.1=y.1∧x.2.1=x.2.2∧y.2.1=y.2.2 <;>simp [R,H,E,eq_comm (a:=y)]
lemma square_cov(N:ℕ)(x y:Coord N)(a:ℂ):
    (delta N x y-a*centerFlag N x y)^2=
      delta N x y-2*a*(delta N x y*centerFlag N x y)+a^2*centerFlag N x y:=by
  unfold delta centerFlag;split_ifs <;>ring
/-- Connected normal-ordered bilinear two-point in the documented
orthogonal complex Gaussian coordinates. No self-contraction. -/
def primaryGram(N:ℕ)[Nonempty (Fin N)]:ℂ:=
  ∑x:Coord N,∑y:Coord N,
    inner (P (F:=Fin 3) (ι:=Fin N) (X x)) (P (X y)) *
    inner (P (F:=Fin 3) (ι:=Fin N) (X y)) (P (X x))
theorem actual_primary_gram(N:ℕ)[Nonempty (Fin N)]:primaryGram N=3*((N:ℂ)^2-1):=by
  unfold primaryGram
  have H(x y:Coord N):(delta N x y-c (Fin N)*centerFlag N x y)*
      (delta N y x-c (Fin N)*centerFlag N y x)=
      (delta N x y-c (Fin N)*centerFlag N x y)^2:=by
    rw [flag_symm N y x,show delta N y x=delta N x y by simp [delta,eq_comm],pow_two]
  simp_rw [actual_cov,H,square_cov,sum_add_distrib,sum_sub_distrib,←mul_sum,delta_sum,diagonal_center_sum,center_sum]
  have E:(N:ℂ)≠0:=by
    have h:0<N:=by simpa using (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin N)))
    exact_mod_cast h.ne'
  simp [c,Fintype.card_fin]
  field_simp [E]
  ring
#print axioms actual_cov
#print axioms actual_primary_gram
end AdS5CFT4.Protected.KonishiN1
