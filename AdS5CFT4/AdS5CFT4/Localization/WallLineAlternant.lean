import Mathlib
/-! Round massless T[SU(N)] wall minuscule line intertwiner.
The analytically continued determinant is the actual alternating
Fourier numerator, not a prescribed eigenfunction. An imaginary
shift by i times the trace-free antisymmetric-representation
weight gives the physical reverse-oriented Wilson character.
All actual finite weight choices are permuted bijectively.
Source arXiv:1401.3379 Eq.(4.14–15),(5.15–17), N=4 m=0.
The physical localization prescription for these operators is external. -/
noncomputable section
open Real Finset Matrix
open scoped Classical
namespace AdS5CFT4.Localization.WallLine

abbrev V(n:ℕ):=Fin n→ℂ
def freq:ℂ:=(2*Real.pi:ℂ)*Complex.I
def phaseTerm{n:ℕ}(a b:V n)(p:Equiv.Perm (Fin n)):ℂ:=
  Complex.exp (freq*(∑i,a (p i)*b i))
def altKernel{n:ℕ}(a b:V n):ℂ:=
  ∑p:Equiv.Perm (Fin n),((p.sign:ℤ):ℂ)*phaseTerm a b p
def actualMatrix{n:ℕ}(a b:V n):Matrix (Fin n) (Fin n) ℂ:=
  fun i j↦Complex.exp (freq*(a i*b j))
theorem actual_det{n:ℕ}(a b:V n):altKernel a b=(actualMatrix a b).det:=by
  rw [Matrix.det_apply']
  unfold altKernel phaseTerm
  apply sum_congr rfl
  intro p _
  congr 1
  unfold actualMatrix
  rw [←Complex.exp_sum,mul_sum]

def weight{n:ℕ}(S:Finset (Fin n))(i:Fin n):ℂ:=
  (if i∈S then 1 else 0)-(S.card:ℂ)/n
def shifted{n:ℕ}(b:V n)(S:Finset (Fin n)):V n:=
  fun i↦b i+Complex.I*weight S i
theorem weight_sum{n:ℕ}(H:0<n)(S:Finset (Fin n)):∑i,weight S i=0:=by
  have N0:(n:ℂ)≠0:=by exact_mod_cast H.ne'
  unfold weight
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_filter]
  simp
  field_simp [N0]
  ring
theorem shift_trace{n:ℕ}(H:0<n)(b:V n)(S:Finset (Fin n)):
    ∑i,shifted b S i=∑i,b i:=by
  unfold shifted
  rw [sum_add_distrib,←mul_sum,weight_sum H,mul_zero,add_zero]
def W{n:ℕ}(k:ℕ)(a:V n):ℂ:=
  ∑S∈(univ:Finset (Fin n)).powersetCard k,Complex.exp (-(2*Real.pi:ℂ)*(∑i∈S,a i))

theorem dot_shift{n:ℕ}(a b:V n)(A:∑i,a i=0)(S:Finset (Fin n))(p:Equiv.Perm (Fin n)):
    (∑i,a (p i)*shifted b S i)=(∑i,a (p i)*b i)+Complex.I*(∑i∈S,a (p i)):=by
  have F(i:Fin n):a (p i)*shifted b S i=
      a (p i)*b i+Complex.I*(if i∈S then a (p i) else 0)-
        (Complex.I*((S.card:ℂ)/n))*a (p i):=by
    unfold shifted weight
    split_ifs <;>ring
  simp_rw [F,sum_sub_distrib,sum_add_distrib,←mul_sum,Equiv.sum_comp p,A,mul_zero,sub_zero]
  rw [←sum_filter]
  simp
lemma freq_i:freq*Complex.I=-(2*Real.pi:ℂ):=by
  unfold freq
  rw [mul_assoc,Complex.I_mul_I]
  ring
theorem phase_shift{n:ℕ}(a b:V n)(A:∑i,a i=0)(S:Finset (Fin n))(p:Equiv.Perm (Fin n)):
    phaseTerm a (shifted b S) p=phaseTerm a b p*Complex.exp (-(2*Real.pi:ℂ)*(∑i∈S,a (p i))):=by
  unfold phaseTerm
  rw [dot_shift a b A,mul_add,←mul_assoc,freq_i,Complex.exp_add]

theorem weight_reindex{n:ℕ}(k:ℕ)(a:V n)(p:Equiv.Perm (Fin n)):
    (∑S∈(univ:Finset (Fin n)).powersetCard k,Complex.exp (-(2*Real.pi:ℂ)*(∑i∈S,a (p i))))=W k a:=by
  unfold W
  have H:=powersetCard_map p.toEmbedding k (univ:Finset (Fin n))
  rw [univ_map_equiv_to_embedding] at H
  conv_rhs => rw [H,sum_map]
  apply sum_congr rfl
  intro S _
  congr 2
  change (∑i∈S,a (p i))=∑i∈S.map p.toEmbedding,a i
  rw [sum_map]
  rfl

theorem minuscule_intertwiner{n:ℕ}(a b:V n)(A:∑i,a i=0)(k:ℕ):
    (∑S∈(univ:Finset (Fin n)).powersetCard k,altKernel a (shifted b S))=W k a*altKernel a b:=by
  unfold altKernel
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p _
  simp_rw [phase_shift a b A]
  simp_rw [←mul_assoc,←mul_sum]
  rw [weight_reindex]
  ring
theorem actual_determinant_eigen{n:ℕ}(a b:V n)(A:∑i,a i=0)(k:ℕ):
    (∑S∈(univ:Finset (Fin n)).powersetCard k,(actualMatrix a (shifted b S)).det)=
      W k a*(actualMatrix a b).det:=by
  simp_rw [←actual_det]
  exact minuscule_intertwiner a b A k
#print axioms weight_sum
#print axioms actual_determinant_eigen
end AdS5CFT4.Localization.WallLine
