import AdS5CFT4.Protected.FermionAdjointCubicColor
/-! The actual traceless SU(N) projection of the selected
fermionic matrix. Its central Grassmann generator anticommutes
rather than commutes with other entries. The cubic trace is
already center independent, despite the different U/SU rank. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset
open scoped Classical BigOperators

def center(N:ℕ):Fock N:=(N:ℂ)⁻¹ • Matrix.trace (mat N)
def central(N:ℕ):Matrix (Fin N) (Fin N) (Fock N):=Matrix.diagonal (fun _=>center N)
def centered(N:ℕ):Matrix (Fin N) (Fin N) (Fock N):=mat N-central N

lemma center_generator(N:ℕ):∃v:V (N*N),center N=ExteriorAlgebra.ι ℂ v:=by
 refine ⟨(N:ℂ)⁻¹ • ∑i:Fin N,basis (colorMode (i,i)),?_⟩
 unfold center
 simp [Matrix.trace,Matrix.diag,mat,gen,map_sum]

lemma center_square(N:ℕ):center N*center N=0:=by
 obtain ⟨v,h⟩:=center_generator N
 rw [h,ExteriorAlgebra.ι_sq_zero]
lemma center_pass {N:ℕ}(i j:Fin N):mat N i j*center N+center N*mat N i j=0:=by
 obtain ⟨v,h⟩:=center_generator N
 rw [h]
 exact ExteriorAlgebra.ι_add_mul_swap _ _

lemma matrix_center_pass(N:ℕ):mat N*central N+central N*mat N=0:=by
 ext i j
 simp only [central,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply]
 exact center_pass i j

lemma matrix_center_square(N:ℕ):central N*central N=0:=by
 unfold central
 rw [Matrix.diagonal_mul_diagonal]
 simp [center_square]

/-- The traceless projection really removes the U(1) component. -/
theorem traceless {N:ℕ}(hN:0<N):Matrix.trace (centered N)=0:=by
 rw [centered,Matrix.trace_sub]
 have C:Matrix.trace (central N)=Matrix.trace (mat N):=by
    unfold central center
    simp only [Matrix.trace_diagonal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    rw [mul_inv_cancel₀ (by exact_mod_cast hN.ne'),one_smul]
 rw [C,sub_self]

/-- Because both entries and the central field are genuinely odd,
their actual shifted matrix square is unchanged. -/
theorem centered_square(N:ℕ):centered N^2=mat N^2:=by
 unfold centered
 rw [pow_two,pow_two]
 calc _=mat N*mat N-(mat N*central N+central N*mat N)+central N*central N:=by rw [sub_mul,mul_sub,mul_sub];abel
      _=_:=by rw [matrix_center_pass,matrix_center_square,sub_zero,add_zero]

lemma center_cubic_term(N:ℕ):Matrix.trace (mat N^2*central N)=0:=by
 unfold central
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal]
 rw [←sum_mul]
 change traceWord N 2*center N=0
 have E:=all_even_traces N 0
 norm_num at E
 rw [E,zero_mul]

theorem true_center_independent_cubic(N:ℕ):Matrix.trace (centered N^3)=traceWord N 3:=by
 rw [show (3:ℕ)=2+1 by decide,pow_succ,centered_square,centered,mul_sub,Matrix.trace_sub,center_cubic_term,sub_zero]
 unfold traceWord
 exact congrArg Matrix.trace (pow_succ (mat N) 2).symm

/-- The original trace-bra readout is also the centered word norm
since the actual centered exterior vector is identical. -/
theorem true_centered_cubic_norm(N:ℕ):
 traceBra N (Matrix.trace (centered N^3))= (3*(N:ℂ)*((N:ℂ)^2-1)) • (1:Fock N):=by
 rw [true_center_independent_cubic,true_unit_entry_cubic_norm]

#print axioms traceless
#print axioms centered_square
#print axioms true_center_independent_cubic
#print axioms true_centered_cubic_norm
end AdS5CFT4.Protected.FermionTrace
