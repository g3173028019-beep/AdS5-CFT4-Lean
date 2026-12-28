import AdS5CFT4.Protected.SPOYoungProbeStability

/-! At rank equal to the charge the root probe has genuinely distinct
eigenvalues. Actual Schur alternants read zero for repeated residue
rows, and a literal determinant sign for a permutation of residues. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Matrix MvPolynomial Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (schur numerator sea bialternant)
open AdS5CFT4.Protected.SingleParticle (root root_primitive value eigen probeMatrix)
open AdS5CFT4.Moduli.LLM.Edge (field actual_state)
open scoped Classical ComplexConjugate

def residues {J:ℕ}(h:0<J)(u:Fin J→ℕ)(i:Fin J):Fin J:=
 ⟨u i%J,Nat.mod_lt _ h⟩

lemma exact_root_columns{J:ℕ}(hJ:0<J)(u:Fin J→ℕ)(i j:Fin J):
 eigen J J j^u i=eigen J J j^((residues hJ u i).val):=by
 simp only [eigen,j.isLt,if_true]
 exact pow_eq_pow_mod _ (by rw [←pow_mul,mul_comm,pow_mul,(root_primitive hJ).pow_eq_one,one_pow])

lemma eval_numerator{N:ℕ}(z:Fin N→ℂ)(u:Fin N→ℕ):
 eval z (numerator u)=det (Matrix.of fun i j=>z j^u i):=by
 unfold numerator
 rw [RingHom.map_det]
 congr 1
 ext i j
 simp

lemma evaluated_vacuum_nonzero{J:ℕ}(hJ:0<J):eval (eigen J J) (sea J)≠0:=by
 rw [sea,eval_numerator]
 change (vandermonde (eigen J J))ᵀ.det≠0
 rw [det_transpose,det_vandermonde_ne_zero_iff]
 intro i j H
 apply Fin.ext
 simp only [eigen,i.isLt,j.isLt,if_true] at H
 exact (root_primitive hJ).pow_inj i.isLt j.isLt H

theorem root_repeated_zero{J:ℕ}(hJ:0<J)(u:Fin J→ℕ)
 (h:¬Function.Injective (residues hJ u)):
 eval (eigen J J) (schur u)=0:=by
 simp only [Function.Injective] at h
 push_neg at h
 obtain ⟨i,j,e,ne⟩:=h
 have H:=congrArg (eval (eigen J J)) (bialternant u)
 rw [map_mul,eval_numerator] at H
 have Z:(det (Matrix.of fun i j:Fin J=>eigen J J j^u i))=0:=by
   apply det_zero_of_row_eq ne
   funext l
   change eigen J J l^u i=eigen J J l^u j
   rw [exact_root_columns hJ u i l,exact_root_columns hJ u j l,e]
 exact (mul_eq_zero.mp (H.trans Z)).resolve_left (evaluated_vacuum_nonzero hJ)

theorem root_injective_sign{J:ℕ}(hJ:0<J)(u:Fin J→ℕ)
 (h:Function.Injective (residues hJ u)):
 let p:=Equiv.ofBijective (residues hJ u) (Finite.injective_iff_bijective.mp h)
 eval (eigen J J) (schur u)=((Equiv.Perm.sign p:ℤˣ):ℤ):=by
 dsimp only
 let p:=Equiv.ofBijective (residues hJ u) (Finite.injective_iff_bijective.mp h)
 let A:Matrix (Fin J) (Fin J) ℂ:=Matrix.of fun i j=>eigen J J j^i.val
 have E:Matrix.of (fun i j:Fin J=>eigen J J j^u i)=A.submatrix p id:=by
  ext i j
  exact exact_root_columns hJ u i j
 have H:=congrArg (eval (eigen J J)) (bialternant u)
 rw [map_mul,eval_numerator,E,det_permute] at H
 have B:eval (eigen J J) (sea J)=A.det:=eval_numerator _ _
 rw [←B,mul_comm (↑↑(Equiv.Perm.sign p):ℂ)] at H
 exact mul_left_cancel₀ (evaluated_vacuum_nonzero hJ) H

theorem root_norm_sq{J:ℕ}(hJ:0<J)(m:GNO J):
 conj (value J J (field m))*value J J (field m)=
   if Function.Injective (residues hJ (fill m).val) then 1 else 0:=by
 simp only [value,probeMatrix,actual_state]
 split_ifs with h
 · rw [root_injective_sign hJ _ h]
   rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective (residues hJ (fill m).val) (Finite.injective_iff_bijective.mp h))) with E|E <;> simp [E]
 · rw [root_repeated_zero hJ _ h]
   simp

#print axioms root_repeated_zero
#print axioms root_injective_sign
#print axioms root_norm_sq
end AdS5CFT4.Protected.SPOExact
