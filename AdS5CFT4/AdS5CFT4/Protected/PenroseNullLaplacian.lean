import AdS5CFT4.Protected.PenroseNullCoordinate
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open MvPolynomial Finset
open scoped Classical
lemma d00(p:P):pderiv 0 (pderiv 0 (pull p))=pull (pderiv 0 (pderiv 0 p)+2*pderiv 0 (pderiv 1 p)+pderiv 1 (pderiv 1 p)):=by
 rw [d0,d0];simp only [map_add,map_mul,map_ofNat,pderiv_comm (1:A) 0];ring
lemma d11(p:P):pderiv 1 (pderiv 1 (pull p))=pull (-pderiv 0 (pderiv 0 p)+2*pderiv 0 (pderiv 1 p)-pderiv 1 (pderiv 1 p)):=by
 rw [d1,pderiv_C_mul,d1,←mul_assoc,II,neg_one_mul,←map_neg]
 simp only [map_sub,map_add,map_neg,map_mul,map_ofNat,pderiv_comm (1:A) 0];ring
lemma dtt(i:A)(h0:i≠0)(h1:i≠1)(p:P):pderiv i (pderiv i (pull p))=pull (pderiv i (pderiv i p)):=by rw [dt i h0 h1,dt i h0 h1]
def transLap(p:P):P:=pderiv 2 (pderiv 2 p)+pderiv 3 (pderiv 3 p)+pderiv 4 (pderiv 4 p)+pderiv 5 (pderiv 5 p)
def lap(p:P):P:=∑i:A,pderiv i (pderiv i p)
def nullLap(p:P):P:=4*pderiv 0 (pderiv 1 p)+transLap p
theorem actual_lap_chart(p:P):lap (pull p)=pull (nullLap p):=by
 have E(q:P):lap q=pderiv 0 (pderiv 0 q)+pderiv 1 (pderiv 1 q)+transLap q:=by simp [lap,transLap,Fin.sum_univ_succ] <;>ring
 rw [E,d00,d11]
 simp only [nullLap,transLap]
 rw [dtt 2 (by decide) (by decide),dtt 3 (by decide) (by decide),dtt 4 (by decide) (by decide),dtt 5 (by decide) (by decide)]
 simp only [map_add,map_sub,map_neg,map_mul,map_ofNat]
 ring
/-- R is the unscaled rotation x0∂1−x1∂0; physical charge R/i. -/
def rotation(p:P):P:=X 0*pderiv 1 p-X 1*pderiv 0 p
def charge(p:P):P:=X 0*pderiv 0 p-X 1*pderiv 1 p
theorem actual_charge_chart(p:P):rotation (pull p)=C Complex.I*pull (charge p):=by
 rw [rotation,d0,d1]
 simp only [charge,map_sub,map_add,map_mul,pull_X,coord,show (1:A)≠0 by decide,if_false,if_true]
 linear_combination -(X (1:A))*(pull (pderiv 0 p)+pull (pderiv 1 p))*II
lemma coord_hom(i:A):(coord i).IsHomogeneous 1:=by
 unfold coord;split_ifs
 · exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)
 · exact (isHomogeneous_X ℂ _).sub ((isHomogeneous_X ℂ _).C_mul _)
 · exact isHomogeneous_X _ _
lemma inv_hom(i:A):(invCoord i).IsHomogeneous 1:=by
 unfold invCoord;split_ifs
 · exact ((isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)).C_mul _
 · exact ((isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)).C_mul _
 · exact isHomogeneous_X _ _
theorem homogeneous_chart(k:ℕ)(p:P):(pull p).IsHomogeneous k↔p.IsHomogeneous k:=by
 constructor
 · intro h;have K:=h.aeval invCoord inv_hom
   change (push (pull p)).IsHomogeneous (1*k) at K
   rw [(original_inverse p).2,one_mul] at K;exact K
 · intro h;simpa only [pull,one_mul] using h.aeval coord coord_hom
lemma charge_coeff(p:P)(d:A→₀ℕ):(charge p).coeff d=((d 0:ℂ)-(d 1:ℂ))*p.coeff d:=by
 induction p using MvPolynomial.induction_on' with
 | monomial m c=>
  unfold charge
  rw [X_mul_pderiv_monomial,X_mul_pderiv_monomial,MvPolynomial.coeff_sub,MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,coeff_monomial]
  rw [nsmul_eq_mul,nsmul_eq_mul]
  by_cases h:m=d
  · subst m;simp <;>ring
  · simp [h,Ne.symm h]
 | add p q hp hq=>
  have E:charge (p+q)=charge p+charge q:=by unfold charge;rw [(pderiv 0).map_add,(pderiv 1).map_add];ring
  rw [E,MvPolynomial.coeff_add,hp,hq,MvPolynomial.coeff_add];ring
theorem actual_charge_coeff(J:ℕ)(p:P):charge p=C (J:ℂ)*p↔∀d:A→₀ℕ,p.coeff d≠0→d 0=J+d 1:=by
 constructor
 · intro h d hd;have E:=congrArg (fun f:P=>f.coeff d) h
   rw [charge_coeff,coeff_C_mul] at E
   have A0:=mul_right_cancel₀ hd E
   have B:(d 0:ℂ)=(J:ℂ)+d 1:=by linear_combination A0
   exact_mod_cast B
 · intro h;apply MvPolynomial.ext;intro d
   rw [charge_coeff,coeff_C_mul]
   by_cases hd:p.coeff d=0
   · simp [hd]
   · rw [h d hd];push_cast;ring
lemma twice_coeff(p:P)(d:A→₀ℕ)(i:A):
 (pderiv i (pderiv i p)).coeff d=((d i:ℂ)+1)*((d i:ℂ)+2)*p.coeff (d+Finsupp.single i 2):=by
 rw [coeff_pderiv,coeff_pderiv]
 have E:d+Finsupp.single i 1+Finsupp.single i 1=d+Finsupp.single i 2:=by rw [add_assoc,←Finsupp.single_add] <;>rfl
 rw [E];simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one];ring
lemma mixed_coeff(p:P)(d:A→₀ℕ):
 (pderiv 0 (pderiv 1 p)).coeff d=((d 0:ℂ)+1)*((d 1:ℂ)+1)*p.coeff (d+Finsupp.single 0 1+Finsupp.single 1 1):=by
 rw [coeff_pderiv,coeff_pderiv]
 simp [Finsupp.add_apply,Finsupp.single_eq_of_ne,show (1:A)≠0 by decide] <;>ring
theorem actual_harmonic_row(p:P)(d:A→₀ℕ)(hp:nullLap p=0):
 4*((d 0:ℂ)+1)*((d 1:ℂ)+1)*p.coeff (d+Finsupp.single 0 1+Finsupp.single 1 1)+(transLap p).coeff d=0:=by
 have E:=congrArg (fun p:P=>p.coeff d) hp
 unfold nullLap at E
 rw [MvPolynomial.coeff_add,←map_ofNat C 4,coeff_C_mul,mixed_coeff] at E
 simp only [map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at E
 linear_combination E
#print axioms actual_lap_chart
#print axioms actual_charge_chart
#print axioms homogeneous_chart
#print axioms actual_charge_coeff
#print axioms actual_harmonic_row
end AdS5CFT4.Protected.PenroseCharge
