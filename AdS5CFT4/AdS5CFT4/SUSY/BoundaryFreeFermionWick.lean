import AdS5CFT4.SUSY.BoundaryFreeFermionAxis
/-! Actual Clifford traces for the two crossed Wick structures
of a boundary fermion stress. From the massless Dirac equation
the normal displacement is the tangential antisymmetrized
kinetic bilinear −(barψ Γ_a ∂aψ−∂a barψ Γ_a ψ)/2, in canonical
Euclidean convention. The sign square is independent of the
orientation of the normal. Fermionic Wick rule and original
real-action half factor are physical inputs, not an assumed C_D. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin
lemma gamma3_sq(i:Fin 3):gamma3 i*gamma3 i=1:=euGamma_sq _
lemma gamma3_anti(i j:Fin 3)(h:i≠j):gamma3 i*gamma3 j= -(gamma3 j*gamma3 i):=by
 unfold gamma3 euGamma
 apply EuInstanton.EΓ_anti
 intro E;apply h
 apply Fin.ext
 have F : (i.castSucc.castSucc:Fin 5)=j.castSucc.castSucc:=Sum.inl.inj E
 exact congrArg (fun x:Fin 5=>x.val) F
lemma gamma3_flip(i:Fin 3)(s:ℂ):gamma3 i*fermP s=fermP (-s)*gamma3 i:=
 gamma_ferm_flip i.castSucc (by intro H;have E:=congrArg Fin.val H;change i.val=3 at E;exact (Nat.ne_of_lt i.isLt) E) s
lemma gamma_pair_ferm(i j:Fin 3):gamma3 i*gamma3 j*fermP 1=fermP 1*(gamma3 i*gamma3 j):=by
 rw [mul_assoc,gamma3_flip,←mul_assoc,gamma3_flip,neg_neg,mul_assoc]
lemma quad_projector(i a j b:Fin 3):
 gamma3 i*(fermP 1*gamma3 a)*gamma3 j*(fermP 1*gamma3 b)=
 fermP (-1)*(gamma3 i*gamma3 a*gamma3 j*gamma3 b):=by
 have H:fermP (-1)*fermP (-1)=fermP (-1):=ferm_proj_square (-1) (by norm_num)
 calc
  _=(gamma3 i*fermP 1)*(gamma3 a*gamma3 j*fermP 1)*gamma3 b:=by noncomm_ring
  _=(fermP (-1)*gamma3 i)*(fermP 1*(gamma3 a*gamma3 j))*gamma3 b:=by
      rw [gamma3_flip,gamma_pair_ferm]
  _=fermP (-1)*(gamma3 i*fermP 1)*(gamma3 a*gamma3 j)*gamma3 b:=by noncomm_ring
  _=_:=by rw [gamma3_flip,←mul_assoc (fermP (-1)),H];noncomm_ring
lemma cancel_quad(i j:Fin 3):gamma3 i*gamma3 j*gamma3 j*gamma3 i=1:=by
 rw [mul_assoc (gamma3 i),gamma3_sq j,mul_one,gamma3_sq i]
lemma alternating_quad(i j:Fin 3)(h:i≠j):gamma3 i*gamma3 j*gamma3 i*gamma3 j= -1:=by
 rw [mul_assoc (gamma3 i),gamma3_anti j i h.symm,mul_neg,←mul_assoc, gamma3_sq i,one_mul,neg_mul,gamma3_sq j]
def AAterm(i j:Fin 3):ℂ:=Matrix.trace
 (gamma3 i*((slope i:ℂ) • (fermP 1*gamma3 i))*gamma3 j*((slope j:ℂ) • (fermP 1*gamma3 j)))
def ABterm(i j:Fin 3):ℂ:=Matrix.trace
 (gamma3 i*(fermP 1*hessMatrix i j)*gamma3 j*(fermP 1*gamma3 0))
lemma AA_read(i j:Fin 3):AAterm i j=(slope i:ℂ)*(slope j:ℂ)*8:=by
 unfold AAterm
 simp only [mul_smul_comm,smul_mul_assoc,smul_smul,Matrix.trace_smul,quad_projector,smul_eq_mul]
 rw [gamma3_sq i,one_mul,gamma3_sq j,mul_one,actual_ferm_trace]
 ring
lemma AB_scaled(i j a:Fin 3)(c:ℂ):
 Matrix.trace (gamma3 i*(fermP 1*(c • gamma3 a))*gamma3 j*(fermP 1*gamma3 0))=
 c*Matrix.trace (fermP (-1)*(gamma3 i*gamma3 a*gamma3 j*gamma3 0)):=by
 simp only [mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,quad_projector,smul_eq_mul]
lemma hess00:hessMatrix 0 0=(12:ℂ) • gamma3 0:=by norm_num [hessMatrix];module
lemma hess0j(j:Fin 3)(h:j≠0):hessMatrix 0 j=(-4:ℂ) • gamma3 j:=by simp [hessMatrix,h,Ne.symm h]
lemma hessi0(i:Fin 3)(h:i≠0):hessMatrix i 0=(-4:ℂ) • gamma3 i:=by simp [hessMatrix,h,Ne.symm h]
lemma hessii(i:Fin 3)(h:i≠0):hessMatrix i i=(-4:ℂ) • gamma3 0:=by simp [hessMatrix,h,Ne.symm h]
lemma hessij(i j:Fin 3)(h:i≠0)(k:j≠0)(e:i≠j):hessMatrix i j=0:=by simp [hessMatrix,h,k,e]
theorem AB_read(i j:Fin 3):
 ABterm i j=8*(if i=0∧j=0 then 12 else if i=0∨j=0 then -4 else if i=j then 4 else 0):=by
 unfold ABterm
 by_cases hi:i=0
 · subst i
   by_cases hj:j=0
   · subst j
     rw [hess00,AB_scaled,cancel_quad,Matrix.mul_one,actual_ferm_trace]
     norm_num
   · rw [hess0j j hj,AB_scaled,cancel_quad,Matrix.mul_one,actual_ferm_trace]
     simp [hj] <;> norm_num
 · by_cases hj:j=0
   · subst j
     rw [hessi0 i hi,AB_scaled,gamma3_sq i,one_mul,gamma3_sq 0,Matrix.mul_one,actual_ferm_trace]
     simp [hi] <;> norm_num
   · by_cases e:i=j
     · subst j
       rw [hessii i hi,AB_scaled,alternating_quad i 0 hi,Matrix.mul_neg,Matrix.mul_one,Matrix.trace_neg,actual_ferm_trace]
       simp [hi] <;> norm_num
     · rw [hessij i j hi hj e]
       simp [hi,hj,e]
theorem actual_AA_sum:(∑i:Fin 3,∑j:Fin 3,AAterm i j)=8:=by
 simp_rw [AA_read]
 norm_num [slope,Fin.sum_univ_three]
theorem actual_AB_sum:(∑i:Fin 3,∑j:Fin 3,ABterm i j)=32:=by
 simp_rw [AB_read]
 norm_num [Fin.sum_univ_three]
#print axioms quad_projector
#print axioms actual_AA_sum
#print axioms actual_AB_sum
end AdS5CFT4.SUSY.BoundaryFree
