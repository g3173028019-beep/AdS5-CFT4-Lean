import AdS5CFT4.Localization.LensPrimitiveModes
/-! All spatial residues of a primitive almost-commuting sector
are exactly the r/N multiples, once each. Sum the actual derivative
mode functions and recover the neutral lens mode function at r/N,
not a replacement for the full index. -/
open Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.LensPrimitive
open LensHolonomy

def gradeIndex(n ell:ℕ)(j:Fin (n+1)):Fin (n+1):=
  ⟨(ell*j.val)%(n+1),Nat.mod_lt _ (by omega)⟩
lemma grade_residue(n k ell:ℕ)(j:Fin (n+1)):
    residue ((n+1)*k) (k*ell) j=k*(gradeIndex n ell j).val:=by
  unfold residue gradeIndex
  rw [Nat.mul_assoc,Nat.mul_comm (n+1) k,Nat.mul_mod_mul_left]
lemma grade_injective(n k ell:ℕ)(K:0<k)
    (Q:IsPrimitiveRoot (lensPhase ((n+1)*k) ((k*ell:ℕ):ℤ)) (n+1)):
    Function.Injective (gradeIndex n ell):=by
  intro i j E
  have H:=congrArg (fun a:Fin (n+1)↦k*a.val) E
  change k*(gradeIndex n ell i).val=k*(gradeIndex n ell j).val at H
  rw [←grade_residue,←grade_residue] at H
  have J:=congrArg (fun m:ℕ↦lensPhase ((n+1)*k) (m:ℤ)) H
  rw [residue_phase (by positivity),residue_phase (by positivity)] at J
  exact Fin.ext (Q.pow_inj i.isLt j.isLt J)
def gradeEquiv(n k ell:ℕ)(K:0<k)
    (Q:IsPrimitiveRoot (lensPhase ((n+1)*k) ((k*ell:ℕ):ℤ)) (n+1)):Fin (n+1)≃Fin (n+1):=
  Equiv.ofBijective (gradeIndex n ell) (Finite.injective_iff_bijective.mp (grade_injective n k ell K Q))

lemma positive_grid_sum(n k:ℕ){p:ℝ}(P:0<p)(P1:p<1)(K:0<k):
    (∑j:Fin (n+1),p^(k*j.val))/(1-p^((n+1)*k))=1/(1-p^k):=by
  have A:p^k<1:=pow_lt_one₀ P.le P1 K.ne'
  have B:p^((n+1)*k)<1:=pow_lt_one₀ P.le P1 (by positivity)
  have E:(∑j:Fin (n+1),p^(k*j.val))=∑j:Fin (n+1),(p^k)^j.val:=by simp_rw [pow_mul]
  rw [E,Fin.sum_univ_eq_sum_range,geom_sum_eq A.ne,←pow_mul,mul_comm k (n+1)]
  have cancel(a b:ℝ)(A:a<1)(B:b<1):(b-1)/(a-1)/(1-b)=1/(1-a):=by
    field_simp [sub_ne_zero.mpr A.ne,sub_ne_zero.mpr A.ne',sub_ne_zero.mpr B.ne,sub_ne_zero.mpr B.ne']
    ring
  exact cancel _ _ A B
lemma negative_grid_sum(n k:ℕ){q:ℝ}(Q:0<q)(Q1:q<1)(K:0<k):
    (∑j:Fin (n+1),q^((n+1)*k-k*j.val))/(1-q^((n+1)*k))=q^k/(1-q^k):=by
  have E:(∑j:Fin (n+1),q^((n+1)*k-k*j.val))=
      q^k*∑j:Fin (n+1),q^(k*j.val):=by
    rw [←Equiv.sum_comp Fin.revPerm (fun j:Fin (n+1)↦q^((n+1)*k-k*j.val)),mul_sum]
    apply sum_congr rfl;intro j _
    have J:(n+1)*k-k*(Fin.revPerm j).val=k+k*j.val:=by
      rw [Nat.mul_comm (n+1) k,←Nat.mul_sub,show k+k*j.val=k*(1+j.val) by ring]
      congr 1
      simp [Fin.revPerm,Fin.val_rev]
      omega
    rw [J,pow_add]
  rw [E,mul_div_assoc,positive_grid_sum n k Q Q1 K]
  ring
theorem actual_grid_union(n k:ℕ)(K:0<k){p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    (∑j:Fin (n+1),modeSum ((n+1)*k) (k*j.val) p q)=modeSum k 0 p q:=by
  have J(j:Fin (n+1)):
      modeSum ((n+1)*k) (k*j.val) p q=
      (p^(k*j.val)/(1-p^((n+1)*k))+q^((n+1)*k-k*j.val)/(1-q^((n+1)*k)))/(1-p*q):=by
    apply mode_sum_true _ P P1 Q Q1
    rw [Nat.mul_comm (n+1) k]
    exact Nat.mul_lt_mul_of_pos_left j.isLt K
  simp_rw [J]
  rw [←sum_div,sum_add_distrib,←sum_div,←sum_div,positive_grid_sum n k P P1 K,
    negative_grid_sum n k Q Q1 K,mode_sum_true K P P1 Q Q1]
  simp
theorem physical_spatial_union(n k ell:ℕ)(K:0<k)
    (E:IsPrimitiveRoot (lensPhase ((n+1)*k) ((k*ell:ℕ):ℤ)) (n+1))
    {p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    (∑j:Fin (n+1),modeSum ((n+1)*k) (residue ((n+1)*k) (k*ell) j) p q)=modeSum k 0 p q:=by
  simp_rw [grade_residue]
  have H:=Equiv.sum_comp (gradeEquiv n k ell K E) (fun i:Fin (n+1)↦modeSum ((n+1)*k) (k*i.val) p q)
  change (∑j:Fin (n+1),modeSum ((n+1)*k) (k*(gradeIndex n ell j).val) p q)=_ at H
  rw [H,actual_grid_union n k K P P1 Q Q1]
theorem full_multiple_scalar(n k ell w:ℕ)(K:0<k)(W0:0<w)(W:(n+1)∣w)
    (E:IsPrimitiveRoot (lensPhase ((n+1)*k) ((k*ell:ℕ):ℤ)) (n+1))
    {p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    scalarDerivativeWinding n ((n+1)*k) (k*ell) w (lensPhase ((n+1)*k) ((k*ell:ℕ):ℤ)) p q=
      ((n+1:ℕ):ℂ)*(modeSum k 0 (p^w) (q^w):ℂ)-(modeSum ((n+1)*k) 0 (p^w) (q^w):ℂ):=by
  rw [scalarDerivativeWinding,multiple_retention _ _ E W]
  rw [←Complex.ofReal_sum,physical_spatial_union n k ell K E (pow_pos P _) (pow_lt_one₀ P.le P1 W0.ne')
    (pow_pos Q _) (pow_lt_one₀ Q.le Q1 W0.ne')]
  simp [residue]
#print axioms actual_grid_union
#print axioms physical_spatial_union
#print axioms full_multiple_scalar
end AdS5CFT4.Localization.LensPrimitive
