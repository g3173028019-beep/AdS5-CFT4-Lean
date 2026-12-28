import AdS5CFT4.SUSY.SingletonBosonAdjoints
import AdS5CFT4.SUSY.SingletonFermionAdjoints
import AdS5CFT4.SUSY.SingletonCentral

/-! The actual oscillator real-form pairing. Two a and four c
directions have positive sign, two b directions negative sign
because V_b=−b†. The underlying radial Gram remains strictly
positive. All quadratic E generators, and hence the physical
P,K / Q,S radial pairs, obey this genuine adjoint rule. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton

theorem adj_symm{A B:Op}(h:Adj A B):Adj B A:=by
 intro u v
 simpa only [gram_hermitian] using (congrArg star (h v u)).symm

theorem adj_mul{A B C D:Op}(h:Adj A B)(g:Adj C D):Adj (A*C) (D*B):=by
 intro u v
 change gram (A (C u)) v=gram u (D (B v))
 rw [h,g]

theorem adj_neg{A B:Op}(h:Adj A B):Adj (-A) (-B):=by
 intro u v
 change gram (-(A u)) v=gram u (-(B v))
 have H(x:Fock):(-x)=(-1:ℂ) • x:=(neg_one_smul ℂ x).symm
 rw [H (A u),H (B v),gram_smul_left,gram_smul_right,h]
 simp

private lemma end_neg_one_smul(A:Op):(-1:ℂ) • A= -A:=by
 apply LinearMap.ext;intro v
 change (-1:ℂ) • A v= -(A v)
 exact neg_one_smul ℂ (A v)

def eta:SI→ℂ
 | .inl (.inr _)=> -1
 | _=>1

theorem U_adjoint(i:SI):Adj (U i) (eta i • V i):=by
 rcases i with (a|b)|c
 · change Adj (bCreate (.inl a)) ((1:ℂ) • bAnnih (.inl a))
   rw [one_smul]
   exact boson_adjoint _
 · change Adj (bAnnih (.inr b)) ((-1:ℂ) • -bCreate (.inr b))
   rw [end_neg_one_smul]
   have H:(-(-bCreate (.inr b)):Op)=bCreate (.inr b):=by
    apply LinearMap.ext;intro v;change - -(bCreate (.inr b) v)=_;rw [neg_neg]
   rw [H]
   exact adj_symm (boson_adjoint _)
 · change Adj (fCreate c) ((1:ℂ) • fAnnih c)
   rw [one_smul]
   exact fermion_adjoint c

theorem V_adjoint(i:SI):Adj (V i) (eta i • U i):=by
 rcases i with (a|b)|c
 · change Adj (bAnnih (.inl a)) ((1:ℂ) • bCreate (.inl a))
   rw [one_smul]
   exact adj_symm (boson_adjoint _)
 · change Adj (-bCreate (.inr b)) ((-1:ℂ) • bAnnih (.inr b))
   rw [end_neg_one_smul]
   exact adj_neg (boson_adjoint _)
 · change Adj (fAnnih c) ((1:ℂ) • fCreate c)
   rw [one_smul]
   exact adj_symm (fermion_adjoint c)

theorem E_adjoint(i j:SI):Adj (E i j) ((eta i*eta j) • E j i):=by
 have H:=adj_mul (U_adjoint i) (V_adjoint j)
 have M:(eta j • U j)*(eta i • V i)=(eta i*eta j) • E j i:=by
  apply LinearMap.ext
  intro x
  change eta j • U j (eta i • V i x)=(eta i*eta j) • U j (V i x)
  rw [map_smul,smul_smul,mul_comm]
 rw [M] at H
 exact H

def gramPhysical(u v:physicalSpace):ℂ:=gram u v
theorem physical_positive(u:physicalSpace)(h:u≠0):0<(gramPhysical u u).re:=by
 apply gram_positive
 intro H;apply h
 exact Subtype.ext H

theorem Ephys_radial(i j:SI)(u v:physicalSpace):
 gramPhysical (Ephys i j u) v=(eta i*eta j)*gramPhysical u (Ephys j i v):=by
 unfold gramPhysical
 change gram (E i j u) v=(eta i*eta j)*gram u (E j i v)
 have H:=E_adjoint i j (u:Fock) (v:Fock)
 change gram (E i j u) v=gram u ((eta i*eta j) • E j i v) at H
 rw [gram_smul_right] at H
 exact H

#print axioms adj_mul
#print axioms U_adjoint
#print axioms V_adjoint
#print axioms E_adjoint
#print axioms physical_positive
#print axioms Ephys_radial
end AdS5CFT4.SUSY.Singleton
