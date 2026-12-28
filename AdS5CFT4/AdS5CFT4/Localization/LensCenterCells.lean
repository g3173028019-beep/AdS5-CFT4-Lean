import AdS5CFT4.Localization.LensAlmostCommuting
/-! # Genuine lens product cellular center-sector arithmetic
From the usual lens one-cell-per-degree CW incidence ∂₂=r, and
the circle incidence zero, the product differential in degrees
one/two is literally (a,b)↦(ra,0), (c,d)↦(0,rd), in Z₂
cochains. The CW identification is the stated topology input;
the kernel, image and quotient equivalences below are computed.
The source discrete theta sign is retained separately.
-/
noncomputable section
namespace AdS5CFT4.Localization.LensHolonomy
abbrev Z2:=ZMod 2
abbrev Cpair:=Z2×Z2
def dOne(r:ℕ)(x:Cpair):Cpair:=((r:Z2)*x.1,0)
def dTwo(r:ℕ)(x:Cpair):Cpair:=(0,(r:Z2)*x.2)
def flatCenter(r:ℕ)(x:Cpair):Prop:=dTwo r x=0
instance flatCenterDecidable(r:ℕ)(x:Cpair):Decidable (flatCenter r x):=by unfold flatCenter;infer_instance
def gaugeCenter(r:ℕ)(B C:Cpair):Prop:=∃x:Cpair,C=B+dOne r x
theorem d_squared(r:ℕ)(x:Cpair):dTwo r (dOne r x)=0:=by simp [dTwo,dOne]
theorem even_cochains(k:ℕ):
    (∀B:Cpair,flatCenter (2*k) B) ∧ ∀B C:Cpair,gaugeCenter (2*k) B C↔B=C:=by
  have E:((2*k:ℕ):Z2)=0:=(ZMod.natCast_eq_zero_iff _ 2).mpr ⟨k,rfl⟩
  constructor
  · intro B;simp [flatCenter,dTwo,E]
  · intro B C
    have F(x:Cpair):dOne (2*k) x=0:=by simp [dOne,E]
    unfold gaugeCenter
    simp only [F,add_zero,exists_const]
    exact eq_comm
theorem odd_cochains(k:ℕ):
    (∀B:Cpair,flatCenter (2*k+1) B↔B.2=0) ∧
    ∀B:Cpair,flatCenter (2*k+1) B → gaugeCenter (2*k+1) B 0:=by
  have E0:((2*k:ℕ):Z2)=0:=(ZMod.natCast_eq_zero_iff _ 2).mpr ⟨k,rfl⟩
  have E:((2*k+1:ℕ):Z2)=1:=by rw [Nat.cast_add,E0,Nat.cast_one,zero_add]
  constructor
  · intro B;simp [flatCenter,dTwo,E]
  · intro B H
    have H2:B.2=0:=by simpa [flatCenter,dTwo,E] using H
    refine ⟨(-B.1,0),?_⟩
    apply Prod.ext <;>simp [dOne,E,H2]
    have J:∀x:Z2,x+x=0:=by decide
    exact (J _).symm
/-- Even r has four distinct flat-center classes in the cohomology
arithmetic. This is not yet existence of flat SO(3) gauge lifts. -/
theorem even_center_count(k:ℕ):Fintype.card {B:Cpair // flatCenter (2*k) B}=4:=by
  classical
  let e:{B:Cpair // flatCenter (2*k) B}≃Cpair:=
    {toFun:=Subtype.val,invFun:=fun B↦⟨B,(even_cochains k).1 B⟩,
     left_inv:=by intro B;rfl,right_inv:=by intro B;rfl}
  rw [Fintype.card_congr e,Fintype.card_prod,ZMod.card]
/-- The nontrivial commutator ν=−1 can carry only this μ, computed
from actual determinant-one unitary lifts. For even r=2k, the
other anti sector is empty. -/
def liftedPair(r:ℕ)(mu:Mat):Prop:=
    ∃g h:Mat,SU2Like g∧SU2Like h∧g*h= -(h*g)∧g^r=mu
theorem allowed_anti(k:ℕ):liftedPair (2*k) ((-1:Mat)^k):=by
  refine ⟨qMat iUnit,qMat jUnit,qMat_unit _ seed_units.1,qMat_unit _ seed_units.2,?_,?_⟩
  · rw [←qMat_mul,←qMat_mul,show iUnit*jUnit= -(jUnit*iUnit) from seed_anti,qMat_neg]
  · rw [←qMat_pow,seed_central,qMat_pow,qMat_neg,qMat_one]
theorem anti_only(k:ℕ)(mu:Mat)(C:mu=1∨mu= -1)
    (H:liftedPair (2*k) mu):mu=(-1:Mat)^k:=by
  rcases H with ⟨g,h,G,H,A,E⟩
  have C':g^(2*k)=1∨g^(2*k)= -1:=by simpa [E] using C
  obtain ⟨j,J,F⟩:=matrix_anti_parity g h G H A (2*k) C'
  have D:j=k:=by omega
  simpa [D,E] using F
theorem odd_anti_forbidden(k:ℕ)(mu:Mat)(C:mu=1∨mu= -1):
    ¬liftedPair (2*k+1) mu:=by
  rintro ⟨g,h,G,H,A,E⟩
  have C':g^(2*k+1)=1∨g^(2*k+1)= -1:=by simpa [E] using C
  obtain ⟨j,J,_⟩:=matrix_anti_parity g h G H A (2*k+1) C'
  omega
theorem absent_opposite(k:ℕ):¬liftedPair (2*k) (-((-1:Mat)^k)):=by
  have E: (-1:Mat)^k=1∨(-1:Mat)^k= -1:=by
    rcases negative_one_power k with J|J
    · left;have H:=congrArg qMat J;simpa [qMat_pow,qMat_neg,qMat_one] using H
    · right;have H:=congrArg qMat J;simpa [qMat_pow,qMat_neg,qMat_one] using H
  intro H
  have C: -((-1:Mat)^k)=1∨ -((-1:Mat)^k)= -1:=by rcases E with A|A <;>simp [A]
  have J:=anti_only k _ C H
  rcases E with A|A <;>rw [A] at J <;>
    have K:=congrArg (fun A:Mat↦A 0 0) J <;>norm_num [Matrix.one_apply] at K
#print axioms even_center_count
#print axioms odd_cochains
#print axioms allowed_anti
#print axioms absent_opposite
end AdS5CFT4.Localization.LensHolonomy
