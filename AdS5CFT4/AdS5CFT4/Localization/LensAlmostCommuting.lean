import AdS5CFT4.Localization.LensSU2Quaternion
/-! # Almost-commuting holonomies and the exact parity obstruction
For an SU(2) lift of SO(3) flat holonomy, [g,h]=−1 as a group
commutator is exactly gh=−hg. Unit-matrix trace-free constraints
are derived from the actual quaternion anticommutator, without
assuming diagonal g. The only possible μ=g^r in the nontrivial
ν sector is (−1)^(r/2) with r even.
-/
noncomputable section
open scoped Quaternion
namespace AdS5CFT4.Localization.LensHolonomy
def Anti(q r:Q):Prop:=q*r= -(r*q)
def U(q:Q):Prop:=Quaternion.normSq q=1
def dot(q r:Q):ℝ:=q.imI*r.imI+q.imJ*r.imJ+q.imK*r.imK
theorem anti_equations(q r:Q)(H:Anti q r):
    q.re*r.re=dot q r ∧
      q.re*r.imI+r.re*q.imI=0 ∧
      q.re*r.imJ+r.re*q.imJ=0 ∧
      q.re*r.imK+r.re*q.imK=0:=by
  unfold Anti at H
  have A:=congrArg QuaternionAlgebra.re H
  have B:=congrArg QuaternionAlgebra.imI H
  have C:=congrArg QuaternionAlgebra.imJ H
  have D:=congrArg QuaternionAlgebra.imK H
  simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] at A B C D
  unfold dot
  exact ⟨by linarith only [A],by linarith only [B],by linarith only [C],by linarith only [D]⟩
theorem anti_pure(q r:Q)(Q:U q)(R:U r)(H:Anti q r):q.re=0∧r.re=0:=by
  obtain ⟨A,B,C,D⟩:=anti_equations q r H
  unfold dot at A
  unfold U at Q R
  rw [Quaternion.normSq_def'] at Q R
  constructor
  · linear_combination r.imI*B+r.imJ*C+r.imK*D+r.re*A-q.re*R
  · linear_combination q.imI*B+q.imJ*C+q.imK*D+q.re*A-r.re*Q
theorem pure_square(q:Q)(Q:U q)(H:q.re=0):q^2= -1:=by
  have E: q^2= -((Quaternion.normSq q:ℝ):LensHolonomy.Q):=Quaternion.sq_eq_neg_normSq.mpr H
  unfold U at Q
  simpa [Q] using E
theorem anti_square(q r:Q)(Q:U q)(R:U r)(H:Anti q r):q^2= -1∧r^2= -1:=
  ⟨pure_square q Q (anti_pure q r Q R H).1,pure_square r R (anti_pure q r Q R H).2⟩
theorem even_power(q:Q)(H:q^2= -1)(k:ℕ):q^(2*k)=(-1:Q)^k:=by rw [pow_mul,H]
theorem odd_power(q:Q)(H:q^2= -1)(k:ℕ):q^(2*k+1)=(-1:Q)^k*q:=by rw [pow_succ,even_power q H]
theorem negative_one_power(k:ℕ):(-1:Q)^k=1∨(-1:Q)^k= -1:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ]
    rcases ih with H|H <;>simp [H]
theorem central_odd_impossible(q:Q)(H:q.re=0)(S:q^2= -1)(k:ℕ):
    q^(2*k+1)≠1∧q^(2*k+1)≠ -1:=by
  rw [odd_power q S]
  rcases negative_one_power k with K|K
  · rw [K,one_mul]
    constructor
    · intro J;rw [J] at H;norm_num at H
    · intro J;rw [J] at H;norm_num at H
  · rw [K,neg_one_mul]
    constructor
    · intro J;have E:=congrArg QuaternionAlgebra.re J;simp [H] at E
    · intro J;have E:=congrArg QuaternionAlgebra.re J;simp [H] at E
theorem central_parity(q r:Q)(Q:U q)(R:U r)(H:Anti q r)(n:ℕ)
    (C:q^n=1∨q^n= -1):
    ∃k:ℕ,n=2*k∧q^n=(-1:LensHolonomy.Q)^k:=by
  have A: q.re=0:=(anti_pure q r Q R H).1
  have S:=pure_square q Q A
  by_cases J:n%2=0
  · refine ⟨n/2,by omega,?_⟩
    calc q^n=q^(2*(n/2)):=congrArg (fun k:ℕ↦q^k) (by omega)
         _=_:=even_power q S _
  · have E:n=2*(n/2)+1:=by omega
    obtain ⟨L,M⟩:=central_odd_impossible q A S (n/2)
    rw [E] at C
    exact False.elim (C.elim L M)
def iUnit:Q:=⟨0,1,0,0⟩
def jUnit:Q:=⟨0,0,1,0⟩
theorem seed_units:U iUnit∧U jUnit:=by norm_num [U,iUnit,jUnit,Quaternion.normSq_def']
theorem seed_anti:Anti iUnit jUnit:=by
  unfold Anti
  apply Quaternion.ext <;> norm_num [iUnit,jUnit,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
theorem seed_central(k:ℕ):iUnit^(2*k)=(-1:Q)^k:=
  even_power iUnit (anti_square iUnit jUnit seed_units.1 seed_units.2 seed_anti).1 k
/-- The original almost-commuting matrix relation exactly has the
quaternion representative already classified. -/
theorem matrix_anti_parity(g h:Mat)(G:SU2Like g)(H:SU2Like h)
    (A:g*h= -(h*g))(n:ℕ)(C:g^n=1∨g^n= -1):
    ∃k:ℕ,n=2*k∧g^n=(-1:Mat)^k:=by
  let q:=readQ g
  let r:=readQ h
  have E:qMat q=g:=matrix_read g G
  have F:qMat r=h:=matrix_read h H
  have J:Anti q r:=by
    apply qMat_injective
    rw [qMat_mul,qMat_neg,qMat_mul,E,F]
    exact A
  have K:q^n=1∨q^n= -1:=by
    rcases C with C|C
    · left;apply qMat_injective;rw [qMat_pow,E,C,qMat_one]
    · right;apply qMat_injective;rw [qMat_pow,E,C,qMat_neg,qMat_one]
  obtain ⟨k,N,S⟩:=central_parity q r (read_unit g G) (read_unit h H) J n K
  refine ⟨k,N,?_⟩
  have Z:=congrArg qMat S
  simpa [qMat_pow,qMat_neg,qMat_one,E] using Z
#print axioms anti_pure
#print axioms central_parity
#print axioms matrix_anti_parity
end AdS5CFT4.Localization.LensHolonomy
