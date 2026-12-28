import AdS5CFT4.SUSY.SchurGiantAmbientClifford
import AdS5CFT4.SUSY.SchurGiantKappaVolume
/-! Exact spherical-giant κ reduction in the actual chiral product
spin frame. For a legitimate oriented S3 tangent frame of the giant,
the latitude-dependent terms factor through the same point-graviton
plane projector. Positivity s>0 excludes the degenerate zero-size
probe where the κ normalization is undefined. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin
structure GiantPlane where
 n : SV
 p : SV
 m : SV
 hn : SphereSpin.inner n n=1
 hp : SphereSpin.inner p p=1
 hm : SphereSpin.inner m m=1
 hnp : SphereSpin.inner n p=0
 hnm : SphereSpin.inner n m=0
 hpm : SphereSpin.inner p m=0

lemma pairSlash_mul(n m v w:SV):
 pairSlash n m*pairSlash v w=upper ((slash n*slash m)*(slash v*slash w)):=by
 unfold pairSlash
 rw [even_upper_mul _ _ (pairSlash_even n m)]
lemma pairSlash_square(n m:SV)(hn:SphereSpin.inner n n=1)(hm:SphereSpin.inner m m=1)
 (h:SphereSpin.inner n m=0):pairSlash n m*pairSlash n m= -1:=by
 rw [pairSlash_mul,show (slash n*slash m)*(slash n*slash m)=slash n*(slash m*slash n)*slash m by noncomm_ring,
     tangent_anti n m h,mul_neg,neg_mul,←mul_assoc,normal_square n hn,one_mul,normal_square m hm]
 change -(upper (1:Mat6))= -1
 rw [upper_one]
lemma pairSlash_cancel(n p m:SV)(hn:SphereSpin.inner n n=1):
 pairSlash p n*pairSlash n m=pairSlash p m:=by
 rw [pairSlash_mul,show (slash p*slash n)*(slash n*slash m)=slash p*(slash n*slash n)*slash m by noncomm_ring,
     normal_square n hn,mul_one,pairSlash]
lemma reversed_pairs(P:GiantPlane):
 pairSlash P.n P.m*pairSlash P.p P.n= -pairSlash P.p P.m:=by
 have hpn:SphereSpin.inner P.p P.n=0:=by rw [inner_symm,P.hnp]
 have E:(slash P.n*slash P.m)*(slash P.p*slash P.n)= -(slash P.p*slash P.m):=by
  calc
   _=slash P.n*(slash P.m*slash P.p)*slash P.n:=by noncomm_ring
   _=-(slash P.n*slash P.p)*(slash P.m*slash P.n):=by
    rw [tangent_anti P.p P.m P.hpm];noncomm_ring
   _=_:=by
    rw [tangent_anti P.p P.n hpn,tangent_anti P.n P.m P.hnm]
    rw [show -( -(slash P.p*slash P.n)) * (-(slash P.n*slash P.m))=
       -(slash P.p*(slash P.n*slash P.n)*slash P.m) by noncomm_ring,normal_square P.n P.hn,mul_one]
 rw [pairSlash_mul,E]
 rfl
def planeA(P:GiantPlane):M16:=pairSlash P.p P.n ⊗ₖ gLower 0
def planeG(P:GiantPlane):M16:=sK (pairSlash P.n P.m)
lemma planeA_square(P:GiantPlane):planeA P*planeA P=1:=by
 have h:SphereSpin.inner P.p P.n=0:=by rw [inner_symm,P.hnp]
 unfold planeA
 rw [←Matrix.mul_kronecker_mul,pairSlash_square P.p P.n P.hp P.hn h,lower_diag]
 have T:(η (0:Fin 5):ℂ) • (1:M)= -1:=by norm_num [η]
 rw [T]
 ext ⟨i,j⟩ ⟨k,l⟩
 by_cases A:i=k<;>by_cases B:j=l<;>simp [Matrix.kronecker_apply,Matrix.one_apply,Prod.ext_iff,A,B]
lemma planeG_square(P:GiantPlane):planeG P*planeG P= -1:=by
 unfold planeG
 rw [sK_mul,pairSlash_square P.n P.m P.hn P.hm P.hnm,sK]
 ext ⟨i,j⟩ ⟨k,l⟩
 by_cases A:i=k<;>by_cases B:j=l<;>simp [Matrix.kronecker_apply,Matrix.one_apply,Prod.ext_iff,A,B]
lemma planeAG(P:GiantPlane):planeA P*planeG P=pairSlash P.p P.m ⊗ₖ gLower 0:=by
 rw [planeA,planeG,sK,←Matrix.mul_kronecker_mul,mul_one,pairSlash_cancel _ _ _ P.hn]
lemma planeGA(P:GiantPlane):planeG P*planeA P= -(planeA P*planeG P):=by
 rw [planeAG]
 unfold planeG planeA
 rw [sK,←Matrix.mul_kronecker_mul,one_mul,reversed_pairs]
 ext ⟨i,j⟩ ⟨k,l⟩
 simp [Matrix.kronecker_apply]
lemma pairSlash_theta(P:GiantPlane)(c s:ℝ):
 pairSlash P.p (thetaVec c s P.n P.m)=
 (-(s:ℂ)) • pairSlash P.p P.n+(c:ℂ) • pairSlash P.p P.m:=by
 unfold pairSlash thetaVec
 rw [slash_add,slash_smul,slash_smul,mul_add,mul_smul_comm,mul_smul_comm]
 change upper (_+_) =_
 rfl

def giantGate(P:GiantPlane)(c s:ℝ):M16:= -planeA P+(c/s:ℝ) • (planeA P*planeG P-planeG P)
theorem giant_gate_read(P:GiantPlane){L c s:ℝ}(hL:0<L)(hs:0<s)(h:c^2+s^2=1)(U V W:M)
 (hVol:τdir (scalarPos c s P.n P.m) (thetaVec c s P.n P.m)*
       τdir (scalarPos c s P.n P.m) P.p*U*V*W=1):
 (giantKappa L c s (τdir (scalarPos c s P.n P.m) P.p) U V W).submatrix Sum.inl Sum.inl=
 giantGate P c s:=by
 let x:=scalarPos c s P.n P.m
 let v:=thetaVec c s P.n P.m
 have X:SphereSpin.inner x x=1:=position_unit c s P.n P.m h P.hn P.hm P.hnm
 have T:SphereSpin.inner x v=0:=theta_tangent c s P.n P.m P.hn P.hm P.hnm
 have PP:SphereSpin.inner x P.p=0:=phi_tangent c s P.n P.m P.p P.hnp (by rw [inner_symm,P.hpm])
 have TV:SphereSpin.inner v v=1:=theta_unit c s P.n P.m h P.hn P.hm P.hnm
 rw [giant_positive_block hL hs h (τdir x v) (τdir x P.p) U V W
       (τdir_square x v X T TV) (τdir_square x P.p X PP P.hp) hVol]
 rw [gamma_pair x P.p v X PP T]
 change (1/(s:ℂ)) • (pairSlash P.p (thetaVec c s P.n P.m) ⊗ₖ gLower 0)+
   (Complex.I*(c:ℂ)/(s:ℂ)) • sK (τdir (scalarPos c s P.n P.m) (thetaVec c s P.n P.m))=_
 rw [pairSlash_theta,Matrix.add_kronecker,Matrix.smul_kronecker,Matrix.smul_kronecker,theta_dir c s P.n P.m h P.hn P.hm P.hnm,sK_smul]
 rw [giantGate,planeAG]
 unfold planeA planeG
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_add,smul_sub,smul_smul,sK]
 have E:(1/(s:ℂ))*(-(s:ℂ))=(-1:ℂ):=by
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']
 have F:(1/(s:ℂ))*(c:ℂ)=((c/s:ℝ):ℂ):=by push_cast;ring
 have G:(Complex.I*(c:ℂ)/(s:ℂ))*Complex.I= -((c/s:ℝ):ℂ):=by
  push_cast;ring_nf
  rw [pow_two,Complex.I_mul_I];ring
 rw [E,F,G,neg_one_smul,neg_smul]
 module

lemma giant_gate_factor(P:GiantPlane)(c s:ℝ):
 giantGate P c s-1= -((1+(c/s:ℝ) • planeG P)*(1+planeA P)):=by
 unfold giantGate
 simp only [Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,smul_mul_assoc,planeGA]
 module
lemma giant_gate_invert(P:GiantPlane)(q:ℝ):
 (1-q • planeG P)*(1+q • planeG P)=(1+q^2) • (1:M16):=by
 simp only [sub_mul,Matrix.mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,
    planeG_square,smul_neg,add_smul,one_smul,pow_two]
 module
theorem giant_projection_exact(P:GiantPlane)(c s:ℝ)(v:V16):
 giantGate P c s *ᵥ v=v↔planeA P *ᵥ v= -v:=by
 constructor
 · intro H
   have E:(giantGate P c s-1) *ᵥ v=0:=by rw [Matrix.sub_mulVec,Matrix.one_mulVec,H,sub_self]
   rw [giant_gate_factor,Matrix.neg_mulVec] at E
   have Z:=neg_eq_zero.mp E
   have U:=congrArg (fun w:V16=>(1-(c/s:ℝ) • planeG P) *ᵥ w) Z
   rw [Matrix.mulVec_mulVec,←mul_assoc,giant_gate_invert,Matrix.mulVec_zero,smul_mul_assoc,one_mul,Matrix.smul_mulVec,
     Matrix.add_mulVec,Matrix.one_mulVec] at U
   have J:0<1+(c/s)^2:=by positivity
   have W:(planeA P *ᵥ v)+v=0:=by
    rw [add_comm]
    exact (smul_eq_zero.mp U).resolve_left J.ne'
   exact eq_neg_of_add_eq_zero_left W
 · intro H
   have E:(1+planeA P) *ᵥ v=0:=by rw [Matrix.add_mulVec,Matrix.one_mulVec,H,add_neg_cancel]
   have F:(giantGate P c s-1) *ᵥ v=0:=by
    rw [giant_gate_factor,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,E,Matrix.mulVec_zero,neg_zero]
   rw [Matrix.sub_mulVec,Matrix.one_mulVec] at F
   exact sub_eq_zero.mp F
#print axioms planeA_square
#print axioms giant_gate_read
#print axioms giant_projection_exact
end AdS5CFT4.SUSY.IIBSpin
