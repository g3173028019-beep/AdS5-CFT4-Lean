import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralG3
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralPhysical
open Matrix Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData alpha beta)
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (magCross)
open AdS5CFT4.Moduli.ChiralUniversalMixed
open AdS5CFT4.Moduli.ChiralNonroundKinetic (ThreeR)
open ChiralNonroundGeneralMetric ChiralNonroundGeneralProjection ChiralNonroundGeneralJet
open scoped BigOperators Matrix
def realQ(s n:Vec):ℝ:=∑i:Axis,s i*n i^2
def w(s n:Vec):Vec:=fun i=>s i*n i-realQ s n*n i
lemma actual_qRead(d s y n:Vec){a:ℝ}(an:a≠0)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i):q d s y=realQ s n:=by
 unfold q realQ;rw [←ha];simp_rw [z]
 have E:(∑i:Axis,s i*(a*n i)^2)=a^2*(∑i:Axis,s i*n i^2):=by rw [mul_sum];apply sum_congr rfl;intro i _;ring
 rw [E];field_simp [an]
lemma actual_w_tan(s n:Vec)(nu:(∑i:Axis,n i^2)=1):∑i:Axis,n i*w s n i=0:=by
 have E(i:Axis):n i*w s n i=s i*n i^2-realQ s n*n i^2:=by unfold w;ring
 simp_rw [E,sum_sub_distrib,←mul_sum,nu,mul_one];unfold realQ;ring
lemma actual_u_split(s n:Vec):uOf s n=w s n+realQ s n•n:=by funext i;unfold uOf w;simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
lemma actual_qDot(s n:Vec):n⬝ᵥ((diagonal s:M6)*ᵥn)=realQ s n:=by
 unfold dotProduct realQ;apply sum_congr rfl;intro i _;rw [Matrix.mulVec_diagonal];ring
lemma actual_full_pair(A B:AData)(n u:Vec):mixedPair A B n u=matrixPair (skewJ A B) n u+magCross A B*(∑i:Axis,n i*u i):=by
 rw [actual_mixed_coeff];unfold matrixPair
 simp_rw [actual_Jdecomp,mul_add,sum_add_distrib]
 have E(i:Axis):(∑j:Axis,n i*u j*(magCross A B*delta i j))=magCross A B*(n i*u i):=by simp [delta,mul_ite,mul_zero,mul_one,eq_comm] <;>ring
 simp_rw [E,←mul_sum]
lemma actual_skew_same(A B:AData)(n:Vec):matrixPair (skewJ A B) n n=0:=by
 unfold matrixPair
 have E:(∑i:Axis,∑j:Axis,n i*n j*skewJ A B i j)= -(∑i:Axis,∑j:Axis,n i*n j*skewJ A B i j):=by
   calc _=∑i:Axis,∑j:Axis,n j*n i*skewJ A B j i:=sum_comm
        _=_:=by rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;rw [←sum_neg_distrib];apply sum_congr rfl;intro j _;rw [actual_Jskew A B j i];ring
 linarith
lemma actual_unit_pair(A B:AData)(n:Vec)(nu:(∑i:Axis,n i^2)=1):mixedPair A B n n=magCross A B:=by
 rw [actual_full_pair,actual_skew_same]
 have E:(∑i:Axis,n i*n i)=1:=by simpa [pow_two] using nu
 rw [E,mul_one,zero_add]
lemma actual_pair_shift(A B:AData)(n w0:Vec)(q0:ℝ):mixedPair A B n (w0+q0•n)=mixedPair A B n w0+q0*mixedPair A B n n:=by
 simp_rw [actual_mixed_coeff]
 change (ChiralNonroundGeneralRR.mlp A B n) (w0+q0•n)= (ChiralNonroundGeneralRR.mlp A B n) w0+q0*(ChiralNonroundGeneralRR.mlp A B n) n
 rw [map_add,map_smul,smul_eq_mul]
lemma actual_mixed_u(A B:AData)(s n:Vec)(nu:(∑i:Axis,n i^2)=1):mixedPair A B n (uOf s n)=magCross A B*realQ s n+matrixPair (skewJ A B) n (w s n):=by
 rw [actual_u_split,actual_pair_shift,actual_unit_pair A B n nu,actual_tangent_current A B n _ (actual_w_tan s n nu)];ring
def coeff(U:Frame)(w0:Vec):Fin 5→ℝ:=Uᵀ*ᵥw0
lemma actual_complete(U:Frame)(n w0:Vec)(frame:U*Uᵀ=1-vecMulVec n n)(tan:(∑i:Axis,n i*w0 i)=0):
 w0=∑j:Fin 5,coeff U w0 j•U.col j:=by
 have H:(U*Uᵀ)*ᵥw0=w0:=by
   rw [frame,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
   rw [show n⬝ᵥw0=0 from tan]
   simp
 rw [←Matrix.mulVec_mulVec] at H
 calc _=U*ᵥcoeff U w0:=H.symm
      _=_:=by funext i;simp [Matrix.mulVec,dotProduct,Matrix.col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
/-- Literal normalized external G3 derivative read from original
BHS C2; true path of arbitrary chiral 3-form and commuting diagonal
strain. Actual tangent normalized velocity verified by GeneralJet. -/
def velocity(F G:ThreeR)(d s y:Vec)(a:ℝ):M6:=Matrix.of (fun i j=>a*d i*d j*deriv (fun t=>cPath F G d s y t i j) 0)
lemma actual_velocity(F G:ThreeR)(d s y n:Vec)(hd:∀i,d i≠0){a:ℝ}(an:a≠0)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i):
 velocity F G d s y a=Matrix.of (response F G s n (q d s y)):=by
 ext i j;exact actual_normalized_jet F G d s y n hd an ha z i j
def physicalG3(A B:AData)(d s y n:Vec)(a:ℝ)(U:Frame):ℝ:=
 density (proj U (velocity (alpha A) (alpha B) d s y a)) (proj U (velocity (beta A) (beta B) d s y a))-
 density (prR B n U) (prB B n U)-density (strainR A s n (q d s y) U) (strainB A s n (q d s y) U)
lemma actual_physicalG3(A B:AData)(d s y n:Vec)(hd:∀i,d i≠0){a:ℝ}(an:a≠0)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 physicalG3 A B d s y n a U=gCross (prR B n U) (prB B n U) (strainR A s n (q d s y) U) (strainB A s n (q d s y) U):=by
 unfold physicalG3 gCross
 rw [actual_velocity _ _ d s y n hd an ha z,actual_velocity _ _ d s y n hd an ha z,actual_responseR A B s n _ U frame,actual_responseB A B s n _ U frame]
#print axioms actual_qRead
#print axioms actual_w_tan
#print axioms actual_complete
#print axioms actual_mixed_u
#print axioms actual_velocity
#print axioms actual_physicalG3
end AdS5CFT4.Moduli.ChiralNonroundGeneralPhysical
