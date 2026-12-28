import AdS5CFT4.Moduli.TenS5ChiralTTGeometry
noncomputable section
namespace AdS5CFT4.Moduli.ChiralTTBackreaction
open Finset Matrix
open AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators Matrix
/-- Radius one, τ=i. Actual three-form G=d(φω), ω=ι_y Ω,
 Ω=dx012−i dx345. Standard exterior product/Hodge inner identities and
 original IIB A.10 source factors explicit input. F5 background cross has
 pure trace or disjoint support. -/
def tf(y:Vec)(A:Axis→Axis→ℝ)(i j:Axis):ℝ:=A i j-(∑k:Axis,A k k)/5*P y i j
lemma actual_Ptrace(y:Vec)(hy:(∑i:Axis,y i^2)=1):(∑i:Axis,P y i i)=5:=by
 have h:=actual_TT_trace y hy
 unfold H at h;rw [sum_sub_distrib,←mul_sum,actual_trace,hy] at h;linarith
lemma actual_tf_read(y:Vec)(hy:(∑i:Axis,y i^2)=1)(a b:ℝ)(i j:Axis):tf y (fun k l=>a*S y k l+b*P y k l) i j=a*H y i j:=by
 unfold tf H
 simp only [sum_add_distrib,←mul_sum,actual_trace,hy,actual_Ptrace y hy];ring
def matterRaw(y:Vec)(d p tr:ℝ)(i j:Axis):ℝ:=(2*d*S y i j+18*p*(P y i j-S y i j))/4+tr*P y i j
lemma actual_matterTT(y:Vec)(hy:(∑i:Axis,y i^2)=1)(d p tr:ℝ)(i j:Axis):tf y (matterRaw y d p tr) i j=(d-9*p)/2*H y i j:=by
 have E:matterRaw y d p tr=(fun k l=>(d-9*p)/2*S y k l+(9*p/2+tr)*P y k l):=by funext k l;unfold matterRaw;ring
 rw [E,actual_tf_read y hy]
/-- BHS 1506.01385 Eqs3.48,5.24,5.26, full ordered antisymmetric ab convention.
 Original K normalization, and inverse coset quadratic RRᵀ/2. -/
def K(y:Vec)(i:Axis)(a b:Axis):ℝ:=(y a*delta b i-y b*delta a i)/Real.sqrt 2
def rad(A:Axis→Axis→Axis→ℝ)(y:Vec)(i k:Axis):ℝ:=∑a:Axis,y a*A a i k
lemma actual_Kread(A:Axis→Axis→Axis→ℝ)(alt:∀k a b,A k a b= -A k b a)(cyc:∀k a b,A k a b=A a b k)(y:Vec)(i k:Axis):
 (∑a:Axis,∑b:Axis,K y i a b*(A k a b/Real.sqrt 2))=rad A y i k:=by
 have E(a b:Axis):K y i a b*(A k a b/Real.sqrt 2)=(y a*delta b i*A k a b-y b*delta a i*A k a b)/2:=by
  unfold K;rw [div_mul_div_comm,←pow_two,Real.sq_sqrt (by norm_num:0≤(2:ℝ))];ring
 have F:(∑a:Axis,∑b:Axis,y a*delta b i*A k a b)=∑a:Axis,y a*A k a i:=by
  apply sum_congr rfl;intro a _;simp [delta,mul_ite,ite_mul]
 have G:(∑a:Axis,∑b:Axis,y b*delta a i*A k a b)= -(∑b:Axis,y b*A k b i):=by
  rw [sum_comm,←sum_neg_distrib];apply sum_congr rfl;intro b _
  simp [delta,mul_ite,ite_mul];rw [alt k i b];ring
 simp_rw [E,←sum_div,sum_sub_distrib];rw [F,G];unfold rad;simp_rw [cyc k _ i];ring
lemma CR_alt(k a b:Axis):CR k a b= -CR k b a:=by unfold CR eps;ring
lemma CI_alt(k a b:Axis):CI k a b= -CI k b a:=by unfold CI eps;ring
lemma CR_cyc(k a b:Axis):CR k a b=CR a b k:=by unfold CR eps;ring
lemma CI_cyc(k a b:Axis):CI k a b=CI a b k:=by unfold CI eps;ring
def Aamp(x q:ℝ)(α:Fin 2)(c a b:Axis):ℝ:=if α=0 then x*CI c a b+q*CR c a b else x*CR c a b-q*CI c a b
lemma Aamp_alt(x q:ℝ)(α:Fin 2)(k a b:Axis):Aamp x q α k a b= -Aamp x q α k b a:=by unfold Aamp;split_ifs <;>rw [CR_alt k a b,CI_alt k a b] <;>ring
lemma Aamp_cyc(x q:ℝ)(α:Fin 2)(k a b:Axis):Aamp x q α k a b=Aamp x q α a b k:=by unfold Aamp;split_ifs <;>rw [CR_cyc k a b,CI_cyc k a b]
def R(x q:ℝ):Matrix (Axis×Axis) (Axis×Fin 2) ℝ:=fun ab cα=>Aamp x q cα.2 cα.1 ab.1 ab.2/Real.sqrt 2
def Krow(y:Vec)(i:Axis)(ab:Axis×Axis):ℝ:=K y i ab.1 ab.2
lemma actual_Kamp(x q:ℝ)(y:Vec)(i k:Axis)(α:Fin 2):(∑ab:Axis×Axis,Krow y i ab*R x q ab (k,α))=rad (Aamp x q α) y i k:=by
 rw [Fintype.sum_prod_type];exact actual_Kread _ (Aamp_alt x q α) (Aamp_cyc x q α) y i k
lemma actual_amp_radial(x q:ℝ)(y:Vec)(i k:Axis):
 rad (Aamp x q 0) y i k=x*wi y i k+q*wr y i k ∧
 rad (Aamp x q 1) y i k=x*wr y i k-q*wi y i k:=by
 constructor
 · unfold rad Aamp wi wr;simp only [ite_true];rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro a _;ring
 · unfold rad Aamp wi wr;simp only [show (1:Fin 2)≠0 by decide,ite_false];rw [mul_sum,mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro a _;ring
def metricRead(x q:ℝ)(y:Vec)(i j:Axis):ℝ:=
 (∑k:Axis,∑α:Fin 2,(∑ab:Axis×Axis,Krow y i ab*R x q ab (k,α))*(∑ab:Axis×Axis,Krow y j ab*R x q ab (k,α)))/2
lemma actual_inverse_read(x q:ℝ)(y:Vec)(i j:Axis):metricRead x q y i j=(x^2+q^2)/2*S y i j:=by
 unfold metricRead;simp_rw [actual_Kamp,Fin.sum_univ_two]
 have E(k:Axis):rad (Aamp x q 0) y i k*rad (Aamp x q 0) y j k+rad (Aamp x q 1) y i k*rad (Aamp x q 1) y j k=(x^2+q^2)*(wr y i k*wr y j k+wi y i k*wi y j k):=by rw [(actual_amp_radial x q y i k).1,(actual_amp_radial x q y j k).1,(actual_amp_radial x q y i k).2,(actual_amp_radial x q y j k).2];ring
 simp_rw [E,←mul_sum];unfold S;ring
lemma actual_inverse_quadratic(M:Matrix (Fin 5) (Fin 5) ℝ):(1+M)*(1-M)=1-M*M:=by noncomm_ring
def covariantTT(x q warp:ℝ)(y:Vec)(i j:Axis):ℝ:= -tf y (fun a b=>metricRead x q y a b+warp*P y a b) i j
lemma actual_covariantTT(x q warp:ℝ)(y:Vec)(hy:(∑i:Axis,y i^2)=1)(i j:Axis):covariantTT x q warp y i j= -(x^2+q^2)/2*H y i j:=by
 unfold covariantTT
 have E:(fun a b=>metricRead x q y a b+warp*P y a b)=fun a b=>(x^2+q^2)/2*S y a b+warp*P y a b:=by funext a b;rw [actual_inverse_read]
 rw [E,actual_tf_read y hy];ring
def boxNorm(x q bx bq d:ℝ):ℝ:=2*(x*bx+q*bq)+2*d
lemma actual_boxNorm(x q bx bq d:ℝ)(hx:bx= -3*x)(hq:bq= -3*q):boxNorm x q bx bq d=2*d-6*(x^2+q^2):=by unfold boxNorm;rw [hx,hq];ring
/-- Original InternalTTMass.actual_internal_mode_rows (3dc93a9c historical
 kernel) yields R−T_F5=(12A−□A)H/2; standard sphere normal-frame
 identification and linear geometric operator are explicit input. -/
theorem actual_E6_sourced_TT(y:Vec)(hy:(∑i:Axis,y i^2)=1)(x q bx bq d warp tr:ℝ)(hx:bx= -3*x)(hq:bq= -3*q)(i j:Axis):
 (12*covariantTT x q warp y i j-(-(boxNorm x q bx bq d)/2)*H y i j)/2=tf y (matterRaw y d (x^2+q^2) tr) i j:=by
 rw [actual_covariantTT x q warp y hy,actual_boxNorm x q bx bq d hx hq,actual_matterTT y hy];ring
theorem actual_induced_nonzero(x q warp:ℝ)(hp:0<x^2+q^2):covariantTT x q warp (axis 0) 1 1≠0:=by
 have hy:(∑i:Axis,axis 0 i^2)=1:=by norm_num [axis,delta,Fin.sum_univ_succ]
 rw [actual_covariantTT x q warp (axis 0) hy,actual_TT_witness.1];intro h;linarith
#print axioms actual_tf_read
#print axioms actual_matterTT
#print axioms actual_Kread
#print axioms actual_Kamp
#print axioms actual_inverse_read
#print axioms actual_covariantTT
#print axioms actual_E6_sourced_TT
#print axioms actual_induced_nonzero
end AdS5CFT4.Moduli.ChiralTTBackreaction
