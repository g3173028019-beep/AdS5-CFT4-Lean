import AdS5CFT4.SUSY.RankWallPhysical
/-! The actual sixteen-real rank-wall seed family is the fixed
space of an antilinear involution on the complex positive Weyl
coefficient. Crucially it is not the complex-linear − eigenspace
used for the surface defect. We calculate the involution using
the existing Majorana matrix: Θ=−H16 C16 factors into real
structures of the two four-component spin factors, yielding
the real twistor/sphere carrier of osp(4|4).
-/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin.RankWall
open SurfaceSUSY

lemma ga_anti_wall(i j:Fin 5)(h:i≠j):ga i*ga j= -(ga j*ga i):=by
 have E:=ga_cliff i j;rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma ga_one_sq:ga 1*ga 1=1:=by
 have E:=ga_cliff 1 1
 rw [if_pos rfl,if_neg (by decide: (1:Fin 5)≠0)] at E
 ext i j
 have H:=congrArg (fun M:M=>M i j) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at H
 linear_combination H/2
lemma tau_anti_wall(i j:Fin 5)(h:i≠j):τ i*τ j= -(τ j*τ i):=by
 have E:=tau_cliff i j;rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma tau_one_sq:τ 1*τ 1=1:=by
 have E:=tau_cliff 1 1
 rw [if_pos rfl] at E
 ext i j
 have H:=congrArg (fun M:M=>M i j) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at H
 linear_combination H/2

lemma a_factor:ga 3*(ga 0*ga 2)*ga 4=(-Complex.I) • ga 1:=by
 have A:ga 3*(ga 0*ga 2)*ga 4=ga 0*ga 2*ga 3*ga 4:=by
  rw [←mul_assoc,ga_anti_wall 3 0 (by decide),neg_mul,mul_assoc (ga 0) (ga 3) (ga 2),
   ga_anti_wall 3 2 (by decide),mul_neg,neg_neg,←mul_assoc]
 have H:ga 1*(ga 0*ga 2*ga 3*ga 4)=(-Complex.I) • (1:M):=by
  calc
   _=(ga 1*ga 0)*ga 2*ga 3*ga 4:=by noncomm_ring
   _= -(ga 0*ga 1*ga 2*ga 3*ga 4):=by rw [ga_anti_wall 1 0 (by decide)];noncomm_ring
   _=_:=by rw [ga_volume,neg_smul]
 rw [A]
 calc
  _=ga 1*(ga 1*(ga 0*ga 2*ga 3*ga 4)):=by rw [←mul_assoc,ga_one_sq,one_mul]
  _=_:=by rw [H,mul_smul_comm,mul_one]

lemma s_factor:τ 0*(τ 1*τ 2)*τ 1*(τ 3*τ 4)=τ 1:=by
 have E:(τ 1*τ 2)*τ 1= -(τ 2):=by
  rw [mul_assoc,tau_anti_wall 2 1 (by decide),mul_neg,←mul_assoc,tau_one_sq,one_mul]
 have H:τ 1*(τ 0*τ 2*(τ 3*τ 4))= -1:=by
  calc
   _=(τ 1*τ 0)*τ 2*τ 3*τ 4:=by noncomm_ring
   _= -(τ 0*τ 1*τ 2*τ 3*τ 4):=by rw [tau_anti_wall 1 0 (by decide)];noncomm_ring
   _=_:=by rw [tau_volume]
 calc
  _=τ 0*((τ 1*τ 2)*τ 1)*(τ 3*τ 4):=by noncomm_ring
  _= -(τ 0*τ 2*(τ 3*τ 4)):=by rw [E,mul_neg,neg_mul]
  _= -(τ 1*(τ 1*(τ 0*τ 2*(τ 3*τ 4)))):=by rw [show τ 1*(τ 1*(τ 0*τ 2*(τ 3*τ 4)))=(τ 1*τ 1)*(τ 0*τ 2*(τ 3*τ 4)) by noncomm_ring,tau_one_sq,one_mul]
  _=_:=by rw [H,mul_neg,mul_one,neg_neg]

def aTheta:M:=(-Complex.I) • ga 1
def sTheta:M:=τ 1
lemma combine_theta(A B C D E F G:M):
 -((aK A*((-Complex.I) • sK D)*sK E)*(aK B*((-Complex.I) • (aK C*sK F))*sK G))=
 (D*E*F*G) ⊗ₖ (A*B*C):=by
 unfold aK sK
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (-Complex.I)*(-Complex.I)=(-1:ℂ) by simp [Complex.I_mul_I],neg_one_smul,neg_neg]
 simp only [←Matrix.mul_kronecker_mul,one_mul,mul_one]
 congr 1 <;>noncomm_ring
lemma theta_matrix: -(wallH16*bLeft)=sTheta ⊗ₖ aTheta:=by
 rw [wallH16,bLeft,combine_theta,s_factor,a_factor,sTheta,aTheta]

def rankTheta(v:V16):V16:= -(wallH16 *ᵥ majorana16 v)
theorem theta_factor(v:V16):
 rankTheta v=(sTheta ⊗ₖ aTheta) *ᵥ conjV v:=by
 rw [rankTheta,majorana16_block,Matrix.mulVec_mulVec,←Matrix.neg_mulVec,theta_matrix]

lemma theta_fixed_iff_H(v:V16):rankTheta v=v↔wallH16 *ᵥ v= -(majorana16 v):=by
 unfold rankTheta
 constructor
 · intro H
   have E:wallH16 *ᵥ majorana16 v= -v:=neg_eq_iff_eq_neg.mp H
   have C:=congrArg majorana16 E
   rw [H16_real,majorana16_twice,show majorana16 (-v)= -(majorana16 v) from MWconj.map_neg v] at C
   exact C
 · intro H
   have C:=congrArg majorana16 H
   rw [H16_real,show majorana16 (-(majorana16 v))= -(majorana16 (majorana16 v)) from MWconj.map_neg _,
     majorana16_twice] at C
   rw [C,neg_neg]

theorem theta_real_family(v:V16):rankTheta v=v↔
 ∃a:WallMinus,∃p:WallPlus,v=MWjoin (a.val,p.val):=by
 rw [theta_fixed_iff_H]
 constructor
 · intro H
   have HC:wallH16 *ᵥ majorana16 v= -v:=by
    have E:=congrArg majorana16 H
    rwa [H16_real,show majorana16 (-(majorana16 v))= -(majorana16 (majorana16 v)) from MWconj.map_neg _,
      majorana16_twice] at E
   have A:mwReal v∈WallMinus:=by
    rw [wallMinus_cond]
    change wallH16 *ᵥ ((1/2:ℝ) • (v+majorana16 v))= -((1/2:ℝ) • (v+majorana16 v))
    rw [Matrix.mulVec_smul,Matrix.mulVec_add,H,HC,←neg_add,smul_neg,add_comm v (majorana16 v)]
   have B:mwImag v∈WallPlus:=by
    rw [wallPlus_cond]
    change wallH16 *ᵥ ((-Complex.I/2:ℂ) • (v-majorana16 v))=(-Complex.I/2:ℂ) • (v-majorana16 v)
    rw [Matrix.mulVec_smul,Matrix.mulVec_sub,H,HC,sub_neg_eq_add,neg_add_eq_sub]
   exact ⟨⟨mwReal v,A⟩,⟨mwImag v,B⟩,(MW_recombine v).symm⟩
 · rintro ⟨a,p,rfl⟩
   unfold MWjoin
   rw [Matrix.mulVec_add,Matrix.mulVec_smul,(wallMinus_cond a.val).mp a.property,(wallPlus_cond p.val).mp p.property,
     majorana16_add,majorana16_smul,MWfixed_condition,MWfixed_condition,show star Complex.I= -Complex.I by simp,
     neg_smul,neg_add,neg_neg]
#print axioms theta_factor
#print axioms theta_real_family
end AdS5CFT4.SUSY.IIBSpin.RankWall
