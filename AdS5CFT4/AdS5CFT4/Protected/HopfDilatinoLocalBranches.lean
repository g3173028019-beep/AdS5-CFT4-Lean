import AdS5CFT4.SUSY.SchurIIBDilatinoMass
noncomputable section
namespace AdS5CFT4.Protected.HopfDilatinoBranches
open Matrix Finset AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SchurKK
open scoped Classical ComplexConjugate
abbrev Mloc:=AdS5CFT4.SUSY.IIBSpin.M
def A01:Mloc:=ga 0*ga 1
def J1:Mloc:=τ 1*τ 2
def J2:Mloc:=τ 3*τ 4
/-- Historical original actual_combined_electric source, e=E/√3,
with orientation and coefficients from previously checked physical input. -/
def raw(e:ℂ):M32:=(e/4) • ((GA 0*GA 1)*GS 0)-
 (Complex.I*e/8) • ((GA 0*GA 1)*((GS 3*GS 4)*GS 0)+(GA 0*GA 1)*((GS 1*GS 2)*GS 0)-(GA 2*GA 3*GA 4)*(GS 1*GS 2)-(GA 2*GA 3*GA 4)*(GS 3*GS 4))
def red:Mloc:=(Complex.I/4) • τ 0+(1/8:ℂ) • ((J1+J2)*τ 0-(J1+J2))
def lift(u v:V4):V32:=left (tens u v)
lemma lift_sR(c:ℂ)(u v:V4):lift u (c • v)=c • lift u v:=by ext p;rcases p with p|p <;>simp [lift,left,tens,Pi.smul_apply,smul_eq_mul] <;>ring
lemma ga0sq:ga 0*ga 0= -(1:Mloc):=by
 have H:=ga_cliff 0 0;norm_num at H
 ext a b;have K:=congrArg (fun M:Mloc=>M a b) H
 simp [Matrix.add_apply,Matrix.smul_apply] at K ⊢;linear_combination K/2
lemma ga1sq:ga 1*ga 1=(1:Mloc):=by
 have H:=ga_cliff 1 1;norm_num at H
 ext a b;have K:=congrArg (fun M:Mloc=>M a b) H
 simp [Matrix.add_apply,Matrix.smul_apply] at K ⊢;linear_combination K/2
lemma A01sq:A01*A01=1:=by
 have H:ga 1*ga 0= -(ga 0*ga 1):=by have E:=ga_cliff 1 0;norm_num at E;exact eq_neg_of_add_eq_zero_left E
 unfold A01
 calc _=ga 0*(ga 1*ga 0)*ga 1:=by noncomm_ring
      _= -(ga 0*ga 0)*(ga 1*ga 1):=by rw [H];noncomm_ring
      _=_:=by rw [ga0sq,ga1sq,neg_neg,one_mul]
lemma tail_word:ga 2*ga 3*ga 4=Complex.I • A01:=by
 calc _=(A01*A01)*(ga 2*ga 3*ga 4):=by rw [A01sq,one_mul]
      _=A01*(ga 0*ga 1*ga 2*ga 3*ga 4):=by unfold A01;noncomm_ring
      _=_:=by rw [ga_volume,mul_smul_comm,mul_one]
lemma evenAL(A:Mloc)(u v:V4):evenA A *ᵥ lift u v=lift u (A*ᵥv):=by
 ext p;rcases p with p|p
 · simpa [evenA,lift,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type] using congrFun (aK_tensor A u v) p
 · simp [evenA,left,lift,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma evenSR(A:Mloc)(u v:V4):evenS A *ᵥ right (tens u v)=right (tens (A*ᵥu) v):=by
 ext p;rcases p with p|p
 · simp [evenS,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 · simpa [evenS,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type] using congrFun (sK_tensor A u v) p
lemma aSact(B:Mloc)(u v:V4):(evenA A01*oddS B)*ᵥright (tens u v)=Complex.I • lift (B*ᵥu) (A01*ᵥv):=by
 rw [←Matrix.mulVec_mulVec,oddS_right,Matrix.mulVec_smul];exact congrArg (fun v:V32=>Complex.I • v) (evenAL A01 _ _)
lemma mAct(B:Mloc)(u v:V4):(oddA (ga 2*ga 3*ga 4)*evenS B)*ᵥright (tens u v)=Complex.I • lift (B*ᵥu) (A01*ᵥv):=by
 rw [←Matrix.mulVec_mulVec,evenSR,oddA_right,tail_word,Matrix.smul_mulVec];exact lift_sR _ _ _
theorem actual_reduced(e:ℂ)(u v:V4):raw e *ᵥ right (tens u v)=e • lift (red*ᵥu) (A01*ᵥv):=by
 have HA:ga 0*ga 1=A01:=rfl
 have H1:τ 1*τ 2=J1:=rfl
 have H2:τ 3*τ 4=J2:=rfl
 unfold raw
 simp only [GA,GS,aa,ea,ss,es,HA,H1,H2,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,aSact,mAct]
 ext p;rcases p with p|p
 · simp [red,lift,left,tens,Matrix.add_mulVec,Matrix.sub_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,smul_smul] <;>ring_nf <;>try simp [Complex.I_sq] <;>ring
 · simp [lift,left]
def sign(b:Bool):ℂ:=if b then 1 else -1
def r(b c:Bool):ℂ:= -(sign b*sign c)
def j(b c:Bool):ℂ:=sign b+sign c
def seed(b c:Bool):V4:=if b then (if c then Sum.elim ![-Complex.I,-Complex.I] ![1,1] else Sum.elim ![Complex.I,Complex.I] ![1,1]) else (if c then Sum.elim ![Complex.I,-Complex.I] ![-1,1] else Sum.elim ![-Complex.I,Complex.I] ![-1,1])
lemma tau0_read:τ 0=Complex.I • (Γ 0*Γ 1):=τ_cast (0:Fin 4)
lemma J1_read:J1=Γ 2*Γ 3:=τ_pair (1:Fin 4) (2:Fin 4)
lemma J2_read:J2=Matrix.fromBlocks 0 (1:AdS5CFT4.SUSY.Bispinor) (-1) 0:=by
 unfold J2
 rw [show (3:Fin 5)=(3:Fin 4).castSucc from rfl,τ_cast,show (4:Fin 5)=Fin.last 4 from rfl,τ_last]
 change (Complex.I • (radial*fourth))*(-radial)=_
 simp [radial,fourth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>norm_num [Matrix.smul_apply,Matrix.one_apply,Complex.I_mul_I]
theorem true_seed_eigen(b c:Bool):τ 0 *ᵥ seed b c=r b c • seed b c ∧ J1 *ᵥ seed b c=(Complex.I*sign b) • seed b c ∧ J2 *ᵥ seed b c=(Complex.I*sign c) • seed b c:=by
 rw [tau0_read,J1_read,J2_read]
 cases b <;>cases c <;>refine ⟨?_,?_,?_⟩ <;>ext p <;>rcases p with p|p <;>fin_cases p <;>
  norm_num [seed,r,sign,Γ,radial,off,fourth,sig,AdS5CFT4.SUSY.pauli,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.smul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I] <;>ring_nf <;>try simp [Complex.I_sq] <;>ring
lemma seed_nonzero(b c:Bool):seed b c≠0:=by intro H;have E:=congrFun H (Sum.inr (1:Fin 2));cases b <;>cases c <;>norm_num [seed] at E
theorem seed_gram(b c d f:Bool):(∑p:Spin,conj (seed b c p)*seed d f p)=if b=d∧c=f then 4 else 0:=by
 cases b <;>cases c <;>cases d <;>cases f <;>norm_num [seed,Fintype.sum_sum_type,Fin.sum_univ_two,Complex.I_mul_I] <;>ring
lemma reduced_eig(b c:Bool):red *ᵥ seed b c=(Complex.I*(2*r b c+(r b c-1)*j b c)/8) • seed b c:=by
 rcases true_seed_eigen b c with ⟨h0,h1,h2⟩
 unfold red;simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,h0,h1,h2]
 simp only [Matrix.mulVec_smul,Matrix.add_mulVec,h1,h2]
 ext p;simp [j,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul];ring
/-- Historical Killing/Kosmann local jets, not global projected coupling. -/
def jet(κ:ℂ)(u:V4)(i:Fin 5):V4:=(κ*Complex.I/2) • (τ i *ᵥu)
def kosmann(κ:ℂ):Mloc:=(κ*Complex.I/2) • τ 0+(1/2:ℂ) • (J1+J2)
lemma tau_sq(i:Fin 5):τ i*τ i=(1:Mloc):=by
 have H:=tau_cliff i i;rw [if_pos rfl] at H
 ext a b;have E:=congrArg (fun M:Mloc=>M a b) H
 simp [Matrix.add_apply,Matrix.smul_apply] at E;linear_combination E/2
theorem true_jet_mass(κ:ℂ)(u:V4):dS (jet κ u)=(5*κ*Complex.I/2) • u:=by
 unfold dS jet
 simp_rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,tau_sq,Matrix.one_mulVec]
 ext p;simp [Finset.sum_const,nsmul_eq_mul,Pi.smul_apply];ring
theorem true_local_charge(κ:ℂ)(b c:Bool):kosmann κ *ᵥ seed b c=(Complex.I*(κ*r b c+j b c)/2) • seed b c:=by
 rcases true_seed_eigen b c with ⟨h0,h1,h2⟩
 unfold kosmann;simp only [Matrix.add_mulVec,Matrix.smul_mulVec,h0,h1,h2]
 ext p;simp [j,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring
theorem actual_local_Pauli(e:ℂ)(b c:Bool)(v:V4):raw e *ᵥ right (tens (seed b c) v)=(e*Complex.I*(2*r b c+(r b c-1)*j b c)/8) • lift (seed b c) (A01*ᵥv):=by
 rw [actual_reduced,reduced_eig];ext p;rcases p with p|p <;>simp [lift,left,tens,Pi.smul_apply,smul_eq_mul] <;>ring
theorem light_triplet_split:
 (r true true+j true true)/2=1/2 ∧ (r true false+j true false)/2=1/2 ∧ (r false true+j false true)/2=1/2 ∧
 Complex.I*(2*r true true+(r true true-1)*j true true)/8= -3*Complex.I/4 ∧
 Complex.I*(2*r true false+(r true false-1)*j true false)/8=Complex.I/4 ∧
 Complex.I*(2*r false true+(r false true-1)*j false true)/8=Complex.I/4:=by norm_num [r,j,sign] <;>ring <;>simp
#print axioms actual_reduced
#print axioms true_seed_eigen
#print axioms seed_gram
#print axioms true_jet_mass
#print axioms true_local_charge
#print axioms actual_local_Pauli
end AdS5CFT4.Protected.HopfDilatinoBranches
