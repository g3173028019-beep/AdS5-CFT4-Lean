import AdS5CFT4.Protected.DilatinoNonlocalCore
import AdS5CFT4.Protected.ContactAllPositions
noncomputable section
namespace AdS5CFT4.Protected.DilatinoWitten
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.RS5 AdS5CFT4.Protected.Dilatino
open AdS5CFT4.SUSY.SchurKK Matrix Finset Real MeasureTheory Set Filter
abbrev E4:=AdS5CFT4.Protected.Witten.E 4
abbrev Dual:=V→ₗ[ℂ]ℂ

def Y(z:ℝ)(u:E4):R5:=Fin.cases z u
lemma qY(z:ℝ)(u:E4):q (Y z u)=z^2+‖u‖^2:=by rw [q,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq];rfl
def B(u:E4):Mat:=S (CX (Y 0 u))
lemma slashY(z:ℝ)(u:E4):S (CX (Y z u))=(z:ℂ) • Γ 0+B u:=by
 unfold B S
 simp [CX,Y,Fin.sum_univ_succ]
lemma Bsub(u v:E4):B (u-v)=B u-B v:=by
 unfold B;simp only [S,Fin.sum_univ_succ,CX,Y,Fin.cases_zero,Fin.cases_succ,Complex.ofReal_zero,zero_smul,zero_add,PiLp.sub_apply,Complex.ofReal_sub,sub_smul,sum_sub_distrib]
lemma Banti(u:E4)(v:V):Γ 0 *ᵥ(B u *ᵥv)= -(B u *ᵥ(Γ 0 *ᵥv)):=by
 unfold B;rw [slash_move];simp [CX,Y]
/-- Independent Euclidean barred covector and physical opposite source
chirality light dilatino, in the actual Euclidean Clifford frame. -/
theorem local_chiral_numerator(z:ℝ)(u v:E4)(b:Dual)(w:V)
 (hb:∀χ:V,b (Γ 0 *ᵥχ)=b χ)(hw:Γ 0 *ᵥw= -w):
 b (S (CX (Y z u)) *ᵥ(S (CX (Y z v)) *ᵥw))=(z:ℂ)*b (B (v-u) *ᵥw):=by
 have h0:b w=0:=by have H:=hb w;rw [hw,map_neg] at H;linear_combination (-1/2)*H
 have E:Γ 0 *ᵥ(B u *ᵥ(B v *ᵥw))= -(B u *ᵥ(B v *ᵥw)):=by
   rw [Banti,Banti,hw];simp [Matrix.mulVec_neg]
 have H2:b (B u *ᵥ(B v *ᵥw))=0:=by
   have H:=hb (B u *ᵥ(B v *ᵥw));rw [E,map_neg] at H;linear_combination (-1/2)*H
 rw [slashY,slashY]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul,smul_eq_mul]
 simp only [hb,hw,map_neg,Matrix.mulVec_neg,h0,H2]
 rw [Bsub,Matrix.sub_mulVec,map_sub];ring

def sourceC(n:ℝ):ℝ:=(n-1)*(n-2)/π^2
/-- Actual normalized source kernels; normalizers from historical
DilatinoSourceProfile and actual original scalar Dirichlet source.
The independent barred covector takes opposite source sign. -/
def col(n:ℕ)(z:ℝ)(u:E4)(w:V):V:=(-(sourceC n:ℂ)) • spinKernel n (Y z u) w
def row(n:ℕ)(z:ℝ)(u:E4)(b:Dual)(w:V):ℂ:=(sourceC n:ℂ)*b (spinKernel n (Y z u) w)
lemma density_product(n:ℕ)(z:ℝ)(hz:0<z)(x a b:E4):
 z*density n (Y z (x-a))*density n (Y z (x-b))=Kraw n z x a*Kraw n z x b:=by
 have A:q (Y z (x-a))=dist x a^2+z^2:=by rw [qY,dist_eq_norm,add_comm]
 have D:q (Y z (x-b))=dist x b^2+z^2:=by rw [qY,dist_eq_norm,add_comm]
 have P:0<dist x a^2+z^2:=by positivity
 have Q':0<dist x b^2+z^2:=by positivity
 have E:z*z^(Delta n)*z^(Delta n)=z^(n:ℝ)*z^(n:ℝ):=by
   calc _=z^(1:ℝ)*z^(Delta n)*z^(Delta n):=by rw [rpow_one]
        _=z^(1+Delta n+Delta n):=by rw [←rpow_add hz,←rpow_add hz]
        _=z^((n:ℝ)+(n:ℝ)):=by congr 1;unfold Delta;ring
        _=_:=rpow_add hz _ _
 unfold density Kraw;rw [A,D]
 change z*(z^(Delta n)/(dist x a^2+z^2)^n)*(z^(Delta n)/(dist x b^2+z^2)^n)=_
 rw [Real.div_rpow hz.le P.le,Real.div_rpow hz.le Q'.le,Real.rpow_natCast (dist x a^2+z^2) n,Real.rpow_natCast (dist x b^2+z^2) n]
 rw [show z*(z^(Delta n)/(dist x a^2+z^2)^n)*(z^(Delta n)/(dist x b^2+z^2)^n)=(z*z^(Delta n)*z^(Delta n))/((dist x a^2+z^2)^n*(dist x b^2+z^2)^n) by ring,E];ring
theorem actual_fermion_pair(n:ℕ)(z:ℝ)(hz:0<z)(x a b:E4)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0 *ᵥχ)=β χ)(hw:Γ 0 *ᵥw= -w):
 row n z (x-a) β (col n z (x-b) w)= -((sourceC n)^2:ℂ)*(Kraw n z x a*Kraw n z x b:ℝ)*β (B (a-b) *ᵥw):=by
 unfold row col spinKernel
 simp only [Matrix.mulVec_smul,map_smul,smul_eq_mul,smul_smul]
 rw [local_chiral_numerator z _ _ β w hβ hw,show (x-b)-(x-a)=a-b by abel]
 have E:=congrArg (fun r:ℝ=>(r:ℂ)) (density_product n z hz x a b)
 push_cast at E ⊢
 calc _= -((sourceC (n:ℝ):ℂ)^2)*((z:ℂ)*(density n (Y z (x-a)):ℂ)*(density n (Y z (x-b)):ℂ))*β (B (a-b) *ᵥw):=by ring
      _=_:=by rw [E]


def weight(k:ℝ)(hk:0<k):Data 4:=⟨k,4,4,hk,by norm_num,by norm_num,by norm_num;linarith⟩
def orig(k:ℕ)(g:ℝ)(a b c:E4)(β:Dual)(w:V)(Z:Point 4):ℂ:=
 (g*Z.1^(-(5:ℝ))*sourceC 8*Kraw 8 Z.1 Z.2 c:ℝ)*row (k+4) Z.1 (Z.2-a) β (col (k+4) Z.1 (Z.2-b) w)
def pref(k:ℕ)(g:ℝ)(a b:E4)(β:Dual)(w:V):ℂ:= (-(g*sourceC ((k:ℝ)+4)^2*sourceC 8):ℝ)*β (B (a-b) *ᵥw)
lemma positional_read(k:ℕ)(hk : 0 < k)(g:ℝ)(a b c:E4)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0 *ᵥχ)=β χ)(hw:Γ 0 *ᵥw= -w)(Z:Point 4)(hz:0<Z.1):
 orig k g a b c β w Z=pref k g a b β w*(fullDensity (weight k (by exact_mod_cast hk)) a b c Z:ℝ):=by
 unfold orig pref
 rw [actual_fermion_pair (k+4) Z.1 hz Z.2 a b β w hβ hw]
 unfold fullDensity weight Data.a Data.b Data.c
 push_cast;norm_num;ring
/-- Actual absolutely convergent scalar/fermion/fermion contact vertex. -/
theorem measured_yukawa(k:ℕ)(hk : 0 < k)(g:ℝ){a b c:E4}(hab:a≠b)(hbc:b≠c)(hac:a≠c)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0 *ᵥχ)=β χ)(hw:Γ 0 *ᵥw= -w):
 Integrable (orig k g a b c β w) (halfSpace 4) ∧
 (∫Z,orig k g a b c β w Z ∂(halfSpace 4))=
 pref k g a b β w*((contactCoefficient (weight k (by exact_mod_cast hk)))*(dist a b)^(-2*(k:ℝ))*(dist b c)^(-(8:ℝ))*(dist a c)^(-(8:ℝ)):ℝ):=by
 let d:=weight k (by exact_mod_cast hk)
 have H:∀ᵐ Z:Point 4 ∂(halfSpace 4),0<Z.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 have eq:orig k g a b c β w=ᵐ[halfSpace 4] fun Z=>pref k g a b β w*(fullDensity d a b c Z:ℝ):=by
   filter_upwards [H] with Z hz;exact positional_read k hk g a b c β w hβ hw Z hz
 refine ⟨((full_integrable d hab hbc hac).ofReal.const_mul _).congr eq.symm,?_⟩
 rw [integral_congr_ae eq,integral_const_mul]
 have E':(∫Z:Point 4,(fullDensity d a b c Z:ℂ) ∂(halfSpace 4))=Complex.ofReal (∫Z:Point 4,fullDensity d a b c Z ∂(halfSpace 4)):=integral_ofReal
 rw [E']
 change _ * Complex.ofReal (fullIntegral d a b c) = _
 rw [contact_three d hab hbc hac]
 apply congrArg (fun r : ℝ => pref k g a b β w * Complex.ofReal r)
 simp only [d,weight];norm_num;ring

theorem coefficient_closed(k:ℝ)(hk : 0 < k):contactCoefficient (weight k hk)=π^2*(k+4)*(k+5)/(280*k*(k+1)*(k+2)*(k+3)):=by
 unfold contactCoefficient weight Data.a Data.b Data.c Data.u
 have H2:Gamma (4:ℝ)=6:=by norm_num [Real.Gamma_nat_eq_factorial]
 have H8:Gamma (8:ℝ)=5040:=by norm_num [Real.Gamma_nat_eq_factorial]
 have G1:Gamma (k+1)=k*Gamma k:=Real.Gamma_add_one hk.ne'
 have G2:Gamma (k+2)=(k+1)*Gamma (k+1):=by rw [show k+2=k+1+1 by ring,Real.Gamma_add_one (by positivity)]
 have G3:Gamma (k+3)=(k+2)*Gamma (k+2):=by rw [show k+3=k+2+1 by ring,Real.Gamma_add_one (by positivity)]
 have G4:Gamma (k+4)=(k+3)*Gamma (k+3):=by rw [show k+4=k+3+1 by ring,Real.Gamma_add_one (by positivity)]
 have G6:Gamma (k+6)=(k+5)*(k+4)*Gamma (k+4):=by rw [show k+6=k+5+1 by ring,Real.Gamma_add_one (by positivity),show k+5=k+4+1 by ring,Real.Gamma_add_one (by positivity)];ring
 rw [show ((4:ℕ):ℝ)/2=2 by norm_num,Real.rpow_two,show k+4+4-2=k+6 by ring,show 4+4=(8:ℝ) by norm_num,H2,H8,G6,G4,G3,G2,G1]
 field_simp [hk.ne',show k+1≠0 by positivity,show k+2≠0 by positivity,show k+3≠0 by positivity,(Gamma_pos_of_pos hk).ne'] <;>ring
/-- Independent physical inputs: canonical breathing φ=√(80/3)U,
L m'_U=−8k/3, D3 dimensionless Newton coeff N²/(8π²), unit
spinor norm C_n, scalar normalizable two-point (2Δ−4)CΔ. -/
def unitSquare(k N:ℝ)(hk : 0 < k):ℝ:=
 ((8*k/3)^2/((80/3)*(N^2/(8*π^2))))*
 ((sourceC (k+4)^2*sourceC 8*contactCoefficient (weight k hk))^2/(sourceC (k+4)^2*(12*sourceC 8)))
theorem physical_nonextremal_square(k N:ℝ)(hk : 0 < k)(hN:0<N):unitSquare k N hk=(k+4)^2*(k+5)^2/(10500*(k+1)^2*N^2):=by
 unfold unitSquare;rw [coefficient_closed k hk];unfold sourceC
 field_simp [hk.ne',hN.ne',pi_pos.ne',show k+1≠0 by positivity,show k+2≠0 by positivity,show k+3≠0 by positivity] <;>ring
theorem physical_first(N:ℝ)(hN:0<N):unitSquare 1 N (by norm_num)=3/(140*N^2):=by
 rw [physical_nonextremal_square 1 N (by norm_num) hN];field_simp [hN.ne'] <;>ring
#print axioms local_chiral_numerator
#print axioms actual_fermion_pair
#print axioms measured_yukawa
#print axioms physical_nonextremal_square
end AdS5CFT4.Protected.DilatinoWitten
