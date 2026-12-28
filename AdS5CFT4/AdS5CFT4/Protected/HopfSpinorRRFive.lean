import AdS5CFT4.Protected.HopfSpinorPauliPhysical
import AdS5CFT4.SUSY.SchurIIBDilatinoRadius
import AdS5CFT4.Moduli.EqualRFluxHodge
/-! Original mixed F5 Clifford contraction on the selected actual
equal-charge electric Hopf uplift. Use increasing-slot coefficient
pairing (5! antisymmetrization already divided out), actual Lorentz
raising sign, and the independently normalized dilatino RR factor
i/8 for the physical F5. The four mixed slots are not guessed from
a lower-dimensional Pauli term. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Hopf
open Matrix Finset AdS5CFT4.SUSY.IIBSpin
open AdS5CFT4.Moduli.IIB.RR AdS5CFT4.Moduli.EqualR
open scoped BigOperators

def gamma10(i:IX):M32:=
 ![GA 0,GA 1,GA 2,GA 3,GA 4,GS 1,GS 2,GS 3,GS 4,GS 0] i

def cliffordForm(I:Sub 5):M32:=
 (I.val.sort (·≤·)).foldl (fun A i=>A*gamma10 i) 1

lemma ascending_coords (I:Sub 5)(l:List IX)(hs:l.SortedLT)(hl:l.toFinset=I.val):
 I.val.sort (·≤·)=l:=by rw [←hl];exact hs.sort_toFinset

lemma A_indices:A5.val.sort (·≤·)=[0,1,2,3,4]:=by
 apply ascending_coords _ _ (by decide)
 decide
lemma S_indices:S5.val.sort (·≤·)=[5,6,7,8,9]:=by
 apply ascending_coords _ _ (by decide)
 decide
lemma M1_indices:M1.val.sort (·≤·)=[2,3,4,5,6]:=by
 apply ascending_coords _ _ (by decide)
 decide
lemma M2_indices:M2.val.sort (·≤·)=[2,3,4,7,8]:=by
 apply ascending_coords _ _ (by decide)
 decide
lemma N1_indices:N1.val.sort (·≤·)=[0,1,7,8,9]:=by
 apply ascending_coords _ _ (by decide)
 decide
lemma N2_indices:N2.val.sort (·≤·)=[0,1,5,6,9]:=by
 apply ascending_coords _ _ (by decide)
 decide

lemma cliffA:cliffordForm A5=va:=by unfold cliffordForm va;rw [A_indices];norm_num [gamma10,List.foldl]
lemma cliffS_order:cliffordForm S5=GS 1*GS 2*GS 3*GS 4*GS 0:=by
 unfold cliffordForm;rw [S_indices];norm_num [gamma10,List.foldl]
lemma cliffM1:cliffordForm M1=GA 2*GA 3*GA 4*GS 1*GS 2:=by
 unfold cliffordForm;rw [M1_indices];norm_num [gamma10,List.foldl]
lemma cliffM2:cliffordForm M2=GA 2*GA 3*GA 4*GS 3*GS 4:=by
 unfold cliffordForm;rw [M2_indices];norm_num [gamma10,List.foldl]
lemma cliffN1:cliffordForm N1=GA 0*GA 1*GS 3*GS 4*GS 0:=by
 unfold cliffordForm;rw [N1_indices];norm_num [gamma10,List.foldl]
lemma cliffN2:cliffordForm N2=GA 0*GA 1*GS 1*GS 2*GS 0:=by
 unfold cliffordForm;rw [N2_indices];norm_num [gamma10,List.foldl]

lemma gS_anti{a b:Fin 5}(h:a≠b):GS a*GS b= -(GS b*GS a):=by
 have E:=sCliff a b
 rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma zero_pair_comm(a b:Fin 5)(ha:0≠a)(hb:0≠b):
 GS 0*(GS a*GS b)=(GS a*GS b)*GS 0:=by
 rw [←mul_assoc,gS_anti ha,neg_mul,mul_assoc,gS_anti hb,mul_neg,neg_neg,←mul_assoc]
lemma cliffS:cliffordForm S5=vs:=by
 rw [cliffS_order]
 unfold vs
 have E:=zero_pair_comm (1:Fin 5) (2:Fin 5) (by decide) (by decide)
 have F:=zero_pair_comm (3:Fin 5) (4:Fin 5) (by decide) (by decide)
 calc _=(GS 1*GS 2)*((GS 3*GS 4)*GS 0):=by noncomm_ring
      _=(GS 1*GS 2)*(GS 0*(GS 3*GS 4)):=by rw [F]
      _=GS 0*GS 1*GS 2*GS 3*GS 4:=by rw [←mul_assoc,←E];noncomm_ring

/-- Original oriented Clifford multi-form contraction before the
fixed physical fermion factor i/8. -/
def gammaFive(F:Form 5):M32:=∑I:Sub 5,(((raising I:ℝ)*F I:ℝ):ℂ) • cliffordForm I

lemma gammaFive_add(F G:Form 5):gammaFive (F+G)=gammaFive F+gammaFive G:=by
 unfold gammaFive
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro I _
 simp [Pi.add_apply,mul_add,add_smul]

lemma gammaFive_sub(F G:Form 5):gammaFive (F-G)=gammaFive F-gammaFive G:=by
 unfold gammaFive
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro I _
 simp [Pi.sub_apply,mul_sub,sub_smul]

lemma gammaFive_scale(c:ℝ)(F:Form 5):gammaFive (fun I=>c*F I)=(c:ℂ) • gammaFive F:=by
 unfold gammaFive
 rw [Finset.smul_sum]
 apply sum_congr rfl
 intro I _
 push_cast
 rw [smul_smul]
 congr 1
 ring

lemma gammaFive_vol(I:Sub 5):gammaFive (volumeGen I)=(raising I:ℂ) • cliffordForm I:=by
 unfold gammaFive volumeGen
 simp [mul_ite,ite_smul,Finset.sum_ite_eq']
 push_cast
 rfl

/-- The RR mass matrix obtained with the actual raised five-form
slots and gamma product, in the fixed original physical coupling
normalization. -/
def rrContract(F:Form 5):M32:=(Complex.I/8) • gammaFive F

theorem round_contract(f:ℝ):rrContract (F5 f)=rrPhysical f:=by
 have E:F5 f=(fun I=>f*volumeGen S5 I)-(fun I=>f*volumeGen A5 I):=by
   funext I;unfold F5;simp only [Pi.sub_apply];ring
 rw [E,rrContract,gammaFive_sub,gammaFive_scale,gammaFive_scale,gammaFive_vol,gammaFive_vol,cliffS,cliffA,orientation.2.2.2,orientation.2.2.1]
 unfold rrPhysical rrUnit
 norm_num
 push_cast
 module

theorem physical_RR_difference(L E:ℝ):
 rrContract (canonicalFive L E)-rrPhysical (4/L)=
 (Complex.I*(E/Real.sqrt 3:ℝ)/8) • (cliffordForm N1+cliffordForm N2-cliffordForm M1-cliffordForm M2):=by
 have H:canonicalFive L E=F5 (4/L)-
  (fun I=>(E/Real.sqrt 3)*(volumeGen M1 I+volumeGen N1 I+volumeGen M2 I+volumeGen N2 I)):=by
   funext I
   unfold canonicalFive liftedFive pairGen N1 N2
   simp only [Pi.sub_apply]
   ring
 have P:(fun I:Sub 5=>(E/Real.sqrt 3)*(volumeGen M1 I+volumeGen N1 I+volumeGen M2 I+volumeGen N2 I))=
   fun I=>(E/Real.sqrt 3)*(((volumeGen M1+volumeGen N1)+volumeGen M2)+volumeGen N2) I:=rfl
 rw [H,P,rrContract,gammaFive_sub,smul_sub,←rrContract,round_contract]
 rw [gammaFive_scale,gammaFive_add,gammaFive_add,gammaFive_add,gammaFive_vol,gammaFive_vol,gammaFive_vol,gammaFive_vol]
 obtain ⟨_,_,_,_,a,b,_,_,c,d⟩:=exact_mixed_orientation
 rw [a,b,c,d]
 norm_num
 push_cast
 module

#print axioms round_contract
#print axioms physical_RR_difference
end AdS5CFT4.Protected.Dilatino.Hopf
