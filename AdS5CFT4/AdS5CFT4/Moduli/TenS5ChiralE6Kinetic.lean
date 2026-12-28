import AdS5CFT4.Moduli.TenS5ChiralE6Current
import AdS5CFT4.Moduli.TenS5ChiralE6CosetJet
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry ChiralMoving
open scoped Matrix BigOperators
def jetBlock(s:Vec)(χ b:ℝ):M27:=strainMat s*boost (-χ)+boost (-χ)*strainMat s-b•(X*boost (-χ))
lemma actual_jetBlock_left(s:Vec)(χ b:ℝ):boost χ*jetBlock s χ b=current s χ b:=by
 have A:boost χ*(strainMat s*boost (-χ))=transport s χ:=by unfold transport;simp only [Matrix.mul_assoc]
 have B:boost χ*(boost (-χ)*strainMat s)=strainMat s:=by rw [←Matrix.mul_assoc,actual_boost_inv,one_mul]
 have C:boost χ*(X*boost (-χ))=X:=by rw [←Matrix.mul_assoc,←actual_boost_Xcomm χ,Matrix.mul_assoc,actual_boost_inv,mul_one]
 unfold jetBlock current;simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,A,B,C]
lemma actual_jetBlock_right(s:Vec)(χ b:ℝ):jetBlock s χ b*boost χ=current s (-χ) b:=by
 have A:(strainMat s*boost (-χ))*boost χ=strainMat s:=by rw [Matrix.mul_assoc,actual_boost_inv_rev,mul_one]
 have C:(X*boost (-χ))*boost χ=X:=by rw [Matrix.mul_assoc,actual_boost_inv_rev,mul_one]
 unfold jetBlock current transport;rw [neg_neg];simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,A,C];abel
lemma actual_upperJet_read(d s:Vec)(χ b:ℝ):upperJet d s χ b=Dmat d*jetBlock s χ b*Dmat d:=rfl
lemma actual_lowerJet_read(d s:Vec)(χ b:ℝ):lowerJet d s χ b= -(Dinv d*jetBlock s (-χ) b*Dinv d):=by
 have E: -(strainMat s*boost χ)-boost χ*strainMat s+b•(X*boost χ)= -(jetBlock s (-χ) b):=by unfold jetBlock;rw [neg_neg];abel
 unfold lowerJet;rw [E,Matrix.mul_neg,Matrix.neg_mul]
lemma actual_LUdot(d s:Vec)(χ b:ℝ):lower d χ*upperJet d s χ b=Dinv d*current s χ b*Dmat d:=by
 rw [actual_upperJet_read];unfold lower
 calc _=Dinv d*(boost χ*(Dinv d*Dmat d)*jetBlock s χ b)*Dmat d:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [(actual_Dinverse d).1,mul_one,actual_jetBlock_left]
lemma actual_UdotL(d s:Vec)(χ b:ℝ):upperJet d s χ b*lower d χ=Dmat d*current s (-χ) b*Dinv d:=by
 rw [actual_upperJet_read];unfold lower
 calc _=Dmat d*(jetBlock s χ b*(Dmat d*Dinv d)*boost χ)*Dinv d:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [(actual_Dinverse d).2,mul_one,actual_jetBlock_right]
lemma actual_ULdot(d s:Vec)(χ b:ℝ):upper d χ*lowerJet d s χ b= -(upperJet d s χ b*lower d χ):=by
 rw [actual_lowerJet_read,Matrix.mul_neg,actual_UdotL];unfold upper
 have E:(Dmat d*boost (-χ)*Dmat d)*(Dinv d*jetBlock s (-χ) b*Dinv d)=Dmat d*current s (-χ) b*Dinv d:=by
   calc _=Dmat d*(boost (-χ)*(Dmat d*Dinv d)*jetBlock s (-χ) b)*Dinv d:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [(actual_Dinverse d).2,mul_one,actual_jetBlock_left]
 rw [E]
lemma actual_jet_trace(d s:Vec)(χ b:ℝ):(lowerJet d s χ b*upperJet d s χ b).trace= -((current s χ b)*(current s χ b)).trace:=by
 have A:lowerJet d s χ b*upperJet d s χ b= -((lower d χ*upperJet d s χ b)*(lower d χ*upperJet d s χ b)):=by
   calc _=(lower d χ*(upper d χ*lowerJet d s χ b))*upperJet d s χ b:=by rw [←Matrix.mul_assoc,(actual_upper_inverse d χ).1,one_mul]
        _=_:=by rw [actual_ULdot,Matrix.mul_neg,Matrix.neg_mul];simp only [Matrix.mul_assoc]
 have B:(lower d χ*upperJet d s χ b)*(lower d χ*upperJet d s χ b)=Dinv d*(current s χ b*current s χ b)*Dmat d:=by
   rw [actual_LUdot]
   calc _=Dinv d*(current s χ b*(Dmat d*Dinv d)*current s χ b)*Dmat d:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [(actual_Dinverse d).2,mul_one]
 rw [A,Matrix.trace_neg,B,Matrix.trace_mul_cycle,(actual_Dinverse d).2,one_mul]
def upperDiff(d s p:Vec)(χ b:ℝ):M27:=fun i j=>deriv (fun x=>upper (flowD d s p x) (χ+b*x) i j) 0
def lowerDiff(d s p:Vec)(χ b:ℝ):M27:=fun i j=>deriv (fun x=>lower (flowD d s p x) (χ+b*x) i j) 0
/-- Original BHS Eq4.11 scalar kinetic (A=0, one spacelike
neutral/chiral derivative): +1/24 DM_lower DM_upper, actual entry
derivatives independently checked via exact coset path. -/
def originalK(d s p:Vec)(χ b:ℝ):ℝ:=(1/24)*(lowerDiff d s p χ b*upperDiff d s p χ b).trace
theorem actual_original_K(d s p:Vec)(tp:∀i,0<d i)(χ b:ℝ)(hs:∑i:Axis,s i=0):originalK d s p χ b= -(∑i:Axis,(s i)^2)-(b^2+(s 0+s 1+s 2)^2*(sinh χ)^2)/2:=by
 have A:upperDiff d s p χ b=upperJet d s χ b:=by ext i j;exact (actual_upper_jet d s p tp χ b i j).deriv
 have B:lowerDiff d s p χ b=lowerJet d s χ b:=by ext i j;exact (actual_lower_jet d s p tp χ b i j).deriv
 unfold originalK;rw [A,B,actual_jet_trace];rw [mul_neg,←neg_mul];exact actual_current_density s χ b hs
#print axioms actual_LUdot
#print axioms actual_ULdot
#print axioms actual_jet_trace
#print axioms actual_original_K
end AdS5CFT4.Moduli.ChiralE6
