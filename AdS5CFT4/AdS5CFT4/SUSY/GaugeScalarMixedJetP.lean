import AdS5CFT4.SUSY.GaugeScalarMixedJetAngular
/-! Actual translation multiplication on the literal
two-site oscillator algebra and one-derivative harmonic
readout. The measured 8-by-8 angular kernel intertwines
the measured zero-derivative 4-by-4 kernel on the actual
P_{1\dot1} descendant of every selected raw field pair. -/
noncomputable section
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open AdS5CFT4.Perturbative.HarmonicCut
open BigOperators
set_option backward.isDefEq.respectTransparency false
def dPart(r:Bool):Graded:=create (r,.a 0)*create (r,.b 0)
def Pjet:Graded:=dPart false+dPart true
lemma dPart_comm(r:Bool)(x:Graded):dPart r*x=x*dPart r:=by
 unfold dPart create
 rw [←map_mul]
 exact Algebra.commutes _ _
lemma commute_prefix(r:Bool)(A B X:Graded):dPart r*(A*(B*X))=A*(B*(dPart r*X)):=by
 calc
  _=(dPart r*A)*(B*X):=by rw [mul_assoc]
  _=A*(dPart r*(B*X)):=by rw [dPart_comm,mul_assoc]
  _=A*((dPart r*B)*X):=by rw [mul_assoc (dPart r)]
  _=_:=by rw [dPart_comm,mul_assoc]
theorem true_Ppart(r s t:Bool):dPart r*mixedState s t=jetState r s t:=by
 simp only [mixedState,mixedWord,packet,jetState,jetWord,jetPacket,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [commute_prefix,dPart,mul_assoc]
theorem true_P_read(s t:Bool):Pjet*mixedState s t=jetState false s t+jetState true s t:=by
 unfold Pjet
 rw [add_mul,true_Ppart,true_Ppart]
theorem measured_P_coeff(s t R S T:Bool):
 jetTable (jetIndex false s t) (jetIndex R S T)+jetTable (jetIndex true s t) (jetIndex R S T)=table s t S T:=by
 cases s<;>cases t<;>cases R<;>cases S<;>cases T<;>decide +kernel
theorem actual_P_intertwining(s t:Bool):
 action (jetWord false s t)+action (jetWord true s t)=Pjet*action (mixedWord s t):=by
 rw [actual_jet_read,actual_jet_read,actual_mixed_read]
 simp only [Fintype.sum_bool,mul_add,mul_smul_comm,true_P_read,smul_add]
 cases s<;>cases t<;>
  norm_num [jetTable,jetIndex,table] <;>module
#print axioms true_P_read
#print axioms actual_P_intertwining
end AdS5CFT4.SUSY.GaugeScalarMixed
